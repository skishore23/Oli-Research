"""Rerun the pinned tail comparisons and audit both endpoints of the reserve argument.
Run python3 tail_audit.py result.json /path/to/certificate.zip.
Executes the pinned upstream Python proof routines in a temporary directory.
"""
from fractions import Fraction as Q
import json, sys, tempfile, zipfile, io
from pathlib import Path
from frankl_replay import parameters, pinned, require, ARCHIVE

def run(result,archive):
    data=json.loads(result.read_text())
    alpha,rate=parameters(data)
    with tempfile.TemporaryDirectory() as td:
        with zipfile.ZipFile(io.BytesIO(pinned(archive,ARCHIVE))) as z:
            z.extractall(td)
        sys.path.insert(0,str(Path(td)/'certificate'))
        import verify, verify_duo
        records=[]
        def capture(method,column):
            def wrapper(*args):
                lo,hi=args[column][:2]
                margin,count=method(*args)
                require(type(margin) is Q and margin>=alpha*hi**2,'paid reserve')
                records.append((margin/hi**2,len(records),lo,hi))
                return margin,count
            return wrapper
        verify_duo.block=capture(verify_duo.block,6)
        verify_duo.duoblock=capture(verify_duo.duoblock,7)
        verify.tail()
        require(len(records)==637,'band count')
        d=data['bottlenecks']['tail']
        require(min(records)==(Q(d['gap_over_hi_squared']),d['index_zero_based'],Q(d['lo']),Q(d['hi'])),'worst band')
        s=Q('.5958')
        start=Q('.0000018')
        groups=json.loads((verify.DATA/'duogain124.json').read_bytes(),parse_float=Q,parse_int=Q)['groups']
        require(len(groups)==9 and all(rows[0][0]==start for rows in groups),'band start')
        z=Q('1.415')*start
        reserve=Q('.000084')
        require(reserve>=rate+alpha*(1-Q('.964024')),'small-end reserve')
        N=Q('1.515')
        C=2*N*s-Q('1.765')+Q('.124')*(Q('.1316')-(Q('.315')+100*z/Q('.723'))/Q('.69314'))-reserve
        require(verify.LN2[0]>=Q('.69314') and C*Q('1e-6')>N*z*z and C>24*N*z,'small end')
        verify_duo.small(s,N,Q('.1'),C,z)
        print('Minimum gap ratio minus alpha =',min(records)[0]-alpha)
        print('Passed all 637 moment bands and small-end tests.')
if __name__=='__main__':
    run(Path(sys.argv[1]),Path(sys.argv[2]))
