"""Check the common-mask prices using the unmodified upstream plane routines.
Run python3 price_audit.py result.json /path/to/certificate.zip.
The plane routines from the pinned Shao-Zhou archive are executed.
"""
import ast, base64, io, json, sys, tempfile, zipfile, zlib
from fractions import Fraction as Q
from pathlib import Path
from frankl_replay import ARCHIVE, CHECKER, pinned, require

def main(work,archive):
    astroot=ast.parse(pinned(work/'verify_new_bound.py',CHECKER))
    wit,=[ast.literal_eval(node.value) for node in astroot.body if isinstance(node,ast.Assign)
          and getattr(node.targets[0],'id','')=='WITNESS']
    masks,_=json.loads(zlib.decompress(base64.b85decode(wit)))
    with tempfile.TemporaryDirectory() as td:
        src=Path(td)/'certificate'
        with zipfile.ZipFile(io.BytesIO(pinned(archive,ARCHIVE))) as z:
            z.extractall(td)
        sys.path.insert(0,str(src))
        import cm_check as cm
        s0,th,alpha,bands=cm.common(src/'data/dm42a255.json',('.5968','.42','.37','.255'))
        records=json.loads((src/'data/M.cm').read_text())
        s,lam=Q('.5958'),Q('.3102026')
        tested=paircount=negative=total=0
        for _,_,_,_,tt,_,vs in masks:
            t=Q(tt)
            rec,=[r for r in records if cm.q(r['t'])==t]
            require(len(vs)==len(bands)==30,'band count')
            last=0
            for idx,(solution,band) in enumerate(zip(vs,bands)):
                lo,hi,log_a,log_c,pts=band
                if idx==29:
                    hi=1-s
                require(last==lo<hi<=1-s,'partition')
                last=hi
                n,w,n2,w2,negM,L,C,zero=map(cm.q,solution[-8:])
                require(zero==0 and n>=n2 and min(L,C)>=0,'signs')
                negative+=int(min(w,w2)<0)
                total+=1
                def price(x):
                    return Q('.00000001')-negM+L*min(x,1-x)-C*cm.psi(x,t)
                def excess(b,m,a):
                    r=1+Q('.1316')-th-lam-alpha*(s-b)
                    require(r>=0,'entropy')
                    return [lam*((1-s)*log_a+b*log_c)-r*H-m*(u-b)-a*(x-s)
                            for x,u,H,*_ in pts]
                ends=[(lo,excess(lo,n,w)),(hi,excess(hi,n2,w2))]
                minvals=[]
                for b,raw in ends:
                    row=[v+k+d*(s-s0)-a*b for v,(_,_,_,k,d,a) in zip(raw,pts)]
                    require(all(z+price(pt[0])>=0 for z,pt in zip(row,pts)),'vertex')
                    minvals.append(row)
                    tested+=len(pts)
                planes=iter(rec['planes'])
                for i,(x,*_) in enumerate(pts):
                    if x>=t: break
                    for j,(y,*_) in enumerate(pts):
                        if y<=t: continue
                        candidate=next(planes)
                        def mix(v):
                            return ((y-t)*v[i]+(t-x)*v[j])/(y-x)
                        if any(mix(v)+price(t)<0 for v in minvals):
                            k,d,a=map(cm.q,candidate)
                            cm.pairplane(x,y,t,th,alpha,k,d,a)
                            require(all(k+d*s-a*b+mix(raw)+price(t)>=0 for b,raw in ends),'pair')
                            paircount+=1
                        tested+=2
                require(next(planes,None) is None,'planes')
        print('Passed',total,'posterior price rows,',negative,'with a negative w.')
        print(tested,'endpoint checks,',paircount,'two-point cases using a separate plane.')
if __name__=='__main__':
    main(Path(sys.argv[1]).resolve().parent,Path(sys.argv[2]))
