"""Cross-check refined scores from the pinned archive with exact integer arithmetic.
The raw posterior price inequalities are separate checks in verify_new_bound.py.
This program tests the next step, the transfer of those prices to rectangle corners.
Run python3 mesh_audit.py result.json /path/to/certificate.zip
"""
from fractions import Fraction as Q
import ast, base64, zlib, json, sys, zipfile, io, itertools
from functools import lru_cache
from bisect import bisect_right
from pathlib import Path
from frankl_replay import ARCHIVE, CHECKER, STRIPS, pinned, require

U=10**11
S=5958*U//10000
B=13113184*U//10000000
require(B == (3*Q('.765')-1+Q('.124')*Q('.1316'))*U,'constant')
def entropy(x):
    def loglo(a,b):
        k=0
        while 2*b<a:
            b*=2
            k+=1
        def series(t):
            return sum(2*t**i/i for i in range(1,48,2))
        return k*series(Q(1,3))+series(Q(a-b,a+b))
    if x in (0,U):
        return 0
    return ((x*loglo(U,x)+(U-x)*loglo(U,U-x))*10**19//U)*1000
entropy=lru_cache(None)(entropy)

def run(result,archive):
    root=result.parent
    code=pinned(root/'verify_new_bound.py',CHECKER)
    strips=json.loads(pinned(root/'strips.json',STRIPS))
    stored={(k,Q(l),Q(h)):Q(z) for k in strips for r,l,h,z,*_ in strips[k]['new_residual_lo_hi_score_rate_ratio']}
    wit,=[ast.literal_eval(a.value) for a in ast.parse(code).body if isinstance(a,ast.Assign) and getattr(a.targets[0],'id','')=='WITNESS']
    masks,late=json.loads(zlib.decompress(base64.b85decode(wit)))
    outer=zipfile.ZipFile(io.BytesIO(pinned(archive,ARCHIVE)))
    meta=json.loads(outer.read('certificate/data/strips.json'))
    tables=zipfile.ZipFile(io.BytesIO(outer.read('certificate/data/mix4042.zip')))
    @lru_cache(None)
    def sheet(name,idx):
        rows=[list(map(int,line.split())) for line in tables.read(name+'.txt').splitlines()]
        n,count,k=rows[0]
        require(0<=idx<k and rows[1]==[765*U//1000,S],name)
        offsets=rows[3+3*count+6*idx+5]
        planes={}
        for p,(i,j) in enumerate(itertools.combinations_with_replacement(range(n-1),2)):
            a,b,c,d=rows[3+3*p]
            if i==j:
                require(b==c,'diagonal')
            planes[i,j]=a,b,c,d,offsets[p]
            planes[j,i]=a,c,b,d,offsets[p]
        return rows[2],planes,all(not any(rows[5+3*p]) for p in range(count))

    @lru_cache(None)
    def calculate(name,idx,plain):
        base=sheet(name,idx)
        if plain:
            second=sheet(plain,0)
            require(second[2],'plain sheet')
        else:
            require(base[2],'no plain sheet')
        grid=sorted(set(base[0]+(second[0] if plain else [])))
        require(grid[0]==0 and grid[-1]==U and U//2 in grid,'mesh')
        def value(t,i,j,x,y):
            g,P,_=t
            a,b,c,d,e=P[bisect_right(g,grid[i])-1,bisect_right(g,grid[j])-1]
            return a*x*y+b*x*(U-y)+c*(U-x)*y+d*(U-x)*(U-y)+e*U*U
        lower={}
        for i,j in itertools.product(range(len(grid)-1),repeat=2):
            for v,w in itertools.product([i,i+1],[j,j+1]):
                x,y=grid[v],grid[w]
                z=value(base,i,j,x,y)
                if plain:
                    other=value(second,i,j,x,y)
                    z=(12400000000*z+1226373627*other)//13626373627
                if (v,w) not in lower or z<lower[v,w]:
                    lower[v,w]=z
        return grid,lower
    num=0
    def check(name,idx,plain,vec,L,H,price):
        nonlocal num
        X,planes=calculate(name,idx,plain)
        n=len(X)
        require(len(vec)==3*n,'vector length')
        g=vec[:n]
        A=[min(B,max(0,k)) for k in vec[n:2*n]]
        C=[max(0,k) for k in vec[2*n:]]
        tax=[-((-price(Q(x,U))*Q('.124')*U**3)//1) for x in X]
        E=list(map(entropy,X))
        a,b=int(L*U**2),int(H*U**2)
        require(a==L*U**2 and b==H*U**2,'strip scale')
        def term(i,j):
            return B*E[j]-tax[j]-g[i]*(X[j]-S)*U-A[i]*(E[j]-a)-C[i]*(b-E[j])
        num+=1
        return Q(min(2*z+term(i,j)+term(j,i) for (i,j),z in planes.items()),2*U**3)
    for key,i,l,h,t,plain,vs in masks:
        L,H,t=map(Q,(l,h,t))
        values=[]
        require(len(vs)==30,'bands')
        for v in vs:
            M,D,C=map(lambda k:Q(k,U),v[-4:-1])
            def W(x):
                return -M+Q('1e-8')+D*min(x,1-x)-C*max(0,min((x-Q('.5'))/(t-Q('.5')),(1-x)/(1-t)))
            values.append(check('M-'+key,i,plain,v[:-9],L,H,W))
        require(min(values)>=stored['M',L,H],('M',l,h,min(values),stored['M',L,H]))
    for pair in late:
        vals=[]
        key,i=pair[0][:2]
        row=meta['R1'][key]['rows'][i]
        L,H=Q(row['lo'],U),Q(row['hi'],U)
        require(len(pair)==len(row['prices'])==2,'branches')
        for (k,j,name,idx,plain,v),(m,a) in zip(pair,row['prices']):
            require(k==key and i==j and a>=0,'branch')
            def price(x):
                return (Q(m)+a*min(x,1-x))/10**6
            vals.append(check(name,idx,'plain-'+plain,v,L,H,price))
        require(min(vals)>=stored['R1',L,H],('R1',L,H))
    print('Checked',num,'price cases for',len(masks),'middle strips and',len(late),'late strips.')
if __name__=='__main__':
    run(Path(sys.argv[1]),Path(sys.argv[2]))
