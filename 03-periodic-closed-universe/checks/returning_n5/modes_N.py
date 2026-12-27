"""Second and third order of the formal periodic series that starts from the mode N (any N>=3), exact rational arithmetic.
Gauge of ../../formal_series_theorem.md: t=phi, R=sin x e^b, A=e^a, N=A R^2/(q sin^2 x), Lambda=2.  Variables C=cos(omega t), c=cos x (c, not c^2, so
that modes without mirror symmetry are included).  W=omega^2=(N^2-5)+eps^2 W2+..., q=1+eps^2 q2.
Mean slope of the light rays dt/dx = q e^{-2b}: 1+eps^2 L2.  Rotation number ~ omega*slope: relative shift W2/(2W0)+L2.
usage: modes_N.py N [N ...]"""
import sys,math
from math import comb
from functools import reduce
from sympy import QQ,ring
from sympy.polys.matrices import DomainMatrix
Rg,C,c=ring('C,c',QQ);z=1-c**2;O=Rg(0)
def mul(f,g,n):
    h=[O]*(n+1)
    for i,p in enumerate(f[:n+1]):
        if p:
            for j in range(min(len(g),n+1-i)):
                if g[j]: h[i+j]+=p*g[j]
    return h
def add(*fs): n=max(map(len,fs)); return [sum((f[i] for f in fs if i<len(f)),O) for i in range(n)]
def sc(k,f): return [k*p for p in f]
def exp(f,n):
    e=[Rg(1)]+[O]*n
    for k in range(1,n+1): e[k]=sum((QQ(i,k)*f[i]*e[k-i] for i in range(1,k+1) if i<len(f) and f[i]),O)
    return e
dC=lambda f:[p.diff(C) for p in f]; dc=lambda f:[p.diff(c) for p in f]
def pad(f,n): f=[Rg(p) for p in f]; return f+[O]*(n+1-len(f))
def eqs(a,b,W,q,n):
    m=lambda *f:reduce(lambda u,v:mul(u,v,n),f)
    a,b,W,q=(pad(f,n) for f in (a,b,W,q))
    aC,bC,ac,bc=dC(a),dC(b),dc(a),dc(b);K=add(pad([c],n),sc(-z,bc));nc=add(ac,sc(2,bc))
    E1=add(m(K,add(bC,sc(-1,aC))),sc(-z,dC(bc)),sc(z,m(bC,nc)))
    be=exp(sc(2,b),n);G=exp(sc(-2,a),n);Ni=m(q,q,G,exp(sc(-4,b),n));s2=1-C**2
    btt=m(W,add(sc(s2,dC(bC)),sc(-C,bC)));bt2=sc(s2,m(W,bC,bC));btat=sc(s2,m(W,bC,aC));bN=m(be,Ni);bG=m(be,G)
    mh=add(pad([1],n),sc(z,m(bN,bt2)),sc(-1,m(bG,K,K)),sc(-QQ(2,3)*z,be))
    E3=add(sc(2*z,m(bN,add(btt,sc(-1,bt2),sc(-1,btat)))),sc(2*z,m(bG,K,nc)),mh,sc(z,bN),sc(-QQ(4,3)*z,be))
    E2=add(m(K,mh),sc(-z,dc(mh)),sc(-z,m(bN,K)))
    return E1,E3,E2
def harm(p,k):   # coefficient of cos(k tau), polynomial in c
    r=O
    for (i,j),v in p.terms():
        if i>=k and (i-k)%2==0: r+=v*QQ((1 if k==0 else 2)*comb(i,(i-k)//2),2**i)*c**j
    return r
def mode(N):     # b-part of the static mode, top coefficient 1:  L c^m = m(m-3)c^(m-2)-((m+1)^2-5)c^m
    m=N-1;p={m:QQ(1)};lam=-(N*N-5)
    while m-2>=0 and m*(m-3)!=0:
        p[m-2]=p[m]*QQ(m*(m-3))/QQ(lam+(m-1)**2-5);m-=2
    b=sum((v*c**j for j,v in p.items()),O)
    d=sum((v*j*c**(j-2) for j,v in p.items() if j>=2),O)
    return b,b-z*d
def solve(n,a,b,W,q,N,res):
    W0=N*N-5
    pW=W+[QQ(0)]*(n+1-len(W));pq=q+[QQ(0)]*(n+1-len(q))
    E=eqs(a,b,pW,pq,n);src=(E[0][n],E[1][n],harm(E[2][n],0))
    par=(n*(N-1))%2;mons=[C**i*c**j for i in range(n%2,n+1,2) for j in range(par,n*(N-1)+1,2)]
    def lin(da,db,dq=0):
        e=eqs([O,da],[O,db],[W0],[1,dq],1);return e[0][1],e[1][1],harm(e[2][1],0)
    basis=[]
    for f in mons: basis+=[lin(f,O),lin(O,f)]
    if n%2: basis.append((O,2*z*((1-C**2)*b[1].diff(C).diff(C)-C*b[1].diff(C)),O))
    else: basis.append(lin(O,O,QQ(1)))
    vec=lambda v:{(k,m):x for k,p in enumerate(v) for m,x in p.terms()}
    cols=[vec(v) for v in basis];rhs={k:-x for k,x in vec(src).items()}
    jn=3 if N%2==0 else 2
    if n%2:
        for i,f in enumerate(mons):
            x=harm(f,1).coeff(c**jn)
            if x: cols[2*i+1][('N',0)]=x
    ks=sorted(set(k for co in cols for k in co)|set(rhs),key=str)
    M=DomainMatrix([[co.get(k,QQ(0)) for co in cols]+[rhs.get(k,QQ(0))] for k in ks],(len(ks),len(cols)+1),QQ)
    rr,piv=M.rref()
    ok=len(cols) not in piv
    print(f'  N={N} order {n}: unknowns {len(cols)}, rank {len([p for p in piv if p<len(cols)])}, solvable: {ok}',flush=True)
    if not ok: return False
    X=[QQ(0)]*len(cols)
    for r,p in enumerate(piv): X[p]=rr[r,len(cols)].element
    a.append(sum((X[2*i]*f for i,f in enumerate(mons)),O));b.append(sum((X[2*i+1]*f for i,f in enumerate(mons)),O))
    if n%2: W.append(X[-1]);q.append(QQ(0))
    else: q.append(X[-1]);W.append(QQ(0))
    F=eqs(a,b,W,q,n);assert all(not e[i] for e in F for i in range(n+1)),'full constraint fails'
    return True
def slope(N,b,q):      # L2 = < q2-2b2+2b1^2-2 d_t b1 * t1 >, t1'=-2 b1(x,x); mean over the irrational line t=x
    w=math.sqrt(N*N-5)
    # b as {(freq_t in units w, freq_x):coef} for product of cosines -> cos(k w t)cos(m x)
    def four(p):
        d={}
        for (i,j),v in p.terms():
            for r in range(i+1):
                for s in range(j+1):
                    key=(i-2*r,j-2*s);d[key]=d.get(key,0)+float(v)*comb(i,r)*comb(j,s)/2.0**(i+j)
        return d            # sum d e^{i(k w t+m x)}
    b1=four(b[1]);b2=four(b[2]);mean=float(q[2])
    mean+=-2*b2.get((0,0),0)
    for (k,m),v in b1.items(): mean+=2*v*b1.get((-k,-m),0)
    # t1=-2 sum v e^{i nu x}/(i nu), d_t b1=sum i k w v e^{i nu x}
    for (k,m),v in b1.items():
        nu=k*w+m; u=b1.get((-k,-m),0)       # t1 has partner -nu
        mean+=(-2)*(1j*k*w*v*(-2)*u/(1j*(-nu))).real
    return mean
if __name__=='__main__':
    for N in map(int,sys.argv[1:]):
        B,A=mode(N);a=[O,A*C];b=[O,B*C];W=[QQ(N*N-5)];q=[QQ(1),QQ(0)]
        r=eqs(a,b,W,q,1);assert all(not e[1] for e in r),'order 1'
        print(f'N={N}: b1=({B})cos, a1=({A})cos')
        if not solve(2,a,b,W,q,N,None): continue
        L2=slope(N,b,q) if N>3 else float('nan')
        if not solve(3,a,b,W,q,N,None): continue
        rel=float(W[2])/(2*(N*N-5))
        nb=float(B.compose(c,Rg(1)).coeff(1)) if B.compose(c,Rg(1)) else 0
        print(f'  q2={q[2]}  W2={W[2]}  omega2/omega0={rel:.6g}  slope L2={L2:.6g}  rotation shift={rel+L2:.6g}  b1(pole)={nb:.6g}  shift/b1(pole)^2={(rel+L2)/nb**2 if nb else 0:.6g}',flush=True)
