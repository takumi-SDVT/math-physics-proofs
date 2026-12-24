"""Exact (rational) power series in eps of the periodic solution, order by order.  y=cos^2 x, C=cos(w t), z=1-y.
a=sum eps^n a_n(C,y), b likewise, W=w^2=4+eps^2 W2+..., q=1+eps^2 q2+...   A=e^a, R=sin x e^b, N=A R^2/(q sin^2 x), Lambda=2."""
import sys,time
from sympy import QQ,ring,Rational,sqrt
from sympy.polys.matrices import DomainMatrix
Rg,C,y=ring('C,y',QQ);z=1-y;O=Rg(0)
NM=int(sys.argv[1]) if len(sys.argv)>1 else 6
class S(list): pass
def mul(f,g,n):
    h=[O]*(n+1)
    for i,p in enumerate(f[:n+1]):
        if p:
            for j in range(min(len(g),n+1-i)):
                if g[j]: h[i+j]+=p*g[j]
    return h
def add(*fs): n=max(map(len,fs)); return [sum((f[i] for f in fs if i<len(f)),O) for i in range(n)]
def sc(c,f): return [c*p for p in f]
def exp(f,n):  # f[0]=0
    e=[Rg(1)]+[O]*n
    for k in range(1,n+1): e[k]=sum((QQ(i,k)*f[i]*e[k-i] for i in range(1,k+1) if i<len(f) and f[i]),O)
    return e
dC=lambda f:[p.diff(C) for p in f]; dy=lambda f:[p.diff(y) for p in f]
one=lambda n:[Rg(1)]+[O]*n
def eqs(a,b,W,q,n):
    m=lambda *f:__import__('functools').reduce(lambda u,v:mul(u,v,n),f)
    a=a+[O]*(n+1-len(a));b=b+[O]*(n+1-len(b));W=[Rg(w) for w in W]+[O]*(n+1-len(W));q=[Rg(v) for v in q]+[O]*(n+1-len(q))
    aC,bC,ay,by=dC(a),dC(b),dy(a),dy(b);k=add(one(n),sc(-2*z,by));ny=add(ay,sc(2,by))
    E1=add(m(k,add(bC,sc(-1,aC))),sc(-2*z,dC(by)),sc(2*z,m(bC,ny)))
    be=exp(sc(2,b),n);G=exp(sc(-2,a),n);Ni=m(q,q,G,exp(sc(-4,b),n));s2=1-C**2
    btt=m(W,add(sc(s2,dC(bC)),sc(-C,bC)));bt2=sc(s2,m(W,bC,bC));btat=sc(s2,m(W,bC,aC));bN=m(be,Ni);bG=m(be,G)
    mh=add(one(n),sc(z,m(bN,bt2)),sc(-y,m(bG,k,k)),sc(-QQ(2,3)*z,be))
    E3=add(sc(2*z,m(bN,add(btt,sc(-1,bt2),sc(-1,btat)))),sc(4*y*z,m(bG,k,ny)),mh,sc(z,bN),sc(-QQ(4,3)*z,be))
    E2=add(m(k,mh),sc(-2*z,dy(mh)),sc(-z,m(bN,k)))
    return E1,E3,E2
def cheb(p,d):  # time average over tau of polynomial in C
    from math import comb
    r=O
    for (i,j),c in p.terms():
        if i%2==0:r+=c*QQ(comb(i,i//2),2**i)*y**j
    return r
def lin(da,db,dq=0):
    e1,e3,e2=eqs([O,da],[O,db],[4],[1,dq],1);return e1[1],e3[1],e2[1]
a=[O,(6*(2*y-1)-1)*C];b=[O,(1+4*y)*C];W=[QQ(4)];q=[QQ(1),QQ(0)]
print('order 1 residual zero:',all(not e[1] for e in eqs(a,b,W,q,1)))
t0=time.time()
for n in range(2,NM+1):
    E=eqs(a,b,W+[QQ(0)]*(n+1-len(W)),q+[QQ(0)]*(n+1-len(q)),n);src=(E[0][n],E[1][n],cheb(E[2][n],0))
    basis=[];mons=[C**i*y**j for i in range(n%2,n+1,2) for j in range(n+1)]
    for f in mons:
        for w in (0,1):
            l=lin(f if w==0 else O,O if w==0 else f);basis.append((l[0],l[1],cheb(l[2],0)))
    D=lambda p:(1-C**2)*p.diff(C).diff(C)-C*p.diff(C)
    if n%2: basis.append((O,2*z*D(b[1]),O))              # W_{n-1}
    else: l=lin(O,O,QQ(1));basis.append((l[0],l[1],cheb(l[2],0)))   # q_n
    # normalisation (odd n): projection of cos(tau) part of b on the kernel: fix coefficient of y^1 in the first harmonic =0
    from math import comb
    def norm(p):
        return sum((c*QQ(2*comb(i,(i-1)//2),2**i) for (i,j),c in p.terms() if i%2 and j==1),QQ(0))
    keys={};rows=[]
    vec=lambda v:{(k,m):c for k,p in enumerate(v) for m,c in p.terms()}
    cols=[vec(v) for v in basis];rhs={k:-c for k,c in vec(src).items()}
    if n%2:
        for i,f in enumerate(mons):
            c=norm(f)
            if c:cols[2*i+1][('N',0)]=c
    ks=sorted(set(k for c in cols for k in c)|set(rhs),key=str)
    M=DomainMatrix([[c.get(k,QQ(0)) for c in cols]+[rhs.get(k,QQ(0))] for k in ks],(len(ks),len(cols)+1),QQ)
    rr,piv=M.rref();assert len(cols) not in piv,'no solution at order %d'%n
    assert len(piv)==len(cols),('not unique',len(piv),len(cols))
    X=[rr[i,len(cols)].element for i in range(len(cols))]
    a.append(sum((X[2*i]*f for i,f in enumerate(mons)),O));b.append(sum((X[2*i+1]*f for i,f in enumerate(mons)),O))
    if n%2: W.append(X[-1]);q.append(QQ(0))
    else: q.append(X[-1]);W.append(QQ(0))
    full=eqs(a,b,W+[QQ(0)]*(n+1-len(W)),q+[QQ(0)]*(n+1-len(q)),n)
    print('order',n,'solved, unique; E1,E3,E2 (full, not only average) zero:',all(not e[i] for e in full for i in range(n+1)),'W_%d=%s'%(n-1,W[n-1]) if n%2 else 'q_%d=%s'%(n,q[n]),'%.0fs'%(time.time()-t0),flush=True)
W2=W[2] if len(W)>2 else 0;print('w2 =',W2/4,float(W2/4)); 
if len(W)>4:
    w2=W2/4;w4=(W[4]-w2*w2)/4;print('w4 =',w4,float(w4));e=.002;print('w(.002)=%.13f (from orders<=5)'%float(2+w2*QQ(4,10**6)+w4*QQ(16,10**12)))
# compare with periodic_scalar.py, whose eps is half the coefficient of cos(wt)cos(2x) in b
def c2(p):   # coefficient of cos(tau)cos(2x)
    r=QQ(0)
    for (i,j),c in p.terms():
        if i%2 and j>=1:r+=c*QQ(2*comb(i,(i-1)//2),2**i)*QQ(2*comb(2*j,j-1),4**j)
    return r
if NM>=5:
    al=[c2(b[k])/2 for k in range(1,NM+1)]
    for e0,num in ((.002,1.999681533694),(.005,1.998012649484),(.001,1.999920365851)):
        e=e0
        for _ in range(50): e=e0-sum(float(al[k-1])*e**k for k in range(2,NM+1))
        print('eps=%g series w=%.12f  collocation w=%.12f'%(e0,sum(float(W[k])*e**k for k in range(len(W)))**.5,num))
print('W =',[str(w) for w in W],[('%.4g'%abs(float(W[k]))**(1/k)) for k in range(2,len(W),2)])
