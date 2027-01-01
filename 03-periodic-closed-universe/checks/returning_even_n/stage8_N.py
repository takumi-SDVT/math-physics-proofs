"""As in ../returning_odd_n, for N of either parity (one line changed: the exponents in "mons").
Stage 8: X as a function of (j,k) on the conic j^2-(N^2-5)k^2=5, with j formal.
Perturbation = y^j G(y), y=e^{ix}; G = Laurent polynomial/(y-1/y)^s with coefficients in Q. d/dc(y^j G)=2 y^j (jG+yG')/(y-1/y)."""
import sys
import os;sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','returning_n5'))
from flint import fmpq,fmpq_poly,fmpq_mat
from sympy import QQ
import modes_N as M
Q=lambda x:fmpq(int(x.numerator),int(x.denominator)) if not isinstance(x,(int,fmpq)) else fmpq(x)
D=fmpq_poly([-1,0,1])          # y^2-1 ; y-1/y = D/y
class L:                        # p(y) y^{-n} / (y-1/y)^s
    __slots__=('p','n','s')
    def __init__(S,p,n=0,s=0): S.p=p;S.n=n;S.s=s
    def up(S,n,s):              # raise s,n
        p=S.p;k=s-S.s;p=p*D**k;m=S.n+k; return p*fmpq_poly([0]*(n-m)+[1]) if n>=m else None
    def __add__(a,b):
        if not isinstance(b,L): b=L(fmpq_poly([b]))
        s=max(a.s,b.s);n=max(a.n+s-a.s,b.n+s-b.s);return L(a.up(n,s)+b.up(n,s),n,s)
    __radd__=__add__
    def __mul__(a,b):
        if isinstance(b,L): return L(a.p*b.p,a.n+b.n,a.s+b.s)
        return L(a.p*b,a.n,a.s)
    __rmul__=__mul__
    def ydy(a):                 # y d/dy
        # y d/dy [p y^-n (y-1/y)^-s] = (y p' - n p) y^-n (..)^-s - s p y^-n (y+1/y)(..)^{-s-1}
        q=L(fmpq_poly([0,1])*a.p.derivative()-a.n*a.p,a.n,a.s)
        return q+L(-a.s*a.p*fmpq_poly([1,0,1]),a.n+1,a.s+1) if a.s else q
    def zero(a): return a.p.degree()<0
Y=lambda p,n:L(fmpq_poly(p),n)
c=Y([fmpq(1,2),0,fmpq(1,2)],1);one=Y([1],0)
def frompoly(pc):               # polynomial in c -> Laurent
    r=Y([0],0);
    for (i,j_),v in pc.terms():
        assert i==0;t=one
        for _ in range(j_): t=t*c
        r=r+t*Q(v)
    return r
z=one+(c*c)*fmpq(-1)
def dc0(f): g=f.ydy();return L(g.p*2,g.n,g.s+1)
def run(j,k,verbose=False,W=None):
    """returns X"""
    N=NN;W0=fmpq(N*N-5)
    def dcj(f): g=f.ydy()+f*j;return L(g.p*2,g.n,g.s+1)
    T=2
    def mul(f,g):
        h={}
        for (e,d,m),p in f.items():
            for (e2,d2,m2),r in g.items():
                if e+e2<=T and d+d2<=1:
                    key=(e+e2,d+d2,m+m2);t=p*r;h[key]=h[key]+t if key in h else t
        return h
    def add(*fs):
        h={}
        for f in fs:
            for key,p in f.items(): h[key]=h[key]+p if key in h else p
        return h
    sc=lambda s,f:{key:p*s for key,p in f.items()}
    dx=lambda f:{key:(dcj(p) if key[1] else dc0(p)) for key,p in f.items()}
    ONE={(0,0,0):one};zz={(0,0,0):z}
    zm=lambda s,f:{key:z*p*s for key,p in f.items()}
    def exp(f):
        r=ONE;t=ONE
        for n in range(1,4): t=sc(fmpq(1,n),mul(t,f));r=add(r,t)
        return r
    def eqs(a,b,Wd,q):
        Dt=lambda f:{(e,d,m):p*(d*k+m) for (e,d,m),p in f.items()}
        m=lambda f,*g:m(mul(f,g[0]),*g[1:]) if g else f
        neg=fmpq(-1)
        at,bt,ac,bc=Dt(a),Dt(b),dx(a),dx(b);K=add({(0,0,0):c},zm(neg,bc));nc=add(ac,sc(fmpq(2),bc))
        E1=add(m(K,add(bt,sc(neg,at))),zm(neg,Dt(bc)),zm(fmpq(1),m(bt,nc)))
        be=exp(sc(fmpq(2),b));G=exp(sc(fmpq(-2),a));bN=m(be,q,q,G,exp(sc(fmpq(-4),b)));bG=m(be,G)
        btt=sc(neg,m(Wd,Dt(bt)));bt2=sc(neg,m(Wd,bt,bt));btat=sc(neg,m(Wd,bt,at))
        mh=add(ONE,zm(fmpq(1),m(bN,bt2)),sc(neg,m(bG,K,K)),zm(fmpq(-2,3),be))
        E3=add(zm(fmpq(2),m(bN,add(btt,sc(neg,bt2),sc(neg,btat)))),zm(fmpq(2),m(bG,K,nc)),mh,zm(fmpq(1),bN),zm(fmpq(-4,3),be))
        return E1,E3
    fa,fb,q2,W2=BG
    fa=dict(fa);fb=dict(fb)
    # mode j: psi=sin jx/sin x -> y^j/(y-1/y); b=psi+cot psi_x ; a=(2-j^2)psi-2cot psi_x.  psi_x -> i(...) , cot=i(y+1/y)/(y-1/y)
    psi=L(fmpq_poly([1]),0,1);px=psi.ydy()+psi*j   # d/dx = i*px ; cot*d/dx = -(y+1/y)/(y-1/y)*px
    cp=L(px.p*fmpq_poly([1,0,1]),px.n+1,px.s+1)*fmpq(-1)
    nb=j*(4-j*j)/3   # b at the centre is j(4-j^2)/3
    fb[(0,1,0)]=psi+cp;fa[(0,1,0)]=psi*(2-j*j)+cp*fmpq(-2)
    q={(0,0,0):one,(2,0,0):one*q2};Wd=lambda w:{(0,0,0):one*W0,(2,0,0):one*w}
    E=eqs(fa,fb,Wd(W2),q)
    assert all(p.zero() for x in E for key,p in x.items() if key[1]==0 or key[0]==0),'background or mode wrong'
    def solve(e,m,extra=False):
        E=eqs(fa,fb,Wd(fmpq(0)) if extra else Wd(W2),q);key=(e,1,m)
        src=[x[key] for x in E];s=S0;R=(NN-1)*e+s
        mons=[L(fmpq_poly([0]*(r+R)+[1]),R,s) for r in range(-R,R+1) if (r-(NN-1)*e)%2==0]   # numerator exponents: even for odd N; (N-1)e mod 2 in general
        cols=[]
        for f in mons:
            for w in (0,1):
                l=eqs({(0,1,m):f} if w==0 else {},{(0,1,m):f} if w else {},{(0,0,0):one*W0},ONE)
                cols.append([x.get((0,1,m),one*0) for x in l])
        if extra:
            E2=eqs(fa,fb,Wd(fmpq(1)),q);cols.append([E2[i][key]+src[i]*fmpq(-1) for i in (0,1)])
        allv=cols+[src];ss=max(x.s for v in allv for x in v);nn=max(x.n+ss-x.s for v in allv for x in v)
        vec=[[x.up(nn,ss) for x in v] for v in allv];dg=max(p.degree() for v in vec for p in v)+1
        rows=[[v[i][d] if d<=v[i].degree() else fmpq(0) for v in vec] for i in(0,1) for d in range(dg)]
        for r in rows:r[-1]=-r[-1]
        rows=[r for r in rows if any(x!=0 for x in r)]
        MM=fmpq_mat(rows);rr,rk=MM.rref();n=len(cols)
        piv=[];
        for r in range(rk):
            for t in range(n+1):
                if rr[r,t]!=0: piv.append(t);break
        assert n not in piv,('unsolvable',e,m)
        Xv=[fmpq(0)]*n
        for r,t in enumerate(piv): Xv[t]=rr[r,n]
        if verbose: print('  e',e,'m',m,'unknowns',n,'rank',rk)
        # certificate: all rows used; ranks of the full system
        if extra:
            Rn=fmpq_mat([[r[i] for i in range(n-1)] for r in rows]).rref()[1]
            CERT.append(('order2',len(rows),n,rk,Rn))
        else: CERT.append(('order1',len(rows),n,rk))
        if extra: assert n-1 in piv;return Xv
        A=[one*0,one*0]
        for i,f in enumerate(mons):
            for w in(0,1):
                if Xv[2*i+w]!=0:A[w]=A[w]+f*Xv[2*i+w]
        fa[key]=A[0];fb[key]=A[1]
    solve(1,1);solve(1,-1);Xv=solve(2,0,True);return Xv[-1]
def background():
    N=NN;W0=N*N-5;B,A=M.mode(N);a=[M.O,A*M.C];b=[M.O,B*M.C];W=[QQ(W0)];q=[QQ(1),QQ(0)]
    assert M.solve(2,a,b,W,q,N,None) and M.solve(3,a,b,W,q,N,None)
    def fo(p,e):
        r={}
        for k in range(6):
            h=M.harm(p,k)
            if h:
                h=frompoly(h)
                if k==0:r[(e,0,0)]=h
                else:r[(e,0,k)]=h*fmpq(1,2);r[(e,0,-k)]=h*fmpq(1,2)
        return r
    return {**fo(a[1],1),**fo(a[2],2)},{**fo(b[1],1),**fo(b[2],2)},Q(q[2]),Q(W[2])
CERT=[];NN=5;BG=None;S0=3
def init(N):
    global NN,BG
    NN=N;BG=background()
if __name__=='__main__':
    import time
    for N,j,k in((5,85,19),(7,73,11)):
        init(N);t=time.time();X=run(fmpq(j),fmpq(k),True);print(N,X,int(X.p)/int(X.q),'W2',BG[3],time.time()-t,CERT[-3:])
