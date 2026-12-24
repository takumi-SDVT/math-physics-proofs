"""Exact (no truncation) check of the lattice statement, modulo a prime.
h_j = 1/2 M(p_j,p_j) + m2/2 M(q_j,q_j) + 1/2 M(d_j,d_j) + lam M(q_j,q_j)^2 in S(sp(2L)).
Spans what is reachable from the h_j by brackets whose total degree in M never exceeds 3 (full closure in degree <=2, random brackets in degree 3),
then compares with  P0 = { f in P : (df/dM)(M0) e = 0 },  M0 = rho e e^T, rho = -m2/(4 lam), e(q_j)=1, e(p_j)=0.
Usage: python3 check_lattice_exact.py L m2 lam"""
import sys, itertools, numpy as np
p=32003
L,m2,lam=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); n=2*L; K=3
inv=lambda a:pow(a%p,p-2,p)
w=np.zeros((n,n),int)
for j in range(L): w[j,L+j]=1; w[L+j,j]=-1
var=[(a,b) for a in range(n) for b in range(a,n)]; vi={v:i for i,v in enumerate(var)}
I=lambda a,b:vi[min(a,b),max(a,b)]; d=len(var)
br={}
for x,(a,b) in enumerate(var):
    for y,(c,e) in enumerate(var):
        r={}
        for s,u,v,t in((a,c,b,e),(a,e,b,c),(b,c,a,e),(b,e,a,c)):
            if w[s,u]: r[I(v,t)]=r.get(I(v,t),0)+int(w[s,u])
        br[x,y]=[(k,c0) for k,c0 in r.items() if c0]
mons=[m for k in range(1,K+1) for m in itertools.combinations_with_replacement(range(d),k)]
mi={m:i for i,m in enumerate(mons)}; D=len(mons)
deg=np.array([len(m) for m in mons])
def B(f,g):
    r={}
    for a,ca in f.items():
        for b,cb in g.items():
            for i in range(len(a)):
                for j in range(len(b)):
                    rest=a[:i]+a[i+1:]+b[:j]+b[j+1:]
                    for k,c in br[a[i],b[j]]:
                        key=tuple(sorted(rest+(k,))); r[key]=(r.get(key,0)+ca*cb*c)%p
    return {k:v for k,v in r.items() if v}
class Span:
    def __init__(s): s.rows=np.zeros((0,D),np.int64); s.piv=[]
    def reduce(s,v):
        v=v%p
        if s.piv: v=(v-(v[s.piv]@s.rows)%p)%p
        return v
    def add(s,v):
        v=s.reduce(v); nz=np.nonzero(v)[0]
        if len(nz)==0: return False
        c=nz[-1]                      # pivot = highest-degree monomial
        v=v*inv(int(v[c]))%p
        if s.piv: s.rows=(s.rows-np.outer(s.rows[:,c],v))%p
        s.rows=np.vstack([s.rows,v]); s.piv.append(c); return True
def vec(f):
    v=np.zeros(D,np.int64)
    for k,c in f.items(): v[mi[k]]=c
    return v
top=lambda f:max(map(len,f))
h=[]
for j in range(L):
    f={}
    def add(k,c): f[k]=(f.get(k,0)+c)%p
    t=(j+1)%L; hf=inv(2)
    add((I(L+j,L+j),),hf); add((I(j,j),),hf*m2); add((I(t,t),),hf); add((I(j,j),),hf); add((I(j,t),),-1)
    x=I(j,j); add((x,x),lam); h.append({k:c for k,c in f.items() if c})
def rref(A):                          # pivot = highest-degree monomial
    A=A[:,::-1]%p; r=0; piv=[]
    for c in range(D):
        nz=np.nonzero(A[r:,c])[0]
        if len(nz)==0: continue
        i=nz[0]+r
        if i!=r: A[[r,i]]=A[[i,r]]
        A[r]=A[r]*inv(int(A[r,c]))%p
        o=A[:,c].copy(); o[r]=0; k=np.nonzero(o)[0]
        if len(k): A[k]=(A[k]-np.outer(o[k],A[r]))%p
        piv.append(D-1-c); r+=1
        if r==len(A): break
    return A[:r,::-1],piv
rng=np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 0)
S=Span(); els=[]; q=list(h)          # stage 1: full closure inside degree <= 2
while q:
    f=q.pop(0)
    if not f or not S.add(vec(f)): continue
    els.append(f)
    for g in els:
        if top(f)+top(g)-1<=2 or (len(els)<=L):   # h with h: the degree-3 part cancels, keep if so
            b=B(f,g)
            if b and top(b)<=2: q.append(b)
print(' degree <=2 closure:',len(els),flush=True)
low=els; two=[f for f in low if top(f)==2]
new3=[]                               # stage 2: random brackets landing in degree 3
def comb(fs):
    r={}
    for f in fs:
        c=int(rng.integers(1,p))
        for k,v in f.items(): r[k]=(r.get(k,0)+c*v)%p
    return {k:v for k,v in r.items() if v}
want=sum(deg==3)+80
while len(new3)<want:
    pick=lambda:comb([two[i] for i in rng.integers(len(two),size=4)]); new3.append(B(pick(),pick()))
R,pv=rref(np.vstack([S.rows]+[vec(f)[None] for f in new3 if f]))
S.rows=np.ascontiguousarray(R); S.piv=pv
piv=np.array(S.piv); r=[int((deg[piv]==k).sum()) for k in(1,2,3)]
print('L',L,'m2',m2,'lam',lam,'rank by top degree',r,'of',[int((deg==k).sum()) for k in(1,2,3)])
rho=(-m2*inv(4*lam))%p
M0=lambda k:rho if var[k][1]<L else 0
def grad_e(f):                         # (df/dM)(M0) e, with d/dM symmetric
    out=[0]*n
    for m,c in f.items():
        for i in range(len(m)):
            z=c
            for k in m[:i]+m[i+1:]: z=z*M0(k)%p
            a,b=var[m[i]]
            if b<L: out[a]=(out[a]+z)%p
            if a<L: out[b]=(out[b]+z)%p
    return out
bad=0
for row in S.rows:
    f={mons[i]:int(row[i]) for i in np.nonzero(row)[0]}
    bad+=any(grad_e(f))
print('elements violating criticality at the uniform vacuum:',bad)
for name,k in(('M(q0,q0)',I(0,0)),('M(q0,p0)',I(0,L))):
    print(name,'in span:',not S.reduce(vec({(k,):1})).any())
print('M(q0,q0)^2 in span:',not S.reduce(vec({(I(0,0),)*2:1})).any())
