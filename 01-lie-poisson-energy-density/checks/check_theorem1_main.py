# Independent check of P_k = {g,J_k} (own code). sl(n), polynomials in the x_ij, mod p; brackets of random elements.
import numpy as np, itertools, sys, time
p=32003; n=int(sys.argv[1]); K=int(sys.argv[2]); PK=int(sys.argv[3]) if len(sys.argv)>3 else K; rng=np.random.default_rng(1)
def E(i,j): m=np.zeros((n,n),int); m[i,j]=1; return m
B=[] if n==0 else [E(i,j) for i in range(n) for j in range(n) if i!=j]+[E(i,i)-E(i+1,i+1) for i in range(n-1)]
off=[(i,j) for i in range(n) for j in range(n) if i!=j]; d=len(B)
def co(M):
    v=[M[i,j] for i,j in off]; s=0
    for i in range(n-1): s+=M[i,i]; v.append(s)
    return np.array(v)
C=None if n==0 else np.array([[co(B[a]@B[b]-B[b]@B[a]) for b in range(d)] for a in range(d)])%p
if n==0: exec(open('g2.py').read())
mons={};idx={}
for k in range(0,K+1):
    mons[k]=[tuple(c) for c in itertools.combinations_with_replacement(range(d),k)]; idx[k]={m:i for i,m in enumerate(mons[k])}
# derivative maps: S_k -> d copies of S_{k-1}; multiplication by x_a : S_{k} -> S_{k+1}
def dermap(k):
    T=[]
    for a in range(d):
        r=[];c=[];v=[]
        for i,m in enumerate(mons[k]):
            q=m.count(a)
            if q: l=list(m); l.remove(a); r.append(i);c.append(idx[k-1][tuple(l)]);v.append(q)
        T.append((np.array(r),np.array(c),np.array(v)))
    return T
DM={k:dermap(k) for k in range(1,K+1)}
def der(f,k): 
    out=np.zeros((d,len(mons[k-1])),np.int64)
    for a in range(d):
        r,c,v=DM[k][a]; out[a,c]=f[r]*v%p
    return out
MT={}
def table(a,b):
    if (a,b) not in MT:
        MT[a,b]=np.array([[idx[a+b][tuple(sorted(x+y))] for y in mons[b]] for x in mons[a]])
    return MT[a,b]
def mul(f,g,a,b):
    o=np.zeros(len(mons[a+b]),np.int64); nz=np.nonzero(f)[0]; t=table(a,b)
    for i in nz: np.add.at(o,t[i],f[i]*g%p)
    return o%p
def br(f,g,a,b):
    df,dg=der(f,a),der(g,b); o=np.zeros(len(mons[a+b-1]),np.int64)
    # sum C[i,j,k] x_k df_i dg_j
    for k in range(d):
        W=C[:,:,k]@dg%p
        s=np.zeros(len(mons[a+b-2]),np.int64)
        for i in range(d):
            if df[i].any() and W[i].any(): s=(s+mul(df[i],W[i],a-1,b-1))%p
        o=(o+mul(np.eye(d,dtype=np.int64)[k],s,1,a+b-2))%p
    return o
def rowred(M):
    M=M.copy()%p; r=0
    for c in range(M.shape[1]):
        q=np.nonzero(M[r:,c])[0]
        if len(q)==0: continue
        q=q[0]+r; M[[r,q]]=M[[q,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        h=np.nonzero(M[:,c])[0]; h=h[h!=r]; M[h]=(M[h]-np.outer(M[h,c],M[r]))%p
        r+=1
        if r==M.shape[0]: break
    return M[:r]
rnd=lambda S:rng.integers(0,p,len(S))@S%p
X=np.eye(d,dtype=np.int64)
e2=np.zeros(len(mons[2]),np.int64); a=TOP if n==0 else off.index((0,n-1)); e2[idx[2][(a,a)]]=1
V=e2[None]
while True:
    N=rowred(np.vstack([V]+[br(X[a],v,1,2) for a in range(d) for v in V])); 
    if len(N)==len(V): break
    V=N
P={2:V};J={2:V}
for k in range(3,K+1):
    J[k]=rowred(np.array([mul(X[a],v,1,k-1) for a in range(d) for v in J[k-1]])) if k==3 else rowred(np.vstack([mul(X[a],v,1,k-1)[None] for a in range(d) for v in J[k-1]]))
    need=len(J[k])+15
    if k>PK: print(f'n={n} k={k}: S={len(mons[k])} J={len(J[k])}',flush=True); continue
    gJ=rowred(np.array([br(rnd(X),rnd(J[k]),1,k) for _ in range(need)]))
    P[k]=rowred(np.array([br(rnd(P[2]),rnd(P[k-1]),2,k-1) for _ in range(need)]))
    both=len(rowred(np.vstack([P[k],gJ])))
    print(f"sl({n}) k={k}: S={len(mons[k])} J={len(J[k])} P={len(P[k])} gJ={len(gJ)} P+gJ={both}",flush=True)
