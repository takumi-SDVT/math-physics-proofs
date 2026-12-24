# end-to-end attack on Theorem A/B: random masses, triangles (N=3) and tetrahedra (N=4); count local minima of V in the span
# usage: python3 attack.py SEED [SECONDS]
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1])); worst=0; cnt={}
def one(N):
    n=N-1
    for _ in range(100):
        a=rng.normal(size=(N,n)); a*=np.exp(rng.normal(0,.8,size=n)); 
        if abs(np.linalg.det(a[1:]-a[0]))>1e-2: break
    L=np.exp(rng.uniform(np.log(2),np.log(200))); a=a/np.linalg.norm(a[1]-a[0])*L
    al=3175. if rng.random()<.6 else rng.uniform(100,3175)
    # masses chosen so that a random interior point is critical (gives many configurations with a minimum)
    lam=rng.dirichlet(np.ones(N)*rng.uniform(.5,5)); p=lam@a; r=np.linalg.norm(p-a,axis=1); f=(1+al*(1+r)*np.exp(-r))/r**3; m=lam/f; lm=np.log(m)-np.log(m).max()
    m=np.exp(lm)
    def V(x):
        d=x-a; r=np.sqrt((d*d).sum(1)); y=al*np.exp(-r); v=(m*(1+y)/r).sum(); g=-((m*(1+y*(1+r))/r**3)[:,None]*d).sum(0); return np.log(v),g/v
    found=[]
    for _ in range(40):
        x=rng.dirichlet(np.ones(N))@a; R=minimize(V,x,jac=True,method='BFGS',options=dict(gtol=1e-11,maxiter=500)); x=R.x
        d=x-a; r=np.sqrt((d*d).sum(1)); y=al*np.exp(-r); 
        A=m*(1+y*(1+r))/r**3; B=m*(3+y*(3+3*r+r*r))/r**5; H=(B[:,None,None]*(d[:,:,None]*d[:,None,:])).sum(0)-A.sum()*np.eye(n)
        g=np.linalg.norm((A[:,None]*d).sum(0))/(A*r).sum()
        if g<1e-7 and r.min()>1e-6*L and np.linalg.eigvalsh(H)[0]>0 and all(np.linalg.norm(x-q)>1e-4*L for q in found): found.append(x)
    return len(found),al,L,a,m
import time; t=time.time()
T=float(sys.argv[2]) if len(sys.argv)>2 else 95
while time.time()-t<T:
    N=3 if rng.random()<.6 else 4
    k,*c=one(N); cnt[(N,k)]=cnt.get((N,k),0)+1
    if k>1: print('TWO MINIMA',N,c)
print(cnt)
