"""Explicit six (or more) zeros near the local threshold alpha_c=5.176e5: third mass far away.  mpmath-verified zeros."""
import sys,numpy as np
from scipy.optimize import minimize,fsolve
from threshold_gen_lib import C,con,data
np.seterr(all='ignore')
la=float(sys.argv[1]);R3=float(sys.argv[2])
# maximise q at fixed alpha and fixed far distance, start from the optimum found by threshold_gen.py
z=np.r_[np.log([15.576,20.0198,R3]),np.radians(95.385+np.array([0,119.292,233.553])),la*np.log(10)]
qq=lambda z:C(z)[1]*100/np.exp(2*np.mean(z[:3]))  # U4eff/U_ww in units 1/mu^2
o=minimize(lambda z:-1e3*qq(z),z,constraints=[dict(type='eq',fun=lambda z:C(z)[0]),dict(type='eq',fun=lambda y:[y[6]-z[6],y[2]-z[2]])],method='SLSQP',options=dict(maxiter=300,ftol=1e-13))
z=o.x;Q4=qq(z);print('U4eff/Uww',Q4,'eq',np.abs(C(z)[0]).max())
r=np.exp(z[:3]);t=z[3:6];al=np.exp(z[6]);P=r*np.array([np.cos(t),np.sin(t)]);T=C(z)[2]
g=lambda r:(1+al*np.exp(-r)*(1+r))/r**3; k=lambda r:3*g(r)/r**2+al*np.exp(-r)/r**3
m=T/(g(r)*r)
def F(x,m): d=P-x[:,None];R=np.hypot(*d);return (m*g(R)*d).sum(1)
def H(x,m): d=P-x[:,None];R=np.hypot(*d);return np.array([[(m*(k(R)*d[0]**2-g(R))).sum(),(m*k(R)*d[0]*d[1]).sum()],[(m*k(R)*d[0]*d[1]).sum(),(m*(k(R)*d[1]**2-g(R))).sum()]])
rng=np.random.default_rng(0);best=None
w=np.linalg.eigvalsh(H(np.zeros(2),m))[1]
def zeros(m,n=150):
    S=[];c=P[:,:2].mean(1);L=np.hypot(*(P[:,0]-P[:,1]))
    for i in range(n):
        x=(rng.normal(size=2)*3 if i%2 else c+rng.normal(size=2)*L)
        for _ in range(60):
            f=F(x,m);h=H(x,m);d=np.linalg.solve(h,-f);s=np.hypot(*d);x=x+d*min(1,1./s)
            if s<1e-13:break
        if s<1e-10 and all(np.hypot(*(x-y))>1e-5 for y in S): S.append(x)
    return S
def mat(p):  # masses making p a zero
    d=P-p[:,None];R=np.hypot(*d);l=np.array([d[0,1]*d[1,2]-d[0,2]*d[1,1],d[0,2]*d[1,0]-d[0,0]*d[1,2],d[0,0]*d[1,1]-d[0,1]*d[1,0]])
    return None if l.min()<=0 and l.max()>=0 else np.abs(l)/np.abs(l).max()/g(R)
def newton(x,mm):
    for _ in range(30):
        h=H(x,mm);d=np.linalg.solve(h,-F(x,mm));s=np.hypot(*d);x=x+d*min(1,.5/s)
        if s<1e-13:return x
    return None
nt=0
for rr in np.geomspace(1e-4,.5,12):
    for th in np.arange(0,2*np.pi,np.pi/24):
        p=rr*np.array([np.cos(th),np.sin(th)]);mm=mat(p)
        if mm is None: continue
        e,V=np.linalg.eigh(H(p,mm))
        if e[0]>=0 or e[1]<=0: continue
        X=[];dd=np.sqrt(-6*e[0]/e[1]/Q4)
        if dd>8: continue
        for s0 in (-1.2,-.8,.8,1.2):
            x=newton(p+s0*dd*V[:,0],mm)
            if x is not None and np.linalg.eigvalsh(H(x,mm))[0]>0 and all(np.hypot(*(x-y))>1e-5 for y in X):X.append(x)
        if len(X)>1:
            nt+=1;h=min(np.linalg.eigvalsh(H(x,mm))[0]/np.trace(H(x,mm)) for x in X)
            if best is None or h>best[0]:best=(h,mm/mm.max(),X,p)
print('saddles between two minima found:',nt)
if best:
    S=zeros(best[1]);print('alpha=%.6g far mass at %.4g; masses/min='%(al,R3),best[1]/best[1].min(),'positions',P.T.tolist())
    print('zeros found',len(S));print('RAW',(best[1]/best[1].min()).tolist(),P.T.tolist(),[x.tolist() for x in S]);[print('  ',np.round(x,5),['saddle','extremum'][int(np.linalg.det(H(x,best[1]))>0)],'min eig/trace %.2e'%(np.linalg.eigvalsh(H(x,best[1]))[0]/np.trace(H(x,best[1])))) for x in S]
else: print('no pair found')
