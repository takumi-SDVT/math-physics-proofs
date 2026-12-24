"""Smallest alpha at which one maximum of V can split into two, over all triangles (local mechanism; numerical).
Usage: python3 threshold_gen.py SEED SECONDS SPREAD"""
import sys,time,numpy as np
from scipy.optimize import least_squares,minimize
from threshold_gen_lib import C,con
np.seterr(all='ignore')
z0=np.r_[np.log([19.588327,25.975962,25.975962]),np.radians([90,270-46.32819,270+46.32819]),8.28437894*np.log(10)]
print('at symmetric point',C(z0))
rng=np.random.default_rng(int(sys.argv[1]));t0=time.time();best=[]
while time.time()-t0<float(sys.argv[2]):
    s=float(sys.argv[3])*rng.random(); z=z0+s*np.r_[rng.normal(size=3),rng.normal(size=3)*.6,0];z[6]=rng.uniform(19,28)
    o=least_squares(lambda z:np.r_[C(z)[0],min(0,C(z)[1]-.05),np.minimum(0,C(z)[2]-.002),min(0,C(z)[3])],z,max_nfev=60,x_scale=np.r_[np.ones(6),3])
    e,q,T,w=C(o.x)
    if np.abs(e).max()>1e-6 or q<0 or T.min()<0 or w<0: continue
    m=minimize(lambda z:z[6],o.x,constraints=con,method='SLSQP',options=dict(maxiter=300,ftol=1e-11)); e,q,T,w=C(m.x)
    # runaways (alpha -> 0 or distances beyond 1e30) satisfy the normalised conditions only within rounding; alpha <= 3175 is excluded by the theorem
    if m.x[6]<0 or np.abs(m.x[:3]).max()>69: continue
    if np.abs(e).max()<1e-7 and q>-1e-8 and T.min()>0 and w>0: best.append((m.x[6]/np.log(10),m.x))
best.sort(key=lambda b:b[0]);print(len(best),[round(b[0],4) for b in best[:15]])
for b,z in best[:2]: print(round(b,6),'r',np.round(np.exp(z[:3]),4),'ang',np.round(np.degrees(z[3:6]-z[3])%360,3),'T',np.round(C(z)[2],5),'first ang',np.round(np.degrees(z[3])%360,3))
