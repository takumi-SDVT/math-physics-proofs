"""Lowest alpha for which the same three masses have two local minima of U (x1=0 and x2), not assuming they are close.
Variables: log r_i, angles (seen from x1), x2, log alpha; mu=1.  Separation is kept >= dmin."""
import sys,time,numpy as np
from scipy.optimize import least_squares,minimize
np.seterr(all='ignore')
def gk(r,al): e=al*np.exp(-r); return (1+e*(1+r))/r**3, 3*(1+e*(1+r))/r**5+e/r**3
def C(z):
    r=np.exp(z[:3]);t=z[3:6];al=np.exp(z[8]);P=r*np.array([np.cos(t),np.sin(t)]);T=np.array([np.sin(t[2]-t[1]),np.sin(t[0]-t[2]),np.sin(t[1]-t[0])]);T=T/np.abs(T).sum()
    g,k=gk(r,al); m=T/(g*r)
    def H(x):
        d=P-x[:,None];R=np.hypot(*d);g,k=gk(R,al);F=(m*g*d).sum(1)
        return F,(m*(k*d[0]**2-g)).sum(),(m*k*d[0]*d[1]).sum(),(m*(k*d[1]**2-g)).sum()
    _,a,b,c=H(np.zeros(2));F,A,B,D=H(z[6:8]);s=a+c;S=A+D
    # smaller eigenvalue / trace, scaled
    ev=lambda a,b,c:((a+c)/2-np.sqrt(((a-c)/2)**2+b*b))/(a+c)
    return F,ev(a,b,c)*10,ev(A,B,D)*10,T,s,S,np.hypot(z[6],z[7])
dm=float(sys.argv[4])
eq=lambda z:C(z)[0]*3
def iq(z): F,e,E,T,s,S,d=C(z); return np.r_[e,E,T-1e-4,s,S,d-dm]
rng=np.random.default_rng(int(sys.argv[1]));t0=time.time();best=[];nf=0
while time.time()-t0<float(sys.argv[2]):
    la=rng.uniform(5,30);z=np.r_[np.log(rng.uniform(.3,1.6*max(la,4),3)),np.sort(rng.uniform(0,2*np.pi,3)),rng.normal(size=2)*float(sys.argv[3]),la]
    if C(z)[3].min()<.02: continue
    o=least_squares(lambda z:np.r_[eq(z),np.minimum(0,iq(z)-np.r_[.05,.05,0,0,0,0,0,0])],z,max_nfev=80)
    if np.abs(eq(o.x)).max()>1e-6 or iq(o.x).min()<-1e-6: continue
    nf+=1
    m=minimize(lambda z:z[8],o.x,constraints=[dict(type='eq',fun=eq),dict(type='ineq',fun=iq)],bounds=[(-5,14)]*3+[(None,None)]*5+[(-5,60)],method='SLSQP',options=dict(maxiter=250,ftol=1e-9))
    if np.abs(eq(m.x)).max()<1e-7 and iq(m.x).min()>-1e-7: best.append((m.x[8]/np.log(10),m.x))
best.sort(key=lambda b:b[0]);print('dmin',dm,'feasible',nf,'done',len(best),[float(round(b[0],4)) for b in best[:10]])
for b,z in best[:2]: F,e,E,T,s,S,d=C(z); print('  %.5f'%b,'r',np.round(np.exp(z[:3]),3),'ang',np.round(np.degrees(z[3:6]-z[3]),2),'sep %.3f'%d,'ev',round(e/10,4),round(E/10,4),'T',np.round(T,4),flush=True)
