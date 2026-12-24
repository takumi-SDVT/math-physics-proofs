import numpy as np
from cusp_isosceles import QU
from scipy.optimize import minimize
np.seterr(all='ignore')
def Q(p,al):
    r1,r2=np.exp(p); a,b=1e-9,np.pi/2-1e-9
    for _ in range(60):
        c=(a+b)/2
        if QU(r1,r2,c,al)[0]<0:a=c
        else:b=c
    u=QU(r1,r2,a,al); return (u[3]-3*u[2]**2/u[1])*r2**3,a
def mx(la,p0): 
    o=minimize(lambda p:-Q(p,10**la)[0],p0,method='Nelder-Mead',options=dict(xatol=1e-9,fatol=1e-10)); return -o.fun,o.x
if __name__=="__main__":
    p=np.log([20,27.]); lo,hi=8.,9.
    for _ in range(36):
        m=(lo+hi)/2; q,x=mx(m,p)
        if q>0:hi=m;p=x
        else:lo=m
    q,x=mx(hi,p); r1,r2=np.exp(x);t=Q(x,10**hi)[1]
    L=2*r2*np.sin(t);H=r1+r2*np.cos(t)
    from cusp_min_alpha import psi
    # mass ratio m1/m2: forces 2cos t : 1
    d1=-2*r1*psi(r1,10**hi)[0];d2=-2*r2*psi(r2,10**hi)[0]
    print("log10 alpha*=%.8f alpha*=%.6g  r1=%.6f r2=%.6f t=%.5f deg  base mu=%.5f height/base=%.6f  m1/m2=%.6g"%(hi,10**hi,r1,r2,np.degrees(t),L,H/L,2*np.cos(t)*d2/d1))
