"""Limit problem: two masses in a uniform field (third mass at infinity).  Smallest alpha with a degenerate cusp (Q=0), high precision.
Unknowns r1,r2,t1,t2 (mu=1, splitting direction = x axis).  U=m1 phi(r1)+m2 phi(r2)-g.x; g fixed by grad U=0.
Conditions: U_xx=U_xy=U_xxx=0, Q=U_xxxx U_yy-3U_xxy^2=0 in unknowns (m2/m1,r1,r2,t1,t2,alpha): 2-dim family; minimise alpha."""
import mpmath as mp, numpy as np
from scipy.optimize import minimize
from cusp_min_alpha import psi
def S(r1,r2,t1,t2,al,k):
    o=np.zeros(6)
    for r,t,m in ((r1,t1,1.),(r2,t2,k)):
        p1,p2,p3,p4=psi(r,al);n=1/(r*abs(psi(r1,al)[0]));x,y=r*np.cos(t),r*np.sin(t)
        o+=m*np.array([2*p1+4*x*x*p2,4*x*y*p2,12*x*p2+8*x**3*p3,2*p1+4*y*y*p2,4*y*p2+8*x*x*y*p3,12*p2+48*x*x*p3+16*x**4*p4])
    return o
def con(z):
    r1,r2,t1,t2,la,lk=z;s=S(r1,r2,t1,t2,np.exp(la),np.exp(lk));w=s[3];return np.array([s[0]/w,s[1]/w,s[2]/w*10,(s[5]*w-3*s[4]**2)/w**2*100])
from cusp_min_alpha import psi
r=[15.576,20.0198];t=np.radians([95.385,95.385+119.292]);la=5.714013*np.log(10)
T=[.35224,.31079];m=[T[i]/(-2*r[i]*psi(r[i],np.exp(la))[0]) for i in (0,1)]
z=np.r_[r,t,la,np.log(m[1]/m[0])]
for _ in range(3):
    o=minimize(lambda z:z[4],z,constraints=[dict(type='eq',fun=con)],method='SLSQP',options=dict(maxiter=500,ftol=1e-15));z=o.x
print('alpha_c=%.8g log10=%.8f'%(np.exp(z[4]),z[4]/np.log(10)),'r1,r2',z[:2],'angle between',np.degrees(z[3]-z[2]),'distance*mu',np.sqrt(z[0]**2+z[1]**2-2*z[0]*z[1]*np.cos(z[3]-z[2])),'mass ratio',np.exp(z[5]),'constraints',np.abs(con(z)).max())
