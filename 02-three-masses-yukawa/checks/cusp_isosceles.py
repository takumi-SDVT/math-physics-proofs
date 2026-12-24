"""Symmetric case: mass 1 at (0,r1), masses 2=3 at (+-r2 sin t,-r2 cos t), 0<t<90deg, splitting direction x.
U_x=U_xy=U_xxx=0 by symmetry, U_y=0 fixes the mass ratio; need U_xx=0 and Q>=0.  For each alpha maximise Q on a grid."""
import numpy as np
from cusp_min_alpha import psi
def QU(r1,r2,t,al):
    out=[0]*4
    T1=2*np.cos(t)
    for (x,y,r,T) in ((0*r1,r1,r1,T1),(r2*np.sin(t),-r2*np.cos(t),r2,2.)):
        p1,p2,p3,p4=psi(r,al); m=T/(-2*r*p1)
        out[0]=out[0]+m*(2*p1+4*x*x*p2); out[1]=out[1]+m*(2*p1+4*y*y*p2)
        out[2]=out[2]+m*(4*y*p2+8*x*x*y*p3); out[3]=out[3]+m*(12*p2+48*x*x*p3+16*x**4*p4)
    return out
def best(al,n=400,lo=-2,hi=5):
    R=np.exp(np.linspace(lo,hi,n)); r1,r2=np.meshgrid(R,R,indexing='ij'); a=np.full(r1.shape,1e-9);b=np.full(r1.shape,np.pi/2-1e-9)
    fa=QU(r1,r2,a,al)[0]; fb=QU(r1,r2,b,al)[0]; ok=fa*fb<0
    for _ in range(50):
        c=(a+b)/2;fc=QU(r1,r2,c,al)[0]; s=fa*fc>0; a=np.where(s,c,a);fa=np.where(s,fc,fa);b=np.where(s,b,c)
    u=QU(r1,r2,a,al); L=r2; q=np.where(ok&(u[1]>0),(u[3]-3*u[2]**2/u[1])*L**3,-np.inf); i=np.unravel_index(np.argmax(q),q.shape)
    return q[i],r1[i],r2[i],np.degrees(a[i])
if __name__=="__main__":
    with np.errstate(all='ignore'):
        for la in (-3,0,1,2,3,3.3,3.4,3.5,4,5,6,8,10.4771,15): print(la,*("%.5g"%v for v in best(10**la)))
