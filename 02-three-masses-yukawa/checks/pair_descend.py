"""From examples with two minima, lower alpha as far as possible keeping two distinct minima (eigenvalues >=0, separation >= d)."""
import sys,re,numpy as np
from scipy.optimize import minimize
import importlib.util
src=open('threshold_pair.py').read().split('dm=float')[0];exec(src)
def descend(z,d,tmax=12):
    import time;t0=time.time();rm=lambda z:np.exp(min(z[:3]))
    eq=lambda z:C(z)[0]*rm(z)/C(z)[6]
    iq=lambda z:np.r_[C(z)[1]*30,C(z)[2]*30,C(z)[3]-1e-5,C(z)[4],C(z)[5],C(z)[6]/rm(z)-d]
    b=1.;L=np.r_[[.15]*3,[.1]*3,0,0,1.];
    while time.time()-t0<tmax and b>1e-4:
        w=b*L;w[6:8]=b*.3*C(z)[6]
        bd=[(max(l,a-q),min(h,a+q)) for a,q,(l,h) in zip(z,w,[(-3,14)]*3+[(-1e9,1e9)]*5+[(-5,90)])]
        m=minimize(lambda y:y[8],z,constraints=[dict(type='eq',fun=eq),dict(type='ineq',fun=iq)],bounds=bd,method='SLSQP',options=dict(maxiter=25,ftol=1e-10))
        y=m.x
        if np.abs(eq(y)).max()<1e-7 and iq(y).min()>-1e-6 and y[8]<z[8]+1e-9:
            g=z[8]-y[8];z=y
            if g<1e-6:b/=4
            else:b=min(1.,b*1.5)
        else:b/=2
    return z,np.abs(eq(z)).max(),iq(z).min()
def start(P,al,x1,x2):
    Q=P-np.asarray(x1);r=np.hypot(*Q.T);t=np.arctan2(Q[:,1],Q[:,0]);o=np.argsort(t)
    return np.r_[np.log(r[o]),t[o],np.asarray(x2)-np.asarray(x1),np.log(al)]
if __name__=="__main__":
    P=np.array([[-1.5818,15.91378],[-16.55386,-11.63484],[8560.3468,-5169.1839]])
    z=start(P,630957.,[.37839,.00608],[-.38643,.00639])
    for d in (.05,.02,.01):
        y,e,i=descend(z,d);print('sep/rmin>=%.2f alpha=%.6g log10=%.5f eq %.0e ineq %.0e sep %.3f ev %.1e %.1e r'%(d,np.exp(y[8]),y[8]/np.log(10),e,i,C(y)[6],C(y)[1]/10,C(y)[2]/10),np.round(np.exp(y[:3]),3),flush=True)
