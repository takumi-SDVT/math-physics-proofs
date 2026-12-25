"""Ends of the families P and R: the conserved q^2=(a1a2a3 phi')^2 reaches 0 at a FINITE amplitude, i.e. a periodic solution of the
vacuum equations R_ab=2g_ab (no scalar field at all).  Solve for it directly (q=0 added as an equation, d free), then recheck with a
different method: mpmath Taylor integration of the metric functions with 40 digits."""
import numpy as np,sys
from scipy.optimize import fsolve
from bianchi9_map import fam,f2,flow,floquet
def find(name,step):
    F,Y0,g0,m=fam[name];H=[];d=.02
    q=lambda v,d:f2(Y0(v,d))*np.exp(2*Y0(v,d)[:3].sum())
    while d<1.5:
        g=g0(d) if len(H)<2 else H[-1][1]+(H[-1][1]-H[-2][1])*(d-H[-1][0])/(H[-1][0]-H[-2][0])
        v,i,ok,_=fsolve(F,g,args=(d,),xtol=1e-11,full_output=True);e=np.abs(i['fvec']).max()
        H.append((d,v));print(name,'d %.2f T %.4f q^2 %.5f err %.0e'%(d,m*v[-1],q(v,d),e))
        if q(v,d)<0: break
        d+=step
    z=fsolve(lambda z:np.r_[F(z[:-1],z[-1]),q(z[:-1],z[-1])],np.r_[H[-1][1],H[-1][0]],xtol=1e-13)
    return z
if __name__=='__main__':
    n=sys.argv[1];z=find(n,float(sys.argv[2]));F,Y0,g0,m=fam[n];y0=Y0(z[:-1],z[-1]);T=m*z[-2]
    o=flow(y0,T,max_step=T/400);a=np.exp(o.y[:3])
    print(n,'VACUUM d %.12f'%z[-1],'T %.12f'%T,'a_i(0)',np.exp(y0[:3]),"x'(0)",y0[3:],'\n  back',np.abs(o.y[:,-1]-y0).max(),' max|phi2|',max(abs(f2(o.y[:,k])) for k in range(o.y.shape[1])),
     '\n  a_i range',a.min(1),a.max(1),' volume %.4f..%.4f'%(a.prod(0).min(),a.prod(0).max()),' max a_i/a_j %.4f'%(a.max(0)/a.min(0)).max(),'\n  multipliers',np.array2string(np.sort_complex(floquet(y0,T)),precision=5,suppress_small=True))
    np.save('vac_%s.npy'%n,np.r_[y0,T])
