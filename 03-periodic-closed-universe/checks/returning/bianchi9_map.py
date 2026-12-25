"""Map of time periodic homogeneous universes: ds2=-dtau^2+(1/4)sum a_i^2 s_i^2 (Bianchi IX), phi(tau), R_ab=2g_ab+2phi_a phi_b.
x_i=ln a_i. x_i''=2-x_i'*S-Ric_i, S=sum x', Ric_1=2(a1^4-(a2^2-a3^2)^2)/(a1a2a3)^2.  2phi'^2=Rsc+S^2-sum x'^2-4 (conserved: a1a2a3 phi').
Families from the static universe (frequency sqrt8): L = two axes equal; P = rest point to mirror image (axes 1,2 exchanged); R = 'rotating' (axes permuted cyclically after T/3)."""
import numpy as np,sys
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve
def ric(x):
    e=np.exp(2*np.asarray(x));a,b,c=e;p=2/(a*b*c);return np.array([p*(a*a-(b-c)**2),p*(b*b-(a-c)**2),p*(c*c-(a-b)**2)])
def rhs(t,y): x,v=y[:3],y[3:6];return np.r_[v,2-v*v.sum()-ric(x)]
def jac(y):
    J=np.zeros((6,6));J[:3,3:]=np.eye(3);h=1e-5
    for i in range(3):
        d=np.zeros(3);d[i]=h;J[3:,i]=-(ric(y[:3]+d)-ric(y[:3]-d))/2/h
    v=y[3:6];J[3:,3:]=-np.eye(3)*v.sum()-np.outer(v,np.ones(3));return J
def flow(y0,T,**k): return solve_ivp(rhs,[0,T],y0,rtol=1e-11,atol=1e-12,method='DOP853',**k)
def f2(y): r=ric(y[:3]);v=y[3:6];return .5*(r.sum()+v.sum()**2-(v*v).sum())-2
def floquet(y0,T):
    o=solve_ivp(lambda t,z:np.r_[rhs(t,z[:6]),(jac(z[:6])@z[6:].reshape(6,6)).ravel()],[0,T],np.r_[y0,np.eye(6).ravel()],rtol=1e-9,atol=1e-11,method='DOP853');return np.linalg.eigvals(o.y[6:,-1].reshape(6,6))
def L0(v,d): return np.r_[[(v[0]+d)/3]*2,(v[0]-2*d)/3,0,0,0]
def L(v,d): y=flow(L0(v,d),v[1]).y[:,-1];return [y[3],y[5]]
def P0(v,d): return np.r_[v[0]+d/2,v[0]-d/2,v[1],0,0,0]
def P(v,d): y=flow(P0(v,d),v[2]).y[:,-1];return [y[0]-y[1],y[3]+y[4],y[5]]
def R0(v,d): return np.r_[v[0]+d,v[0]-d/2,v[0]-d/2,0,v[1],-v[1]]
def R(v,d): y=flow(R0(v,d),v[2]).y[:,-1];return [y[0]-y[1],y[5],y[3]+y[4]]
w=np.sqrt(8)
fam=dict(L=(L,L0,lambda d:np.array([0,np.pi/w]),2),P=(P,P0,lambda d:np.array([0,0,np.pi/2/w]),4),R=(R,R0,lambda d:np.array([0,np.sqrt(3)/2*w*d,np.pi/3/w]),6))
def run(name,ds,every):
    F,Y0,g0,m=fam[name];hist=[]
    for n,d in enumerate(ds):
        g=g0(d) if len(hist)<2 else hist[-1][1]+(hist[-1][1]-hist[-2][1])*(d-hist[-1][0])/(hist[-1][0]-hist[-2][0])
        v,i,ok,_=fsolve(F,g,args=(d,),xtol=1e-11,full_output=True)
        if np.abs(i['fvec']).max()>1e-8:print(name,'lost at d=%.3f'%d,i['fvec']);break
        hist.append((d,v))
        if n%every==0 or n==len(ds)-1:
            y0=Y0(v,d);T=m*v[-1];o=flow(y0,T,max_step=T/300);q2=np.array([f2(o.y[:,k]) for k in range(o.y.shape[1])]);an=np.ptp(o.y[:3],axis=0);mu=floquet(y0,T)
            print('%s d %.2f T %.4f  max axis ratio %.3f  vol %.3f..%.3f  phi2 min %.4f q %.4f  back %.0e  multipliers'%(name,d,T,np.exp(an.max()),np.exp(o.y[:3].sum(0)).min(),np.exp(o.y[:3].sum(0)).max(),q2.min(),np.sqrt(abs(q2[0]))*np.exp(y0[:3].sum()),np.abs(o.y[:,-1]-y0).max()),np.array2string(mu[np.argsort(-abs(mu))],precision=3,suppress_small=True),flush=True)
if __name__=='__main__':
    n=sys.argv[1];run(n,np.r_[np.arange(.02,.2,.03),np.arange(.25,float(sys.argv[2]),.1)],int(sys.argv[3]))
