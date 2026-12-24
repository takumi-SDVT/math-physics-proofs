"""Smallest alpha for which three masses with phi(r)=(1+alpha e^{-mu r})/r (U=sum m_i phi(r_i)) can have six zeros, via
the local mechanism: a cusp point of the mass map where a minimum of U splits into two minima and a saddle.
At x=0: grad U=0, U_vv=0, U_vw=0, U_vvv=0, U_ww>0 and Q=U_vvvv-3U_vvw^2/U_ww>0  =>  nearby masses give 2 minima, 6 zeros.
Unknowns: distances r_i (mu=1), directions t_i, log alpha.  m_i>0 fixed by grad U=0 (three directions positively spanning)."""
import sys, numpy as np
from scipy.optimize import minimize
def psi(r,al):
    # derivatives of phi w.r.t. s=r^2, up to order 4: D=(1/2r)d/dr.  D(e^{-r}/r) family by recursion on sum c_k r^-k
    out=[]; 
    def step(c,mu): # c: dict power->coef for e^{-mu r} r^{p}
        d={}
        for p,a in c.items():
            d[p-2]=d.get(p-2,0)+a*p/2; d[p-1]=d.get(p-1,0)-a*mu/2
        return d
    A={-1:1.0};B={-1:1.0};E=al*np.exp(-r)
    for k in range(4):
        A=step(A,0.);B=step(B,1.); out.append(sum(a*r**p for p,a in A.items())+E*sum(a*r**p for p,a in B.items()))
    return out
def data(z):
    r=np.exp(z[:3]);t=z[3:6];al=np.exp(z[6]);n=np.array([np.cos(t),np.sin(t)])
    T=np.array([np.sin(t[2]-t[1]),np.sin(t[0]-t[2]),np.sin(t[1]-t[0])])
    S=np.zeros(7)
    for i in range(3):
        p1,p2,p3,p4=psi(r[i],al);x,y=r[i]*n[0,i],r[i]*n[1,i];m=T[i]/(-2*r[i]*p1) # force magnitude T_i
        S+=m*np.array([2*p1+4*x*x*p2,4*x*y*p2,12*x*p2+8*x**3*p3,2*p1+4*y*y*p2,4*y*p2+8*x*x*y*p3,12*p2+48*x*x*p3+16*x**4*p4,0])
    return S,T
def geo(z):
    s=np.exp(np.mean(z[:3])); return s
def eq(z): S,T=data(z);L=geo(z); return [S[0]*L,S[1]*L,S[2]*L*L]
def ineq(z):
    S,T=data(z);L=geo(z);T=T/ (abs(T).sum()+1e-12); return np.r_[(S[5]*S[3]-3*S[4]**2)*L**4,T-1e-4,S[3]*L-1e-6]
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]));best=[]
    import time;t0=time.time()
    while time.time()-t0<float(sys.argv[2]):
        z=np.r_[rng.uniform(0,3,3),np.sort(rng.uniform(0,2*np.pi,3)),rng.uniform(3,30)]
        try:
            with np.errstate(all='ignore'):
                o=minimize(lambda z:z[6],z,constraints=[dict(type='eq',fun=eq),dict(type='ineq',fun=ineq)],bounds=[(-4,6)]*3+[(None,None)]*3+[(-10,60)],method='SLSQP',options=dict(maxiter=400))
                ok=np.max(np.abs(eq(o.x)))<1e-7 and np.min(ineq(o.x))>-1e-7
        except Exception: continue
        if ok: best.append((o.x[6]/np.log(10),o.x))
    best.sort(key=lambda b:b[0]); print(len(best))
    for b,z in best[:6]:
        S,T=data(z); print("log10 alpha=%.5f alpha=%.5g r=%s angles=%s T=%s Q=%.2g"%(b,10**b,np.round(np.exp(z[:3]),4),np.round(np.degrees(z[3:6]-z[3])%360,2),np.round(T/T.sum(),4),ineq(z)[0]),np.round(np.degrees(z[3])%360,2))
