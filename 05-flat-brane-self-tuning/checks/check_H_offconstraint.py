# Theorem H': off the constraint, general T and f. f dc = (1/k) int e^{-2ks-l}(mu dl + dmu) + e^{-4ks} u theta - 2 J dE,  J = int e^{-4ks-l} ds.
# Finite differences, N=2, along random directions in (phi0, c, mu).
import numpy as np
from scipy.integrate import solve_ivp
K=.4; ar=np.array
V=lambda q:-1-.3*np.cos(q[0])-.2*np.cos(q[1]+.4*q[0])
gV=lambda q:ar([.3*np.sin(q[0])+.08*np.sin(q[1]+.4*q[0]),.2*np.sin(q[1]+.4*q[0])])
T=lambda q:.3*np.sin(q[0]*q[1]); gT=lambda q:.3*np.cos(q[0]*q[1])*ar([q[1],q[0]])
f=lambda q:1.5+.5*np.sin(q[0]+2*q[1]); gf=lambda q:.5*np.cos(q[0]+2*q[1])*ar([1,2])
s=np.linspace(0,1.2,2001)
def run(w):
    q,c,m=w[:2],w[2],w[3]; u=T(q)+c*f(q); p=(gT(q)+c*gf(q))/2
    def F(t,z):
        b=m*np.exp(2*K*t-2*z[4])/K; L=2*(z[2]**2+z[3]**2)+b
        return [z[2],z[3],*((4*K-L)*z[2:4]+np.exp(-2*z[4])*gV(z[:2])),L]
    y=solve_ivp(F,(0,s[-1]),[*q,*(p/u),np.log(u)],t_eval=s,method='DOP853',rtol=1e-12,atol=1e-13).y
    return y,p@p/2-V(q)-K*u*u+m/K
simp=lambda v:(v[0]+v[-1]+4*v[1:-1:2].sum()+2*v[2:-1:2].sum())*(s[1]-s[0])/3
rng=np.random.default_rng(3); w=0
for _ in range(20):
    a=ar([*rng.uniform(-1,1,2),rng.uniform(1.2,2.5),rng.uniform(-.1,.2)]); e=rng.normal(size=4)*[1,1,1,.1]; h=1e-5
    y,_E=run(a); yp,Ep=run(a+h*e); ym,Em=run(a-h*e); d=(yp-ym)/(2*h); dE=(Ep-Em)/(2*h)
    th=d[4,-1]-2*(y[2,-1]*d[0,-1]+y[3,-1]*d[1,-1])
    r=simp(np.exp(-2*K*s-y[4])*(a[3]*d[4]+e[3]))/K+np.exp(-4*K*s[-1]+y[4,-1])*th-2*dE*simp(np.exp(-4*K*s-y[4]))
    w=max(w,abs(f(a[:2])*e[2]-r)/(1+abs(r)))
print('largest relative error in 20 tests: %.1e'%w)
