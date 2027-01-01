# Identity (7) on a curved field space: hyperbolic plane G = (dx^2+dy^2)/y^2. Variables phi, p_i (covector), u; time s, a=e^{-ks}.
# dU/dc dc = (1/k)(I dmu - mu dI) + e^{-4ks}(du - 2 p_i dphi^i) - 2 J dE.  Finite differences.
import numpy as np
from scipy.integrate import solve_ivp
K=.4; ar=np.array; S=1.
V=lambda q:-1-.3*np.cos(q[0])-.2*np.log(q[1])**2; gV=lambda q:ar([.3*np.sin(q[0]),-.4*np.log(q[1])/q[1]])
U=lambda q,c:.2*np.sin(q[0]*q[1])+c+.1*c*np.cos(q[0]); Uc=lambda q:1+.1*np.cos(q[0])
gU=lambda q,c:.2*np.cos(q[0]*q[1])*ar([q[1],q[0]])-ar([.1*c*np.sin(q[0]),0])
def run(w):
    q,c,m=w[:2],w[2],w[3]; u=U(q,c); p=gU(q,c)/2
    def F(t,z):
        n=z[1]**2*(z[2]**2+z[3]**2); v=z[4]; b=m*np.exp(2*K*t)/K
        dp=4*K*z[2:4]+(gV(z[:2])-ar([0,z[1]*(z[2]**2+z[3]**2)]))/v
        return [*(z[1]**2*z[2:4]/v),*dp,(2*n+b)/v,np.exp(-2*K*t)/v,np.exp(-4*K*t)/v]
    y=solve_ivp(F,(0,S),[*q,*p,u,0,0],method='DOP853',rtol=1e-12,atol=1e-13).y[:,-1]
    def E(z,t): return z[1]**2*(z[2]**2+z[3]**2)/2-V(z)-K*z[4]**2+m*np.exp(2*K*t)/K
    return np.append(y,E(y,S)), E([*q,*p,u],0)-E(y,S)
rng=np.random.default_rng(7); w=0; cons=0
for _ in range(20):
    a=ar([rng.uniform(-1,1),rng.uniform(.7,1.5),rng.uniform(1.2,2),rng.uniform(-.1,.2)]); e=rng.normal(size=4)*[1,1,1,.1]; h=1e-5
    (y,e0),(yp,_),(ym,_)=run(a),run(a+h*e),run(a-h*e); d=(yp-ym)/(2*h); cons=max(cons,abs(e0))
    r=(y[5]*e[3]-a[3]*d[5])/K+np.exp(-4*K*S)*(d[4]-2*(y[2]*d[0]+y[3]*d[1]))-2*y[6]*d[7]
    w=max(w,abs(Uc(a)*e[2]-r)/(1+abs(r)))
print('E constant up to %.1e, largest relative error in 20 tests: %.1e'%(cons,w))
