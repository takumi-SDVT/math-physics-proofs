# Theorem H'': two sides, own potentials, U(phi,c) not affine in c. 2 dU/dc dc = sum over the sides of
# (1/k)(I dmu - mu dI) + e^{-4ks} u (dl - 2 P.dphi) - 2 J dE.  Finite differences, N=2.
import numpy as np
from scipy.integrate import solve_ivp
K=.4; ar=np.array; S=1.2
Vs=[lambda q:-1-.3*np.cos(q[0])-.2*np.cos(q[1]+.4*q[0]), lambda q:-1.4+.2*np.sin(q[0]-.7*q[1])]
G=[lambda q:ar([.3*np.sin(q[0])+.08*np.sin(q[1]+.4*q[0]),.2*np.sin(q[1]+.4*q[0])]), lambda q:.2*np.cos(q[0]-.7*q[1])*ar([1,-.7])]
U=lambda q,c:.2*np.sin(q[0]*q[1])+c+.2*c**3+.1*c*np.cos(q[0]); Uc=lambda q,c:1+.6*c*c+.1*np.cos(q[0])
gU=lambda q,c:.2*np.cos(q[0]*q[1])*ar([q[1],q[0]])-ar([.1*c*np.sin(q[0]),0])
def side(i,q,p,u,m):
    def F(t,z):
        b=m*np.exp(2*K*t-2*z[4])/K; L=2*(z[2]**2+z[3]**2)+b
        return [z[2],z[3],*((4*K-L)*z[2:4]+np.exp(-2*z[4])*G[i](z[:2])),L,np.exp(-2*K*t-z[4]),np.exp(-4*K*t-z[4])]
    y=solve_ivp(F,(0,S),[*q,*(p/u),np.log(u),0,0],method='DOP853',rtol=1e-12,atol=1e-13).y[:,-1]
    return np.append(y,p@p/2-Vs[i](q)-K*u*u+m/K)
def run(w):  # w = phi0(2), p_plus(2), u_plus, c, mu
    q,p,u,c,m=w[:2],w[2:4],w[4],w[5],w[6]
    return side(0,q,p,u,m), side(1,q,gU(q,c)-p,2*U(q,c)-u,m)
rng=np.random.default_rng(5); w=0
for _ in range(20):
    a=ar([*rng.uniform(-1,1,2),*rng.uniform(-.3,.3,2),rng.uniform(1,1.6),rng.uniform(1.2,1.8),rng.uniform(-.1,.2)]); e=rng.normal(size=7)*[1,1,1,1,1,1,.1]; h=1e-5
    y0,yp,ym=run(a),run(a+h*e),run(a-h*e); r=0
    for i in (0,1):
        y=y0[i]; d=(yp[i]-ym[i])/(2*h)
        r+=(y[5]*e[6]-a[6]*d[5])/K+np.exp(-4*K*S+y[4])*(d[4]-2*(y[2]*d[0]+y[3]*d[1]))-2*y[6]*d[7]
    w=max(w,abs(2*Uc(a[:2],a[5])*e[5]-r)/(1+abs(r)))
print('largest relative error in 20 tests: %.1e'%w)
