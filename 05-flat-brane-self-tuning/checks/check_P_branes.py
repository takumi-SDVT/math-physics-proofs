# Identity (5) of Theorem P, by finite differences. N = 2, one side with an intermediate brane at y1 and an end brane at y1+y2:
# d_cU dC + (grad U - 2p).dphi = -2 sum J_i dE_i + (1/k)(A dmu - mu dA),  a(0)=1, J_i = int a^4, A = int a^2. V grows like exp.
import numpy as np
from scipy.integrate import solve_ivp
k=.6
V=lambda f:-1+.3*np.exp(.7*f[0])*np.cos(f[1])+.1*f[0]**2*f[1]
dV=lambda f:np.array([.21*np.exp(.7*f[0])*np.cos(f[1])+.2*f[0]*f[1],-.3*np.exp(.7*f[0])*np.sin(f[1])+.1*f[0]**2])
t1=lambda f:.2*np.sin(f[0]+2*f[1]); dt1=lambda f:.2*np.cos(f[0]+2*f[1])*np.array([1,2.])
t2=lambda f:-1.1+.3*np.cos(f[0])-.1*f[1]; dt2=lambda f:np.array([-.3*np.sin(f[0]),-.1])
T=lambda f:.5+.1*f[0]*f[1]; dT=lambda f:np.array([.1*f[1],.1*f[0]]); F=lambda f:np.exp(.2*f[0]); dF=lambda f:np.array([.2*np.exp(.2*f[0]),0])
def side(s):   # s = (q1,q2,l1,l2,nu): nu = mu/a(end)^2. Integrate inwards, a(end)=1, then rescale to a(0)=1.
    q=s[:2]; l1,l2,nu=s[2:]
    def rhs(y,z):
        f,p,u,L=z[:2],z[2:4],z[4],z[5]; a=np.exp(L)
        return -np.concatenate([p,4*k*u*p+dV(f),[2*p@p+nu/(k*a*a),-k*u,-a**4,-a**2]])
    E=lambda z:.5*z[2:4]@z[2:4]-V(z[:2])-k*z[4]**2+nu/k*np.exp(-2*z[5])
    it=lambda z,l:solve_ivp(rhs,(0,l),z,rtol=1e-12,atol=1e-13,method='DOP853').y[:,-1]
    z=np.concatenate([q,-.5*dt2(q),[-t2(q),0,0,0]]); E2=E(z); z=it(z,l2); J2,A2=z[6],z[7]; f=z[:2].copy()
    z[2:4]-=dt1(f); z[4]-=2*t1(f); z[6]=z[7]=0; E1=E(z); z=it(z,l1); a0=np.exp(z[5])
    return dict(f=z[:2],p=z[2:4],u=z[4],C=(z[4]-T(z[:2]))/F(z[:2]),E=np.array([E1,E2]),J=np.array([z[6],J2])/a0**4,A=(z[7]+A2)/a0**2,mu=nu/a0**2)
rng=np.random.default_rng(1); worst=0
for _ in range(20):
    s=np.concatenate([rng.uniform(-.4,.4,2),rng.uniform(.2,.6,2),rng.uniform(-.1,.1,1)]); d=rng.normal(size=5); h=1e-5
    o=side(s); P,M=side(s+h*d),side(s-h*d); D=lambda n:(P[n]-M[n])/(2*h)
    # with a(0)=1: b = mu/(k a^2) is unchanged, so mu = nu*(1/a0^2)
    lhs=F(o['f'])*D('C')+(dT(o['f'])+o['C']*dF(o['f'])-2*o['p'])@D('f')
    rhs=-2*o['J']@D('E')+(o['A']*D('mu')-o['mu']*D('A'))/k
    worst=max(worst,abs(lhs-rhs)/max(abs(lhs),abs(rhs),1e-3))
print('largest relative error in 20 tests: %.1e'%worst)
