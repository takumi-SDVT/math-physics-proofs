"""Static linear response at the equator v=u+pi to centre data F=e^{i mu s}, mu=2k: phi_hat (time of the equator point), its product with mu^2 stays
bounded, i.e. phi is an integral of the primitive of F with a bounded kernel;  psi_hat=phi_hat/m_o ~ c/mu (kernel of bounded variation);
rho_hat(0)=sin(sqrt5 pi/2)/sqrt5 (radius)."""
import numpy as np
from numpy.polynomial.legendre import leggauss
xg,wg=leggauss(4000);x=(xg+1)*np.pi/4;w=wg*np.pi/4
def mo(mu):
    nu=np.sqrt(mu*mu+5);return -2j*mu*np.exp(.5j*mu*np.pi)*np.sin(nu*np.pi/2)*(mu**2+2)/(nu*(mu**2+1))
def ph(mu):
    nu=np.sqrt(mu*mu+5);s,c=np.sin(x),np.cos(x);psi=np.sin(nu*x)/s;dpsi=nu*np.cos(nu*x)/s-np.sin(nu*x)*c/s**2
    b=(psi+c/s*dpsi)/(nu*(nu**2-4));P=lambda t:np.exp(1j*mu*t)/(1j*mu)
    return .5*(P(0)+P(np.pi))-np.sum(w*b*np.exp(1j*mu*x))+np.sum(w*b*np.exp(1j*mu*(np.pi-x)))
for k in(1,2,3,5,10,20,40,80,160,320):
    mu=2.*k;p=ph(mu);print(k,'phi',np.round(p,8),'mu^2 phi',np.round(mu*mu*p,4),' i mu m_o',np.round(1j*mu*mo(mu),4),' mu phi/m_o',np.round(mu*p/mo(mu),4))
print('rho(0)',np.sin(5**.5*np.pi/2)/5**.5)
