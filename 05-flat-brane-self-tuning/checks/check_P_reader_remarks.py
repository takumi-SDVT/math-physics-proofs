import numpy as np
from scipy.optimize import fsolve
from scipy.integrate import solve_ivp
# Remark 2: one scalar, V=-1+.5*p2*phi^2, U=T+c f, one end brane; family of curved solutions near mu=0
k=1.; V=lambda f:-1+.6*f*f; dV=lambda f:1.2*f
t=lambda f:-1.05-.3*f-.4*f*f; dt=lambda f:-.3-.8*f
g=lambda f:1+.3*f; U=lambda f,c:.9+.5*(f-.2)**2+c*g(f); dU=lambda f,c:(f-.2)+c*.3
def shoot(q,l,nu):
    r=lambda y,z:[z[1],4*k*z[2]*z[1]+dV(z[0]),2*z[1]**2+nu/k*np.exp(-2*z[3]),-k*z[2],np.exp(2*z[3])]
    z=solve_ivp(r,(0,-l),[q,-.5*dt(q),-t(q),0,0],method='DOP853',rtol=1e-12,atol=1e-13).y[:,-1]
    a=np.exp(z[3]); E=.5*z[1]**2-V(z[0])-k*z[2]**2+nu/k/a**2
    return z[0],z[1],z[2],nu/a**2,E,-z[4]/a**2
def eq(x,nu):
    q,l,c=x; f,p,u,mu,E,A=shoot(q,l,nu); return [E,p-.5*dU(f,c),u-U(f,c)]
# exact flat solution by construction: pick q,l, shift V so that E=0, choose U with value u(0), slope 2p(0)
q0,l0,c0=.4,.5,.1
f0,p0,u0,mu,E,A=shoot(q0,l0,0.); V0=V; V=lambda f,E=E:V0(f)+E
f0,p0,u0,mu,E,A=shoot(q0,l0,0.)
g=lambda f:1+.3*f; U=lambda f,c:u0+2*p0*(f-f0)+.7*(f-f0)**2+(c-c0)*g(f); dU=lambda f,c:2*p0+1.4*(f-f0)+.3*(c-c0)
x0=[q0,l0,c0]; print("Remark 2: E,res =",E,np.abs(eq(x0,0.)).max(),"phi'(0)=",p0); pts=[]
for nu in (-1e-4,1e-4):
    x=fsolve(eq,x0,args=(nu,),xtol=1e-14); pts.append((x[2],shoot(x[0],x[1],nu)[3])); print("  nu",nu,"residual",np.abs(eq(x,nu)).max(),"q,l",x[:2])
print("  dmu/dc numeric",(pts[1][1]-pts[0][1])/(pts[1][0]-pts[0][0])," formula k dcU/A =",k*g(f0)/A)
# constant scalar: u'=k(u^2-1) v=1 -> distance from u0 to u1
dist=lambda u0,u1,v,k=1.:(1/(2*k*v))*np.log((u1-v)*(u0+v)/((u1+v)*(u0-v)))
print("Remark 5: y1*2k/log2 (must be <=1):",[round(dist(1+c*e,1+2*e,1)*2/np.log(2),6) for c in (1,1.25,1.5) for e in (.1,1e-3,1e-6)])
print("Remark 3, single constant-scalar model (u1 fixed=1.1): distance as c->0:",[round(dist(1+c,1.1,1),2) for c in (1e-2,1e-4,1e-8)])
# example A: u1=1+2^-n ; every c in (0,1/2): choose 2^-n>c>=2^-(n+1).  y1=(1/2)log[2^-n(2+c)/(c(2+2^-n))], k=1
cs=10**np.random.default_rng(1).uniform(-200,np.log10(.5),200000); n=np.ceil(-np.log2(cs))-1; e=2.**-n
d=.5*np.log(e/cs*(2+cs)/(2+e)); print("example A: n>=1",n.min()>=1,"y1 min,max",d.min(),d.max(),"(bound log2/2 =",np.log(2)/2,") max mu/c",(2+cs).max())
# example B: S contains for each j the c with v_j=1+2^-j, 0<mu=(1+c)^2-v_j^2<=lam -> measure of the union
for lam in (1e-2,1e-4,1e-6,1e-8):
    iv=sorted([(v-1,np.sqrt(v*v+lam)-1) for v in (1+2.**-np.arange(1,80))]); tot=0;end=-1
    for a,b in iv:
        if b>end: tot+=b-max(a,end); end=b
    print(f"example B: lam=h0^2={lam:.0e} |union|/lam={tot/lam:.3f}  /(lam*log(1/lam))={tot/lam/np.log(1/lam):.3f}")
