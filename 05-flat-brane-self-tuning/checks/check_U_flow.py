# flow of slices in an exact spacetime: a=e^{ht}w(y), n0=w, b0=1 (two branes, constant scalars)
import numpy as np
from scipy.sparse import lil_matrix, csc_matrix
from scipy.sparse.linalg import spsolve
k=1.;yh=2.;L=1.2;h=k/np.sinh(k*yh)
w=lambda y:np.sinh(k*(yh-y))/np.sinh(k*yh); wp=lambda y:-k*np.cosh(k*(yh-y))/np.sinh(k*yh)
M=401; z=np.linspace(0,L,M); dz=z[1]-z[0]; Lam=40.
d=lambda f:np.gradient(f,dz,edge_order=2)
def geo(T,Y,ch):
    sh,c=np.sinh(ch),np.cosh(ch); a=np.exp(h*T)*w(Y); H=c*h/w(Y)+sh*wp(Y)/w(Y); om_N=c*wp(Y)/w(Y); om_e=sh*wp(Y)/w(Y); return a,H,om_N,om_e,sh,c
def start(kind):
    Y=z.copy(); T=kind(z); Tz=d(T); Tz[0]=Tz[-1]=0; ch=np.arctanh(w(Y)*Tz); bt=1/np.cosh(ch); a,H,oN,oe,sh,c=geo(T,Y,ch); be=d(ch)/bt+oe; return T,Y,ch,bt,2*H+be
def zeta(X): s=np.clip((X-Lam/2)/(Lam/2),0,1); return s*s*(3-2*s)
def speed(T,Y,ch,bt,X):
    a,H,oN,oe,sh,c=geo(T,Y,ch); be=X-2*H; q=1.5*be**2; rho=q-.5*zeta(X)*X*be; a=a/a.max()
    # (a^4 g')'=a^4 rho g - sigma a^3 X ; ' = d/(bt dz); finite volumes, Neumann
    F=a**4/bt; Fh=(F[1:]+F[:-1])/2/dz; vol=bt*dz; vol=vol.copy(); vol[0]/=2; vol[-1]/=2
    A=lil_matrix((M,M)); main=-(a**4*rho*vol); main[:-1]-=Fh; main[1:]-=Fh; A.setdiag(main); A.setdiag(Fh,1); A.setdiag(Fh,-1)
    g=spsolve(csc_matrix(A),-a**3*X*vol); n=a*g; m=(n*vol).sum()/vol.sum(); src=(a**4*rho*g-a**3*X)*bt*dz; fl=np.r_[0,np.cumsum((src[1:]+src[:-1])/2)]; fl-=fl[-1]*np.linspace(0,1,M); ea=sh*h/w(Y)+c*wp(Y)/w(Y); nl=(a*fl/a**4+n*ea)/m; return n/m,1/m,be,H,oN,sh,c,nl
def rhs(S):
    T,Y,ch,bt,X=S; n,sg,be,H,oN,sh,c,nl=speed(*S)
    return np.array([n*c/w(Y),n*sh,nl-n*oN,bt*n*be,.5*(1-zeta(X))*n*X*be-sg*X])
def Xgeo(S): T,Y,ch,bt,X=S; a,H,oN,oe,sh,c=geo(T,Y,ch); return 2*H+d(ch)/bt+oe
starts=[("cos 0.05",lambda z:.05*np.cos(np.pi*z/L)),("cos 2, -0.02",lambda z:-.02*np.cos(2*np.pi*z/L))]
for name,f in starts:
    S=np.array(start(f)); print(name,'X0 in',S[4].min().round(3),S[4].max().round(3),' 2h/w in',(2*h/w(z)).min().round(3),(2*h/w(z)).max().round(3))
    ds=2e-3; s=0
    for st in range(4001):
        if st%400==0:
            bd=S[3]*dz; Z=(bd/S[4]**2).sum(); print(f"s={s:4.1f} T {S[0].min():7.3f} {S[0].max():7.3f} X {S[4].min():6.3f} {S[4].max():6.3f} |X-Xgeo| {abs(S[4]-Xgeo(S))[2:-2].max():.1e} tilt {abs(S[2]).max():.3f} Z {Z:.5f} max|beta| {abs(S[4]-2*geo(*S[:3])[1]).max():.1e}")
        k1=rhs(S);k2=rhs(S+ds/2*k1); S=S+ds*k2; s+=ds
print("grid refinement: max |X-Xgeo| at s = 2, 4, 6, 8 and min X at s = 8 (M points)")
for name,f in starts:
    for M in (101,201,401,801):
        z=np.linspace(0,L,M); dz=z[1]-z[0]; S=np.array(start(f)); e=[]
        for st in range(4001):
            if st in (1000,2000,3000,4000): e.append(abs(S[4]-Xgeo(S))[2:-2].max())
            if st<4000: k1=rhs(S);k2=rhs(S+ds/2*k1); S=S+ds*k2
        print(f"{name:13s} M={M:4d} "+" ".join(f"{x:.1e}" for x in e)+f"  min X {S[4].min():.4f}")
