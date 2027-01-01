# Finite-difference test of (5) and (6). N=2, curved or flat field space, m branes per side.
# field metric G = diag(1, exp(2*al*x)), al=0 flat.  State: x(2), p(2, contravariant), u, log a, I2=int a^2, I4=int a^4
import numpy as np
from scipy.integrate import solve_ivp
rng=np.random.default_rng(1)
k=0.7
import sys,warnings; warnings.filterwarnings('ignore'); H=float(sys.argv[1]) if len(sys.argv)>1 else 2.5e-4
class Pot:                      # smooth generic function on R^2 with gradient
    def __init__(s,c0,amp):
        s.c0=c0; s.g=amp*rng.normal(size=2); h=amp*rng.normal(size=(2,2)); s.h=h+h.T
        s.w=rng.normal(size=2); s.b=amp*rng.normal()
    def v(s,x): return s.c0+s.g@x+.5*x@s.h@x+s.b*np.sin(s.w@x)
    def d(s,x): return s.g+s.h@x+s.b*np.cos(s.w@x)*s.w
class Side:
    def __init__(s,m,al):
        s.m,s.al=m,al; s.V=Pot(-0.9,.25)
        s.t=[Pot(rng.normal()*.3 if i<m-1 else -1.1,.2) for i in range(m)]
    def G(s,x): return np.array([1.,np.exp(2*s.al*x[0])])
    def up(s,x,cov): return cov/s.G(x)
    def rhs(s,y,z,nu):
        x,p,u,la=z[:2],z[2:4],z[4],z[5]; G=s.G(x); al=s.al
        Gam=np.array([-al*G[1]*p[1]**2, 2*al*p[0]*p[1]])
        pp=(G*p*p).sum(); dp=4*k*u*p+s.up(x,s.V.d(x))-Gam
        return np.r_[p,dp,2*pp+nu/k*np.exp(-2*la),-k*u,np.exp(2*la),np.exp(4*la)]
    def E(s,z,nu):
        x,p,u,la=z[:2],z[2:4],z[4],z[5]
        return .5*(s.G(x)*p*p).sum()-s.V.v(x)-k*u*u+nu/k*np.exp(-2*la)
    def shoot(s,q,l,nu,stop=0):
        """integrate from y_m to y=0. returns phi0,p0(contrav),u0,mu,E_i,J_i,A   (a(0)=1)"""
        t=s.t[-1]; z=np.r_[q,s.up(q,-.5*t.d(q)),-t.v(q),0,0,0]; E=[0]*s.m; J=[0]*s.m
        for i in range(s.m-1,-1,-1):
            E[i]=s.E(z,nu); i4=z[7]
            z=solve_ivp(s.rhs,(0,-l[i]),z,args=(nu,),method='DOP853',rtol=1e-13,atol=1e-14).y[:,-1].copy()
            s.drift=max(getattr(s,'drift',0),abs(s.E(z,nu)-E[i])) if abs(z).max()<20 else getattr(s,'drift',0)   # E constant in the segment
            J[i]=i4-z[7]
            if i==stop and stop>0: return z
            if i>0:
                x=z[:2].copy(); z[4]-=2*s.t[i-1].v(x); z[2:4]-=s.up(x,s.t[i-1].d(x))
        a0=np.exp(z[5]); 
        return dict(f=z[:2],p=z[2:4],u=z[4],mu=nu/a0**2,E=np.array(E),J=np.array(J)/a0**4,A=-z[6]/a0**2,a0=a0)
def deriv(fun,x):              # Richardson central differences, all parameters
    out=[]
    for i in range(len(x)):
        e=np.zeros(len(x)); e[i]=1; D=lambda h:(fun(x+h*e)-fun(x-h*e))/(2*h)
        out.append((4*D(H)-D(2*H))/3)
    return np.array(out)
print("== (5) off the constraint, all parameters (q,l,nu)")
for m in (1,2,3):
  for al in (0,.6):
    for trial in range(2):
        s=Side(m,al); x0=np.r_[.3*rng.normal(size=2),rng.uniform(.25,.5,m),rng.normal()*.5]
        vec=lambda x:(lambda r:np.r_[r['f'],r['u'],r['mu'],r['A'],r['E']])(s.shoot(x[:2],x[2:2+m],x[-1]))
        r=s.shoot(x0[:2],x0[2:2+m],x0[-1]); D=deriv(vec,x0)
        lhs=D[:,2]-2*D[:,:2]@(s.G(r['f'])*r['p'])
        rhs=-2*D[:,5:]@r['J']+(r['A']*D[:,3]-r['mu']*D[:,4])/k
        print(f"m={m} al={al} mu={r['mu']:+.3f} E={np.round(r['E'],3)} max|lhs|={abs(lhs).max():.3f} max|lhs-rhs|={abs(lhs-rhs).max():.1e} drift(E)={s.drift:.0e}")
# exact solutions: shift V so that E_m=0, shift t_i so that E_i=E_{i+1}, then choose U with the right value and gradient.
def tune(s,q,l,nu):
    from scipy.optimize import brentq
    r=s.shoot(q,l,nu); s.V.c0+=r['E'][-1]
    for i in range(s.m-2,-1,-1):
        z=s.shoot(q,l,nu,stop=i+1); x=z[:2]; t=s.t[i]
        # u- = u+ - 2t, p- = p+ - dt ; need .5|p-|^2-k u-^2 = .5|p+|^2-k u+^2
        pm=z[2:4]-s.up(x,t.d(x)); G=s.G(x)
        w=z[4]**2+.5*((G*pm*pm).sum()-(G*z[2:4]**2).sum())/k
        assert w>0; t.c0+=(z[4]+np.sqrt(w))/2-t.v(x)
class UU:                      # U(phi,c)= u0 + g.(x-x0)+quad + (c-cs)*f(x), f>0
    def __init__(s,x0,u0,g,cs):
        s.x0,s.u0,s.g,s.cs=x0,u0,g,cs; h=rng.normal(size=(2,2)); s.h=.3*(h+h.T); s.w=rng.normal(size=2)
    def f(s,x): return 1.3+.5*np.sin(s.w@x)
    def base(s,x): d=x-s.x0; return s.u0+s.g@d+.5*d@s.h@d
    def C(s,x,u): return s.cs+(u-s.base(x))/s.f(x)
print("== (6) at exact solutions; dF by differences of F")
AL=eval(sys.argv[2]) if len(sys.argv)>2 else (0,.6); SEED=int(sys.argv[3]) if len(sys.argv)>3 else 1
PAIRS=eval(sys.argv[4]) if len(sys.argv)>4 else ((1,1),(2,1))
rng=np.random.default_rng(SEED)
for al in AL:
  for m in (1,2,3):
    s=Side(m,al); x0=np.r_[.3*rng.normal(size=2),rng.uniform(.15,.25,m),.4*rng.choice([-1,1])]
    tune(s,x0[:2],x0[2:2+m],x0[-1]); r=s.shoot(x0[:2],x0[2:2+m],x0[-1]); cs=.37
    U=UU(r['f'],r['u'],2*s.G(r['f'])*r['p'],cs)
    def FF(x):
        r=s.shoot(x[:2],x[2:2+m],x[-1]); return np.r_[U.C(r['f'],r['u'])+2*(r['J']@r['E'])/U.f(r['f']),r['mu'],r['A']]
    D=deriv(FF,x0); rhs=(r['A']*D[:,1]-r['mu']*D[:,2])/(k*U.f(r['f']))
    print(f"one side  m={m} al={al} |E|={abs(r['E']).max():.0e} F-c={FF(x0)[0]-cs:+.0e} max|dF|={abs(D[:,0]).max():.3f} max|dF-rhs|={abs(D[:,0]-rhs).max():.1e}")
  for mp,mm in PAIRS:
    from scipy.optimize import brentq,fsolve
    # build side -, then side + whose phi(0) is matched by solving for q+, with common mu (nu found from mu)
    sm,sp=Side(mm,al),Side(mp,al); mu=.12*rng.choice([-1,1])
    def atmu(s,q,l,mu): 
        g=lambda n:s.shoot(q,l,n)['mu']-mu
        b=mu
        while g(b)*mu<0: b*=1.3
        nu=brentq(g,0,b,xtol=1e-16,rtol=1e-14); return s.shoot(q,l,nu),nu
    lm,lp=rng.uniform(.1,.2,mm),rng.uniform(.1,.2,mp); qm=.2*rng.normal(size=2); qp=qm.copy()
    for it in range(15):                 # alternate tuning and matching
        _,n=atmu(sm,qm,lm,mu); tune(sm,qm,lm,n); rm,n=atmu(sm,qm,lm,mu)
        _,n=atmu(sp,qp,lp,mu); tune(sp,qp,lp,n)
        qp=fsolve(lambda q:atmu(sp,q,lp,mu)[0]['f']-rm['f'],qp,xtol=1e-13); rp,n=atmu(sp,qp,lp,mu)
        if max(abs(rp['E']).max(),abs(rm['E']).max())<1e-11: break
    cs=.2; U=UU(rp['f'],.5*(rp['u']+rm['u']),sp.G(rp['f'])*(rp['p']+rm['p']),cs)
    def FF(x):
        a,_=atmu(sp,x[:2],x[2:2+mp],x[-1]); b,_=atmu(sm,x[2+mp:4+mp],x[4+mp:4+mp+mm],x[-1])
        C=U.C(a['f'],.5*(a['u']+b['u'])); f=U.cs*0+U.f(a['f'])
        return np.r_[C+(a['J']@a['E']+b['J']@b['E'])/f-(sm.G(b['f'])*b['p'])@(b['f']-a['f'])/f,a['A']+b['A']]
    x0=np.r_[qp,lp,qm,lm,mu]; D=deriv(FF,x0); dmu=np.zeros(len(x0)); dmu[-1]=1
    rhs=((rp['A']+rm['A'])*dmu-mu*D[:,1])/(2*k*U.f(rp['f']))
    print(f"two sides m=({mp},{mm}) al={al} |E|={max(abs(rp['E']).max(),abs(rm['E']).max()):.0e} F-c={FF(x0)[0]-cs:+.0e} max|dF|={abs(D[:,0]).max():.3f} max|dF-rhs|={abs(D[:,0]-rhs).max():.1e}")
