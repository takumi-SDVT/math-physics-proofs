# Part 2, Step 6: arm identity with inner branes, moving branes (theta, also wrong order), ends e1,e2,s_n, off all constraints. N=2
import numpy as np
from scipy.integrate import solve_ivp
k=0.7;N=2;q=1.0
rng=np.random.default_rng(5)
class Fn:
    def __init__(s,c,sc): s.c=c;s.g=sc*rng.normal(size=N);B=sc*rng.normal(size=(N,N));s.H=(B+B.T)/2;s.w=rng.normal(size=N);s.al=sc*rng.normal()
    def v(s,f): return s.c+s.g@f+.5*f@s.H@f+s.al*np.sin(s.w@f)
    def d(s,f): return s.g+s.H@f+s.al*np.cos(s.w@f)*s.w
Vs=[[Fn(-1.2,.15) for _ in range(3)] for _ in range(2)]
ts=[[Fn(.12,.1) for _ in range(2)] for _ in range(2)]; tl=Fn(-1.3,.1); U0=Fn(1.,.15); h=Fn(1.2,.1)
U=lambda f,c:U0.v(f)+c*h.v(f)+.1*c**3
dU=lambda f,c:U0.d(f)+c*h.d(f)
Uc=lambda f,c:h.v(f)+.3*c*c
def flow(V,z,s0,s1,mu):   # z = f,P,l,A,J   in time s
    def rhs(s,z):
        f=z[:N];P=z[N:2*N];l=z[2*N];b=mu/k*np.exp(2*k*s-2*l);P2=P@P
        return np.concatenate([P,(4*k-2*P2-b)*P+np.exp(-2*l)*V.d(f),[2*P2+b,np.exp(-2*k*s-l),np.exp(-4*k*s-l)]])
    if s0==s1: return z
    return solve_ivp(rhs,(s0,s1),z,method='DOP853',rtol=3e-14,atol=1e-15).y[:,-1]
def E(V,z,s,mu):
    f=z[:N];P=z[N:2*N];u=np.exp(z[2*N]);p=u*P
    return .5*p@p-V.v(f)-k*u*u+mu/k*np.exp(2*k*s)
def arm(i,f,p,u,mu,times,end):
    z=np.concatenate([f,p/u,[np.log(u),0,0]]);s=0;Es=[];Js=[];J0=0
    for j,T in enumerate(times):
        z=flow(Vs[i][j],z,s,T,mu);s=T;Es.append(E(Vs[i][j],z,s,mu));Js.append(z[2*N+2]-J0);J0=z[2*N+2]
        f=z[:N];u=np.exp(z[2*N]);p=u*z[N:2*N];up=u+2*ts[i][j].v(f);pp=p+ts[i][j].d(f)
        z=z.copy();z[N:2*N]=pp/up;z[2*N]=np.log(up)
    V=Vs[i][len(times)];z=flow(V,z,s,end,mu);Es.append(E(V,z,end,mu));Js.append(z[2*N+2]-J0)
    u=np.exp(z[2*N]);return z[:N],u*z[N:2*N],u,z[2*N+1],np.array(Es),np.array(Js)
def grad(fun,X,hh=1e-3):
    out=[]
    for j in range(len(X)):
        e=np.eye(len(X))[j];g=lambda t:fun(X+t*e)
        out.append((45*(g(hh)-g(-hh))-9*(g(2*hh)-g(-2*hh))+(g(3*hh)-g(-3*hh)))/(60*hh))
    return np.array(out).T
def test(name,kind,two,X):
    # X: f0,(p+,u+),c,mu,times...
    def unpack(X):
        f=X[:N]
        if two: p=X[N:2*N];u=X[2*N];c,mu=X[2*N+1:2*N+3];r=X[2*N+3:]
        else: c,mu=X[N:N+2];r=X[N+2:];p=dU(f,c)/2;u=U(f,c)
        return f,p,u,c,mu,r
    def res(X):
        f,p,u,c,mu,r=unpack(X);arms=[(p,u)]+([(dU(f,c)-p,2*U(f,c)-u)] if two else [])
        return [arm(i,f,pp,uu,mu,r[3*i:3*i+2],r[3*i+2] if kind!='sn' else 2.5) 
for i,(pp,uu) in enumerate(arms)]
    f,p,u,c,mu,r=unpack(X);R=res(X);na=len(R)
    vec=lambda g:grad(lambda Y:np.atleast_1d(g(res(Y))),X)
    dmu=np.zeros(len(X));dmu[(2*N+2) if two else 
N+1]=1;dc=np.zeros(len(X));dc[(2*N+1) if two else N]=1
    rhs=0;endt=[]
    for i in range(na):
        fe,pe,ue,A,Es,Js=R[i];a=np.exp(-k*(r[3*i+2] if kind!='sn' else 2.5))
        dE=vec(lambda R:R[i][4]);dA=vec(lambda R:R[i][3])[0];th=vec(lambda R:R[i][2])[0]-2*pe@vec(lambda R:R[i][0])
        rhs=rhs-2*Js@dE+(A*dmu-mu*dA)/k;endt.append((a,th))
    if kind=='sn': rhs=rhs+sum(a**4*t for a,t in endt)
    if kind=='e1':
        for i,(a,_) in enumerate(endt):
            X_=2*R[i][1]+tl.d(R[i][0]);rhs=rhs+a**4*(vec(lambda R:R[i][2]+tl.v(R[i][0]))[0]-X_@vec(lambda R:R[i][0]))
    if kind=='e2':
        ap,am=endt[0][0],endt[1][0];Xx=R[0][1]+R[1][1]+tl.d(R[0][0])
        s=vec(lambda R:R[0][2]+R[1][2]+2*tl.v(R[0][0]))[0]-2*Xx@vec(lambda R:R[0][0])+2*R[1][1]@vec(lambda R:R[0][0]-R[1][0])
        rhs=rhs+ap**4*s+(am**4-ap**4)*endt[1][1]
    lhs=(2 if two else 1)*Uc(f,c)*dc
    print(f"{name:52s} max|lhs-rhs|={np.max(np.abs(lhs-rhs)):.1e}  E_i={np.round(np.concatenate([x[4] for x in R]),2)}",flush=True)
f0=np.array([.2,-.1]);p0=np.array([.15,.1])
for mu in (.05,-.05):
  for o,(T1,T2) in {'ordered':(.7,1.4),'wrong order':(.75,.70)}.items():
    a1=[T1,T2,2.1];a2=[.5,1.1,1.9]
    for kd in ('sn','e1'): test(f"one arm  {kd} mu={mu} {o}",kd,False,np.array([*f0,.1,mu,*a1]))
    for kd in ('sn','e1','e2'): test(f"two arms {kd} mu={mu} {o}",kd,True,np.array([*f0,*p0,1.05,.1,mu,*a1,*a2]))
