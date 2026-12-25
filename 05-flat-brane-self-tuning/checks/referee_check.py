import itertools, math, numpy as np, sympy as sp
from scipy.linalg import expm
from scipy.integrate import solve_ivp
from scipy.optimize import linprog

print("== A. symbolic identities, N=2, V,T,f arbitrary functions ==")
k,c,y=sp.symbols('k c y'); N=2
x=sp.symbols('x0:2'); p=sp.symbols('p0:2'); u=sp.Symbol('u')
dx=sp.symbols('dx0:2'); dp=sp.symbols('dp0:2'); du=sp.Symbol('du'); dc=sp.Symbol('dc')
V=sp.Function('V')(*x); T=sp.Function('T')(*x); f=sp.Function('f')(*x)
F=[*p]+[4*k*u*p[i]+sp.diff(V,x[i]) for i in range(N)]+[2*sum(q*q for q in p)]
Z=[*x,*p,u]; dZ=[*dx,*dp,du]
dF=[sum(sp.diff(g,Z[j])*dZ[j] for j in range(5)) for g in F]      # variational equation
th=du-2*sum(p[i]*dx[i] for i in range(N))
dth=dF[4]-2*sum(F[2+i]*dx[i]+p[i]*dF[i] for i in range(N))        # d/dy of theta
E=sum(q*q for q in p)/2-V-k*u*u
dE=sum(sp.diff(E,Z[j])*dZ[j] for j in range(5))
print("dE/dy =",sp.simplify(sum(sp.diff(E,Z[j])*F[j] for j in range(5))))
print("(6): d(theta)/dy - 4ku theta - 2 dE =",sp.simplify(sp.expand(dth-4*k*u*th-2*dE)))
U=T+c*f
u0=sum(sp.diff(U,x[i])*dx[i] for i in range(N))+f*dc
print("theta(y=0) - f dc =",sp.simplify(sp.expand(u0-2*sum(sp.diff(U,x[i])/2*dx[i] for i in range(N))-f*dc)))

print("== B. sup over h of |exp(A_h q)| / ((1+q) exp(Lambda q)), a=1, M+=2, h in [-50,2] ==")
a=1.;Mp=2.;L=.5*(a+math.sqrt(a*a+4*Mp))
hs=np.concatenate([np.linspace(-50,2,2001),-a*a/4+np.linspace(-1e-3,1e-3,201)])
for q in (1,3,10,30,100):
    print(q, max(np.abs(expm(np.array([[0,1],[h,a]])*q)).sum(1).max() for h in hs)/((1+q)*math.exp(L*q)))

print("== C. exponents: maximise under the stated constraints (a0=1, per unit nq) ==")
print("Step 7: zeta+(a0-3zeta)-(a0-zeta) =",sp.simplify(sp.sympify("z+(1-3*z)-(1-z)")))
z=0.1
for d in range(1,8):
    b=z/(2*d); m=math.ceil(d+1/b)
    e1=z+(1-3*z)+d*b-(1-z)-b; e2=z+(1-3*z)+d*b-m*b-b
    print("Step 9: d=%d beta=%.4f m=%d exponents %.4f %.4f (both must be <0)"%(d,b,m,e1,e2))

print("== D. formula (7) against finite differences, off the constraint, N=2 ==")
kk=.05
Vn=lambda X:-1-.3*np.cos(X[0])-.2*np.cos(X[1]+.4*X[0])
gV=lambda X:np.array([.3*np.sin(X[0])+.08*np.sin(X[1]+.4*X[0]),.2*np.sin(X[1]+.4*X[0])])
Tn=lambda X:.3*np.sin(X[0]*X[1]); gT=lambda X:.3*np.cos(X[0]*X[1])*np.array([X[1],X[0]])
fn=lambda X:1.5+np.sin(X[0]+2*X[1])/2; gf=lambda X:np.cos(X[0]+2*X[1])/2*np.array([1,2])
def rhs(t,s):
    P=s[2:4];w=s[4]
    return np.concatenate([P,4*kk*w*P+gV(s[:2]),[2*P@P,4*kk*w,math.exp(-s[5])]])
def start(q):
    X,cc=q[:2],q[2]; return np.concatenate([X,(gT(X)+cc*gf(X))/2,[Tn(X)+cc*fn(X),0,0]])
En=lambda s:s[2:4]@s[2:4]/2-Vn(s[:2])-kk*s[4]**2
rng=np.random.default_rng(1); worst=0
for _ in range(20):
    q0=np.array([*rng.uniform(-2,2,2),rng.uniform(-1,1)]); e=rng.normal(size=3); h=1e-5; Y=rng.uniform(.5,2)
    S=lambda q:solve_ivp(rhs,(0,Y),start(q),method='DOP853',rtol=1e-12,atol=1e-13).y[:,-1]
    s0,sp_,sm=S(q0),S(q0+h*e),S(q0-h*e); D=(sp_-sm)/(2*h)
    dG=(En(start(q0+h*e))-En(start(q0-h*e)))/(2*h)
    lhs=fn(q0)*e[2]; r=math.exp(-s0[5])*(D[4]-2*s0[2:4]@D[:2])-2*dG*s0[6]
    worst=max(worst,abs(lhs-r)/(1+abs(lhs)))
print("largest relative error of (7) in 20 random tests:",worst)

print("== E. attempt to break G': complete integral, G vanishes identically ==")
s=sp.sqrt(8*k); g=sp.Function('g')(x[1])
UU=(g+c)*sp.exp(s*x[0])          # T=g e^{s x0}, f=e^{s x0}
W=sum(sp.diff(UU,v)**2 for v in x)/8-k*UU**2
print("V = |grad U_c|^2/8 - k U_c^2 =",sp.simplify(W),"  dV/dc =",sp.simplify(sp.diff(W,c)))

print("== F. N=1, V=-1-0.3cos(phi), k=0.01: c-width of the set that is still near the limit at time y ==")
kk=.01; uin=math.sqrt(1.3/kk); a=4*kk*uin; lm=(a-math.sqrt(a*a+1.2))/2; lp=a-lm
r1=lambda t,s:[s[1],4*kk*s[2]*s[1]+.3*math.sin(s[0]),2*s[1]**2]
d=1e-6; ev=lambda t,s:s[1]; ev.terminal=True
b=solve_ivp(r1,(0,-400),[d,lm*d,uin-lm*d*d],method='DOP853',rtol=1e-13,atol=1e-16,events=ev)
Yt=-b.t[-1]; ph=b.y[0,-1]; print("start phi0=%.10f c=%.10f u_inf=%.6f a=%.4f lambda+=%.4f time to reach 1e-6: %.2f"%(ph,b.y[2,-1],uin,a,lp,Yt))
cof=lambda q:math.sqrt((1+.3*math.cos(q))/kk)
out=lambda t,s:abs(s[0])-.5; out.terminal=True
def exit_time(q):
    # clock starts when |phi| first drops below 0.5
    inn=lambda t,s:abs(s[0])-.5
    inn.terminal=True; inn.direction=-1
    A=solve_ivp(r1,(0,200),[q,0,cof(q)],method='DOP853',rtol=1e-13,atol=1e-15,events=inn)
    if A.status!=1: return 0
    o=lambda t,s:abs(s[0])-.5
    o.terminal=True; o.direction=1
    B=solve_ivp(r1,(0,60),A.y[:,-1],method='DOP853',rtol=1e-13,atol=1e-15,events=o)
    return B.t[-1]
pts=[]
for y0 in (8,12,16,20,24):
    ed=[]
    for sg in (1,-1):
        lo,hi=0.,.05
        for _ in range(45):
            mid=(lo+hi)/2
            if exit_time(ph+sg*mid)>y0: lo=mid
            else: hi=mid
        ed.append(ph+sg*lo)
    w=abs(cof(ed[0])-cof(ed[1])); pts.append((y0,w)); print("y=%d  c-width=%.3e  bound e^{-ay}=%.3e"%(y0,w,math.exp(-a*y0)))
q=np.array(pts); print("fitted decay rate %.4f; predicted lambda+=%.4f; needed at least about a=%.4f"%(-np.polyfit(q[:,0],np.log(q[:,1]),1)[0],lp,a))
