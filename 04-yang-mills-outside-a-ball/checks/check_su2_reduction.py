"""The SU(2) connection behind proof.md, written out with 2x2 matrices, exact (sympy).
A_t=-a_t T_r, A_r=-a_r T_r, A_th=(u-1)T_ph+v T_th, A_ph=sin(th)(-(u-1)T_th+v T_ph), w=u+iv, T(n)=-i n.sigma/2.
Checked: (1) the full Yang-Mills equations are (E1),(E2); (2) the energy density; (3) g=exp(i chi x.sigma/2) acts by
w->e^{i chi}w, a->a-d chi; (4) D(x.sigma)=0 in t,r always and in the angular directions iff w=0.
All derivatives are taken for general angles; the result is then evaluated at one direction with rational sines and cosines,
which is enough because every expression is covariant under rotations."""
import sympy as sp
t,r,th,ph=X=sp.symbols('t r theta phi',real=True); I=sp.I; d=sp.diff; q=sp.Rational
u,v,a,b,chi=[sp.Function(n)(t,r) for n in ('u','v','a_t','a_r','chi')]
sig=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-I],[I,0]]),sp.Matrix([[1,0],[0,-1]])]
T=lambda n:-I/2*(n[0]*sig[0]+n[1]*sig[1]+n[2]*sig[2]); S,C=sp.sin,sp.cos
Tr,Tt,Tp=T((S(th)*C(ph),S(th)*S(ph),C(th))),T((C(th)*C(ph),C(th)*S(ph),-S(th))),T((-S(ph),C(ph),0))
at=lambda M:M.applyfunc(lambda e:e.subs({S(th):q(3,5),C(th):q(4,5),S(ph):q(12,13),C(ph):q(5,13)}))
def pr(M): M=at(M.applyfunc(sp.expand)); return [sp.expand(-2*(M*at(B)).trace()) for B in (Tr,Tt,Tp)]
zero=lambda L:all(sp.simplify(x)==0 for x in L)
def conn(u,v,a,b): return [-a*Tr,-b*Tr,(u-1)*Tp+v*Tt,S(th)*(-(u-1)*Tt+v*Tp)]
com=lambda A,B:A*B-B*A
A=conn(u,v,a,b); gi=[-1,1,1/r**2,1/(r*S(th))**2]; rg=r**2*S(th)
F=[[d(A[n],X[m])-d(A[m],X[n])+com(A[m],A[n]) for n in range(4)] for m in range(4)]
YM=[sum((d(rg*gi[m]*gi[n]*F[m][n],X[m])+rg*gi[m]*gi[n]*com(A[m],F[m][n]) for m in range(4)),sp.zeros(2,2))/rg for n in range(4)]
Dt=lambda f:(d(f[0],t)-a*f[1],d(f[1],t)+a*f[0]); Dr=lambda f:(d(f[0],r)-b*f[1],d(f[1],r)+b*f[0]); w=(u,v)
sq=lambda f:f[0]**2+f[1]**2; Im=lambda x,y:x[0]*y[1]-x[1]*y[0]; Q=r**2*(d(b,t)-d(a,r))
e1=[Dr(Dr(w))[i]-Dt(Dt(w))[i]+w[i]*(1-sq(w))/r**2 for i in (0,1)]; c1=d(Q,r)+2*Im(w,Dt(w)); c2=d(Q,t)+2*Im(w,Dr(w))
P=[pr(M) for M in YM]; s=q(3,5)
want=[[c1/r**2,0,0],[c2/r**2,0,0],[0,e1[1]/r**2,e1[0]/r**2],[0,-e1[0]/r**2/s,e1[1]/r**2/s]]
for n,name in enumerate(('t','r','theta','phi')):
    good=[any(zero([P[n][k]-g*want[n][k]]) for g in (1,-1)) for k in range(3)]
    print('Yang-Mills, component',name,': equals (E1)/(E2) up to a nonzero factor:',all(good))
n2=lambda M:sum(x**2 for x in pr(M))
E2=n2(F[0][1])+(n2(F[0][2])+n2(F[0][3])/s**2)/r**2; B2=(n2(F[1][2])+n2(F[1][3])/s**2)/r**2+n2(F[2][3])/s**2/r**4
print('r^2(|E|^2+|B|^2)=Q^2/r^2+2|D_t w|^2+2|D_r w|^2+(1-|w|^2)^2/r^2:',zero([sp.expand(r**2*(E2+B2)-Q**2/r**2-2*sq(Dt(w))-2*sq(Dr(w))-(1-sq(w))**2/r**2)]))
c,z=C(chi/2),S(chi/2); g=c*sp.eye(2)-2*z*Tr; h=c*sp.eye(2)+2*z*Tr
co,si=c**2-z**2,2*c*z; B=conn(u*co-v*si,u*si+v*co,a-d(chi,t),b-d(chi,r)); k,m=sp.symbols('k m')
def zt(M):
    out=[]
    for x in pr(M): y=sp.expand(x.subs({c:k,z:m})); out.append(sp.expand(sp.rem(sp.Poly(y,m),sp.Poly(m**2+k**2-1,m)).as_expr()))
    return zero(out)
print('gauge action on (w,a):',all(zt(g*A[i]*h-d(g,X[i])*h-B[i]) for i in range(4)))
Phi=2*I*Tr; D=[pr((d(Phi,X[i])+com(A[i],Phi))/(2*I)) for i in range(4)]
print('D(x.sigma)/2i in t,r:',[[sp.simplify(x) for x in y] for y in D[:2]],' theta:',[sp.simplify(x) for x in D[2]],' phi (sin theta=3/5):',[sp.simplify(x) for x in D[3]])
