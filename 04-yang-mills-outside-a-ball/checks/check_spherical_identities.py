# symbolic checks for proof.md: Euler-Lagrange equations, compatibility of (E2), expansion of D_t^2, IBP identity
import sympy as sp
t,r,ep=sp.symbols('t r epsilon',real=True)
u,v,a,b=[sp.Function(n)(t,r) for n in('u','v','a','b')]  # w=u+iv, a_t=a, a_r=b
Dt=lambda f:(sp.diff(f[0],t)-a*f[1], sp.diff(f[1],t)+a*f[0])
Dr=lambda f:(sp.diff(f[0],r)-b*f[1], sp.diff(f[1],r)+b*f[0])
sq=lambda f:f[0]**2+f[1]**2
w=(u,v); f=sp.diff(b,t)-sp.diff(a,r); Q=r**2*f; Im=lambda x,y:x[0]*y[1]-x[1]*y[0]  # Im(conj x * y)
Lag=r**2*f**2/2+sq(Dt(w))-sq(Dr(w))-(1-sq(w))**2/(2*r**2)
def EL(q):
    return sp.diff(Lag,q)-sp.diff(sp.diff(Lag,sp.diff(q,t)),t)-sp.diff(sp.diff(Lag,sp.diff(q,r)),r)
DD=lambda D:D(D(w)); N=[x*(1-sq(w))/r**2 for x in w]
e1=[2*(-DD(Dt)[i]+DD(Dr)[i]+N[i]) for i in(0,1)]
print('E1:',[sp.simplify(sp.expand(EL(q)-e1[i])) for i,q in enumerate((u,v))])
print('E2 (a_t):',sp.simplify(sp.expand(EL(a)-(sp.diff(Q,r)+2*Im(w,Dt(w))))))
print('E2 (a_r):',sp.simplify(sp.expand(EL(b)-(-sp.diff(Q,t)-2*Im(w,Dr(w))))))
# expansion of D_t^2 with a=al(r)+be(t,r)
al=sp.Function('al')(r); be=sp.Function('be')(t,r); W=sp.Function('W')(t,r)
D=lambda x:sp.diff(x,t)+sp.I*al*x; Dfull=lambda x:sp.diff(x,t)+sp.I*(al+be)*x
print('D_t^2:',sp.simplify(sp.expand(Dfull(Dfull(W))-(D(D(W))+sp.I*sp.diff(be,t)*W+2*sp.I*be*D(W)-be**2*W))))
# current splitting
x0,y0=[sp.Function(n)(r) for n in('x0','y0')]; x1,y1=[sp.Function(n)(t,r) for n in('x1','y1')]
w0=(x0,y0); w1=(x1,y1); d=lambda f:(sp.diff(f[0],r),sp.diff(f[1],r)); s=(x0+x1,y0+y1)
print('current:',sp.simplify(sp.expand(Im(s,d(s))-(Im(w0,d(w0))+sp.diff(Im(w0,w1),r)-Im(d(w0),w1)+Im(w1,d(w0))+Im(w1,d(w1))))))
