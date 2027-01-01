"""Symbolic checks for the gluing with a half-period shift (even N).
1. the ODE system along a curve (u(w),v(w)) for the scalars r, lu=r_u/phi_u, lv=r_v/phi_v, chi=phi_u phi_v e^{-varpi}, given m=phi_u du, n=phi_v dv, mh=X_u du, nh=X_v dv
2. its linearisation at the static solution, eigenvalues, and the condition delta(w+pi)=-sigma delta(w)
3. first variation of A1, A2 when the labels move"""
import sympy as sp
u,v=sp.symbols('u v');r=sp.Function('r')(u,v);p=sp.Function('p')(u,v);W=sp.Function('W')(u,v)
H=(r.diff(u)*r.diff(v)+sp.exp(W)/4)/r**2
ruv=-r*(H-sp.exp(W)/2);puv=-(r.diff(u)*p.diff(v)+r.diff(v)*p.diff(u))/r
ruu=W.diff(u)*r.diff(u)-r*p.diff(u)**2;rvv=W.diff(v)*r.diff(v)-r*p.diff(v)**2
rep=[(r.diff(u,2),ruu),(r.diff(v,2),rvv),(r.diff(u,v),ruv),(p.diff(u,v),puv)]
S=lambda e:sp.simplify(sp.expand(sp.sympify(e).doit().subs(rep).doit()))
lu=r.diff(u)/p.diff(u);lv=r.diff(v)/p.diff(v);chi=p.diff(u)*p.diff(v)*sp.exp(-W)
Xu=p.diff(u,2)/p.diff(u)-W.diff(u);Xv=p.diff(v,2)/p.diff(v)-W.diff(v)
Q=(1/(4*r)-r/2)/chi
ok=[S(lu.diff(u)-(-r*p.diff(u)-lu*Xu)),
    S(lu.diff(v)-p.diff(v)*(-lu*lv/r-Q+lu*(lu+lv)/r)),
    S(lv.diff(v)-(-r*p.diff(v)-lv*Xv)),
    S(lv.diff(u)-p.diff(u)*(-lu*lv/r-Q+lv*(lu+lv)/r)),
    S(sp.log(chi).diff(u)-(Xu-(lu+lv)/r*p.diff(u))),
    S(sp.log(chi).diff(v)-(Xv-(lu+lv)/r*p.diff(v))),
    S((r**2*p.diff(v)).diff(u)+(r**2*p.diff(u)).diff(v))]
print('ODE identities (all 0):',ok)
R,a,b,l=sp.symbols('R a b l')   # r, lu, lv, log chi
m=n=sp.Rational(1,2);Qs=(1/(4*R)-R/2)*sp.exp(-l)
f=sp.Matrix([a*m+b*n, -R*m+(-a*b/R-Qs+a*(a+b)/R)*n, -R*n+(-a*b/R-Qs+b*(a+b)/R)*m, -(a+b)/R*(m+n)])
st={R:1,a:0,b:0,l:sp.log(sp.Rational(1,4))}
print('static is an equilibrium:',f.subs(st).T);M=f.jacobian([R,a,b,l]).subs(st);print('linearisation',M,'eigenvalues',M.eigenvals())
L=sp.symbols('L',positive=True);sig=sp.Matrix([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]])
E=(M*L).exp();K=sp.simplify(E+sig);print('det(monodromy+sigma)=',sp.simplify(K.det()),' kernel',[sp.simplify(x).T for x in K.nullspace()])
