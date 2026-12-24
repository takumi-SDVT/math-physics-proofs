"""Exact initial data for Lambda + massless scalar on S^3, first order = pure N=3 mode, and the second-order shift of the charge.
K_ij=0, phi=const on the slice, h=psi^4 h_round, psi=1+eps Y+eps^2 s, Y=sin3x/sinx.  kappa=8piG, Lambda=2, radius 1.
Momentum constraint D^jK_ij-D_iK=-kappa Pi D_i phi: both sides 0.  Hamiltonian constraint R=2Lambda+kappa Pi^2 defines Pi."""
import sympy as sp
x,e,s,s2=sp.symbols('x epsilon s s2',real=True)
Y=sp.simplify(sp.expand_trig(sp.sin(3*x)/sp.sin(x)))
Yb=sp.Function('W')  # arbitrary second-order inhomogeneous piece checked below through N=5
Y5=sp.simplify(sp.expand_trig(sp.sin(5*x)/sp.sin(x)))
lap=lambda f:sp.diff(sp.sin(x)**2*sp.diff(f,x),x)/sp.sin(x)**2
print('Laplace eigenvalues:',sp.simplify(lap(Y)/Y),sp.simplify(lap(Y5)/Y5))
psi=1+e*Y+e**2*(s+s2*Y5)
R=psi**-5*(6*psi-8*lap(psi))
avg=lambda f:sp.simplify(sp.integrate(sp.expand(sp.simplify(f*sp.sin(x)**2)),(x,0,sp.pi))*2/sp.pi)
Pi=sp.sqrt(R-4)                        # sqrt(kappa) Pi ; background sqrt2
q=psi**6*Pi                            # density of the charge of phi -> phi+const
for k in (0,1,2):
    c=sp.diff(q,e,k).subs(e,0)/sp.factorial(k)
    print('charge, order',k,':',avg(sp.expand(sp.simplify(sp.expand_trig(c)))))
rho=[sp.diff(R-4,e,k).subs(e,0)/sp.factorial(k) for k in (1,)]
print('kappa*2rho first order / Y:',sp.simplify(rho[0]/Y))
a=sp.symbols('a',positive=True); Q=a**3*sp.sqrt(6/a**2-4)
print('homogeneous: Q(1),Q\'(1),Q\'\'(1)=',Q.subs(a,1),sp.simplify(sp.diff(Q,a).subs(a,1)),sp.simplify(sp.diff(Q,a,2).subs(a,1)))
