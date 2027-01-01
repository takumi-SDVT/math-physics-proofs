"""First variation of A1 = p* - p - P/2 and A2 = chi+chi* - kappa when the labels move by dU = U' V (V = calV), at fixed F:
 d p = m V + n V+ ,  d chi = r^2 (n V+ - m V) ;  V+ = V(w+alpha).   z = V - V(.+beta), beta = alpha+pi, so z = V - V+*, z* = V* - V+.
Exact: 2m-combination.  Shows d(A1 + A2/r^2) + 2 m z = terms with (m-n*), (m*-n), (r*^2-r^2)."""
import sympy as sp
m,n,ms,ns,r2,rs2,V,Vp,Vs,Vps=sp.symbols('m n ms ns r2 rs2 V Vp Vs Vps')
dp=m*V+n*Vp;dps=ms*Vs+ns*Vps;dc=r2*(n*Vp-m*V);dcs=rs2*(ns*Vps-ms*Vs)
e=sp.expand(dps-dp+(dc+dcs)/r2+2*m*(V-Vps))
print('remainder:',sp.factor(e.subs({ns:m+sp.Symbol('a'),ms:n+sp.Symbol('b'),rs2:r2+sp.Symbol('c')}).expand()))
print('at a=b=c=0:',sp.simplify(e.subs({ns:m,ms:n,rs2:r2})))
