# theta = du - 2 p.dphi, E = |p|^2/2 - V - k u^2.  Off the constraint: E' = 0 and theta' = 4 k u theta + 2 dE.
import sympy as sp
y,s,k=sp.symbols('y s k'); f1,f2,u=[sp.Function(n)(y,s) for n in('f1','f2','u')]; V=sp.Function('V')
a,b=sp.symbols('a b'); p1,p2=[sp.Function(n)(y,s) for n in('p1','p2')]
V1=sp.Function('V1')(y,s);V2=sp.Function('V2')(y,s)      # gradient of V along the solution
dy={sp.Derivative(f1,y):p1,sp.Derivative(f2,y):p2,sp.Derivative(p1,y):4*k*u*p1+V1,sp.Derivative(p2,y):4*k*u*p2+V2,sp.Derivative(u,y):2*(p1**2+p2**2)}
d=lambda g:sp.diff(g,s)
theta_y=sp.diff(dy[sp.Derivative(u,y)],s)-2*(dy[sp.Derivative(p1,y)]*d(f1)+dy[sp.Derivative(p2,y)]*d(f2))-2*(p1*d(p1)+p2*d(p2))
dE=p1*d(p1)+p2*d(p2)-V1*d(f1)-V2*d(f2)-2*k*u*d(u)
theta=d(u)-2*(p1*d(f1)+p2*d(f2))
print("theta' - 4ku theta - 2 dE =",sp.simplify(sp.expand(theta_y-4*k*u*theta-2*dE)))
Ey=p1*dy[sp.Derivative(p1,y)]+p2*dy[sp.Derivative(p2,y)]-V1*p1-V2*p2-2*k*u*dy[sp.Derivative(u,y)]
print("E' =",sp.simplify(sp.expand(Ey)))
