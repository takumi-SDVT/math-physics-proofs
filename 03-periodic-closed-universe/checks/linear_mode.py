from sympy import *
x,nu,A,B=symbols('x nu A B')
S,C=sin(x),cos(x)
psi,psx=symbols('psi psx')
# derivative algebra: psi_x=psx, psx_x=-2cot psx-(nu^2-1)psi
def d(e): return diff(e,x)+diff(e,psi)*psx+diff(e,psx)*(-2*C/S*psx-(nu**2-1)*psi)
be=A*psi+B*C/S*psx
r=d(d(be))+(2+2*C**2)/(S*C)*d(be)+4*be+(nu**2-5)*be
r=simplify(expand(together(r)))
p=Poly(numer(together(r)),psi,psx); print([factor(simplify(c)) for c in p.coeffs()])
