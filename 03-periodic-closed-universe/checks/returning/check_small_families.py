"""Checks for returning_small.md: (1) C' = -2SC symbolically; (2) linearisation; (3) Jacobians of the scaled shooting maps at d=0; (4) size of the families' deviation from the linear solution."""
import sympy as sp,numpy as np
x=sp.symbols('x1:4');v=sp.symbols('v1:4');e=[sp.exp(2*u) for u in x];P=e[0]*e[1]*e[2]
Ric=[2*(e[i]**2-(e[(i+1)%3]-e[(i+2)%3])**2)/P for i in range(3)];S=sum(v);C=(sum(Ric)+S**2-sum(u*u for u in v))/2-2
dC=sum(sp.diff(C,x[i])*v[i]+sp.diff(C,v[i])*(2-v[i]*S-Ric[i]) for i in range(3))
print("C'+2SC =",sp.simplify(sp.expand(dC+2*S*C)))
z={u:0 for u in x+v};A=sp.Matrix(3,3,lambda i,j:sp.diff(2-Ric[i],x[j]).subs(z));print('linear part x\'\'=',A.tolist(),'eigenvalues',A.eigenvals(),' C(0)=',C.subs(z))
from bianchi9_map import fam
w=np.sqrt(8)
# scaled map G(zeta;d)=F(.)/d ; zeta: L (s/d,h), P (s1/d,s2/d,h), R (s/d,W=w1/(omega d),h)
def G(n,ze,d):
    F=fam[n][0];y=(ze[0]*d,ze[1]) if n=='L' else (ze[0]*d,ze[1]*d,ze[2]) if n=='P' else (ze[0]*d,ze[1]*w*d,ze[2]);return np.array(F(np.array(y),d))/d
z0=dict(L=[0,np.pi/w],P=[0,0,np.pi/2/w],R=[0,np.sqrt(3)/2,np.pi/3/w])
for n in 'LPR':
    a=np.array(z0[n],float);d=1e-4;I=np.eye(len(a));J=np.array([(G(n,a+1e-3*q,d)-G(n,a-1e-3*q,d))/2e-3 for q in I]).T
    print(n,'|G(z0;d)| for d=1e-2,1e-3,1e-4:',[float('%.1e'%np.abs(G(n,a,q)).max()) for q in(1e-2,1e-3,1e-4)],' det J(d->0) %.4f'%np.linalg.det(J))
print('formula for L, -(16/3)sinh(2h):',-16/3*np.sinh(2*np.pi/w))
