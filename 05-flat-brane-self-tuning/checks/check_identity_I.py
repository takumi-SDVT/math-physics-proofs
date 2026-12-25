"""Identity (I) of convex_potentials.md, Section 1, for pairs of solutions, N=2, general V (symbolic)."""
import sympy as sp
k=sp.Symbol('k',positive=True)
u1,u2,V1,V2=sp.symbols('u1 u2 V1 V2')
f1=sp.Matrix(sp.symbols('f11 f12')); f2=sp.Matrix(sp.symbols('f21 f22'))
p1=sp.Matrix(sp.symbols('p11 p12')); p2=sp.Matrix(sp.symbols('p21 p22'))
g1=sp.Matrix(sp.symbols('g11 g12')); g2=sp.Matrix(sp.symbols('g21 g22'))
df,dp,du=f2-f1,p2-p1,u2-u1
dot=lambda a,b:(a.T*b)[0]
D=du-2*dot(p1,df)
Dp=2*dot(p2,p2)-2*dot(p1,p1)-2*dot(4*k*u1*p1+g1,df)-2*dot(p1,dp)       # D' from (1)
Q=dot(dp,dp)+2*k*du**2+2*(V2-V1-dot(g1,df))
con={V1:dot(p1,p1)/2-k*u1**2, V2:dot(p2,p2)/2-k*u2**2}                    # (2)
print('(I): D\' - 4k u1 D = Q :',sp.expand((Dp-4*k*u1*D-Q).subs(con))==0)
