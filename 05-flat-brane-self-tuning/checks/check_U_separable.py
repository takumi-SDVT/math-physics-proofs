# Separable class of Dariescu-Dariescu: ds^2 = e^{2f(t)... }: a = A(t) w(y), n0 = w(y), b0 = 1, phi = phi(t), V = V0 constant, kappa = 0 (R_AB = 6k(d phi d phi + 2/3 V g))
from sympy import *
t,y=symbols('t y'); k,w0,Q,V0,c,om=symbols('k w0 Q V0 c omega',positive=True); x1,x2,x3=symbols('x1:4'); X=[t,x1,x2,x3,y]
def ric(g):
    gi=g.inv(); G=[[[sum(gi[i,d]*(diff(g[d,j],X[m])+diff(g[d,m],X[j])-diff(g[j,m],X[d])) for d in range(5))/2 for m in range(5)] for j in range(5)] for i in range(5)]
    return lambda j,m: sum(diff(G[i][j][m],X[i])-diff(G[i][j][i],X[m])+sum(G[i][i][d]*G[d][j][m]-G[i][m][d]*G[d][j][i] for d in range(5)) for i in range(5))
# AdS5 bulk, V0=-k: w = w0 cosh(k y); A^3 = sin(3 om t); phi' = c/A^3
A=sin(3*om*t)**Rational(1,3); w=w0*cosh(k*y); W=k*w0
ph=c/sin(3*om*t)
g=diag(-w**2,A**2*w**2,A**2*w**2,A**2*w**2,1); R=ric(g); V=-k
sub={om:k*w0, c:k*w0/sqrt(k)}   # om = k w0 ; k c^2 = om^2
res=[simplify((R(i,i)-6*k*((ph**2 if i==0 else 0)+Rational(2,3)*V*g[i,i])).subs(sub)) for i in (0,1,4)]
print('residuals tt,xx,yy:',res, ' ty:',simplify(R(0,4)))
print('box phi:',simplify(diff(A**3*w**4*ph/w**2,t)))
# The other sign: w = w0 sinh(k y), A^3 = sinh(3 om t), phi' = c/A^3, the same relations om = k w0, k c^2 = om^2
A=sinh(3*om*t)**Rational(1,3); w=w0*sinh(k*y); ph=c/sinh(3*om*t)
g=diag(-w**2,A**2*w**2,A**2*w**2,A**2*w**2,1); R=ric(g)
res=[simplify((R(i,i)-6*k*((ph**2 if i==0 else 0)+Rational(2,3)*V*g[i,i])).subs(sub)) for i in (0,1,4)]
print('sinh: residuals tt,xx,yy:',res, ' ty:',simplify(R(0,4)))
print('sinh: box phi:',simplify(diff(A**3*w**4*ph/w**2,t)))
