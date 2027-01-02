# Lemma 4 (iv): a solution of (14) moves geometric slices. Two checks.
# (A) For a general metric -n0^2dt^2+a^2dsigma_kappa^2+b0^2dy^2 and a unit normal N of any rapidity chi:
#     R^x_x - R(N-component) = 2kappa/a^2 - 2Hess(N,N) - Hess(e,e) - 3(e log a)^2 - K,  Hess = Hessian of log a in the (t,y)-metric,
#     K = its curvature (sign: Ric = K g).
# (B) With (A), (n')' + K n = beta(n beta) + d_s beta, where beta=X-2H, d_sX = n(X beta/2-q)+a^{-3}(a^4g')', d_sH = n Hess(N,N)+n' e(log a),
#     n = a g, n' = a g' + n e(log a), (n')' expanded along the slice. This is the compatibility of the equations (14).
from sympy import *
t,y,x,th,ph,chi=symbols('t y x theta phi chi'); k=symbols('kappa')
n0,a,b0=[Function(f)(t,y) for f in('n0','a','b0')]
c=[t,x,th,ph,y]
g=diag(-n0**2,a**2/(1-k*x**2),a**2*x**2,a**2*x**2*sin(th)**2,b0**2); gi=g.inv()
def chris(g,gi,c):
    m=len(c)
    return [[[sum(gi[i,l]*(diff(g[l,j],c[p])+diff(g[l,p],c[j])-diff(g[j,p],c[l])) for l in range(m))/2 for p in range(m)] for j in range(m)] for i in range(m)]
def ric(G,c,j,p):
    m=len(c)
    return sum(diff(G[i][j][p],c[i])-diff(G[i][j][i],c[p])+sum(G[i][i][l]*G[l][j][p]-G[i][p][l]*G[l][j][i] for l in range(m)) for i in range(m))
G=chris(g,gi,c)
N=[cosh(chi)/n0,0,0,0,sinh(chi)/b0]; e2=[sinh(chi)/n0,cosh(chi)/b0]; N2=[N[0],N[4]]
RNN=sum(ric(G,c,i,j)*N[i]*N[j] for i in(0,4) for j in(0,4))   # R_{AB}N^AN^B = -(mixed component)
Rxx=gi[1,1]*ric(G,c,1,1)
h=diag(-n0**2,b0**2); hi=h.inv(); c2=[t,y]; G2=chris(h,hi,c2)
L=log(a)
He=Matrix(2,2,lambda i,j: diff(L,c2[i],c2[j])-sum(G2[l][i][j]*diff(L,c2[l]) for l in range(2)))
HN=sum(He[i,j]*N2[i]*N2[j] for i in range(2) for j in range(2)); Hee=sum(He[i,j]*e2[i]*e2[j] for i in range(2) for j in range(2))
eL=sum(e2[i]*diff(L,c2[i]) for i in range(2))
K=sum(hi[i,i]*ric(G2,c2,i,i) for i in range(2))/2
d=Rxx+RNN-(2*k/a**2-2*HN-Hee-3*eL**2-K)
C,Sh=symbols('C Sh')
d=expand(expand(d.doit()).subs({cosh(chi):C,sinh(chi):Sh}))
d=expand(d.subs(C**2,1+Sh**2)); print('(A) residual:',expand(simplify(together(d)).subs(C**2,1+Sh**2)) if d!=0 else 0)
be,H,hn,he,l,KK,gg,g1,g2,A=symbols('beta H HessNN Hessee l K g g1 g2 a')  # l = e(log a), g1=g', g2=g''
n=A*gg; n1=A*g1+n*l; X=2*H+be
S=2*k/A**2-2*hn-he-3*l**2-KK              # = 6k|N phi|^2 by (2) and (A)
q=Rational(3,2)*be**2+S-2*k/A**2
dX=n*(X*be/2-q)+A*g2+4*A*l*g1             # a^{-3}(a^4 g')' with a'=a l
dH=n*hn+n1*l
dn1=A*l*g1+A*g2+n1*l+n*(he+be*H)          # derivative of n' along e, with the connection equal to beta on e
print('(B) residual:',expand(dn1+KK*n-(n*be**2+dX-2*dH)))
