from sympy import *
t,y=symbols('t y',real=True); k,K=symbols('k kappa'); r,th,ps=symbols('r theta psi',positive=True)
n,a,b,f=[Function(s)(t,y) for s in 'nabf']
# metric with curvature kappa: use dr^2/(1-K r^2)+r^2 dOmega
X=[t,r,th,ps,y]; g=diag(-n**2,a**2/(1-K*r**2),a**2*r**2,a**2*r**2*sin(th)**2,b**2); gi=g.inv()
G=[[[sum(gi[i,d]*(diff(g[d,j],X[c])+diff(g[d,c],X[j])-diff(g[j,c],X[d])) for d in range(5))/2 for c in range(5)] for j in range(5)] for i in range(5)]
R=lambda j,c: sum(diff(G[i][j][c],X[i])-diff(G[i][j][i],X[c])+sum(G[i][i][d]*G[d][j][c]-G[i][c][d]*G[d][j][i] for d in range(5)) for i in range(5))
D=lambda F:diff(F,t)/n; l=lambda F:diff(F,y)/b
H=D(a)/a; be=D(b)/b; Xx=2*H+be; S=simplify(R(1,1)*gi[1,1]-R(0,0)*gi[0,0])   # = 6k (Dphi)^2 by the field equations
q=Rational(3,2)*be**2+S-2*K/a**2
print('U2:',simplify(D(Xx)*n-(n*(Xx*be/2-q)+l(a**3*l(n)-a**2*l(a)*n)/a**3)))
# B = int a^3 X b dy : integrand derivative minus total y-derivative
lhs=diff(a**3*Xx*b,t); rhs=b*a**3*n*(6*H*(Xx-H)-S)+2*K*a*n*b+diff(a**3*l(n)-a**2*l(a)*n,y)
print('B :',simplify(lhs-rhs))
gg=Function('g')(t,y); print('a^4 g\':',simplify((a**3*l(n)-a**2*l(a)*n).subs(n,a*gg).doit()-a**4*l(gg)))
