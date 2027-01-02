# Remark 4: the exact solution of Leeper, Koyama, Maartens (arXiv:hep-th/0508145), kappa=1, sigma_0=1, Delta=-9/4, delta=1/4.
# Ricci tensor against the sources at one point; both junction conditions and their (14) at three positions of the second brane.
# The junction columns have the sign of the normal direction +z; the first position is the first brane (sigma_0 = 1).
from sympy import *
t,y=symbols('t y'); x1,x2,x3=symbols('x1:4'); X=[t,x1,x2,x3,y]
def ricci(g):
    gi=g.inv(); n=5
    G=[[[sum(gi[a,d]*(diff(g[d,b],X[c])+diff(g[d,c],X[b])-diff(g[b,c],X[d])) for d in range(n))/2 for c in range(n)] for b in range(n)] for a in range(n)]
    return lambda b,c: sum(diff(G[a][b][c],X[a])-diff(G[a][b][a],X[c])+sum(G[a][a][d]*G[d][b][c]-G[a][c][d]*G[d][b][a] for d in range(n)) for a in range(n)), gi
# LKM: check with Delta=-9/4, delta=1/4, sigma0=1, kappa=1
D=Rational(-9,4); de=Rational(1,4); b=sqrt((D+Rational(8,3))/4); H=Rational(1,12)
H0=-(3*D+8)/(3*(D+2))*H; Hz=sqrt(Rational(1,8))*sinh(H*y)
W=2/(3*(D+2))*log(Hz); al=2/(3*D+8)*log(H0*t)
Xi=2*sqrt(2)/(D+2)*b*log(Hz); ph=log(H0*t)/(sqrt(2)*b); Ph=ph+Xi
for bb in [1]:
  g=diag(-exp(2*W),exp(2*W+2*al),exp(2*W+2*al),exp(2*W+2*al),exp(2*W+2*sqrt(2)*b*ph))
  R,gi=ricci(g); La=(D/8+de)*exp(-2*sqrt(2)*b*Ph)
  pt={t:1.7,y:31.3}
  for (i,j) in [(0,0),(1,1),(4,4),(0,4)]:
    l=N(R(i,j).subs(pt)); r=N((diff(Ph,X[i])*diff(Ph,X[j])+Rational(2,3)*La*g[i,j]).subs(pt)); print(i,j,l,r)
  # junctions: W' e^{-W}/(H0 t) =? sigma*...: lambda=sqrt2*s*exp(-sqrt2 b Phi)
  lam=exp(-sqrt(2)*b*Ph)*sqrt(2); nn=1/sqrt(g[4,4])
  for z in [N(12*asinh(2*sqrt(2))),29.7343,35.0]:
    print(z, N((diff(W,y)*nn*6/lam).subs({t:1.7,y:z})), 'scalar', N((diff(Ph,y)*nn/(-sqrt(2)*b*lam)*2).subs({t:1.7,y:z})),'(14)',N(-2*sqrt(2)*sqrt(Rational(1,8))*sqrt(Rational(1,9))*cosh(z/12)))
