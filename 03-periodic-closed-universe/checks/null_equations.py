# check null equations against the 4d Ricci tensor
from sympy import *
u,v,th,ph=symbols('u v th ph')
r=Function('r')(u,v);w=Function('w')(u,v);f=Function('f')(u,v)
X=[u,v,th,ph];g=zeros(4);g[0,1]=g[1,0]=-exp(w)/2;g[2,2]=r**2;g[3,3]=r**2*sin(th)**2
gi=g.inv()
G=[[[sum(gi[a,d]*(diff(g[d,b],X[c])+diff(g[d,c],X[b])-diff(g[b,c],X[d])) for d in range(4))/2 for c in range(4)] for b in range(4)] for a in range(4)]
def Ric(b,c): return simplify(sum(diff(G[a][b][c],X[a])-diff(G[a][b][a],X[c])+sum(G[a][a][d]*G[d][b][c]-G[a][c][d]*G[d][b][a] for d in range(4)) for a in range(4)))
L=2;ph_=[diff(f,u),diff(f,v),0,0]
E={(b,c):simplify(Ric(b,c)-L*g[b,c]-2*ph_[b]*ph_[c]) for b,c in ((0,0),(0,1),(1,1),(2,2))}
ruv=-diff(r,u)*diff(r,v)/r-exp(w)/(4*r)+exp(w)*r/2
wuv=2*diff(r,u)*diff(r,v)/r**2+exp(w)/(2*r**2)-2*diff(f,u)*diff(f,v)
sub=lambda e:simplify(e.subs(diff(w,u,v),wuv).subs(diff(r,u,v),ruv))
print('22',sub(E[2,2]),' 01',sub(E[0,1]))
print('00',simplify(E[0,0]+2/r*(diff(r,u,2)-diff(w,u)*diff(r,u)+r*diff(f,u)**2)))
