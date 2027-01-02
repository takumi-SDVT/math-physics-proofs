# Part 2, Step 1: the decomposition of the Ricci tensor for -n^2dt^2+a^2dx^2+b^2dy^2, and the algebra that gives (12) and (13). All lines should be 0.
from sympy import *
t,y,k=symbols('t y k',positive=True); x1,x2,x3=symbols('x1:4'); X=[t,x1,x2,x3,y]
def ricci(g,X):
    gi=g.inv(); n=len(X)
    G=[[[sum(gi[a,d]*(diff(g[d,b],X[c])+diff(g[d,c],X[b])-diff(g[b,c],X[d])) for d in range(n))/2 for c in range(n)] for b in range(n)] for a in range(n)]
    return lambda b,c: sum(diff(G[a][b][c],X[a])-diff(G[a][b][a],X[c])+sum(G[a][a][d]*G[d][b][c]-G[a][c][d]*G[d][b][a] for d in range(n)) for a in range(n)), gi, G
n,a,b=[Function(s)(t,y) for s in 'nab']
g=diag(-n**2,a**2,a**2,a**2,b**2); R,gi,_=ricci(g,X)
h=diag(-n**2,a**2,a**2,a**2); R4,hi,G4=ricci(h,X[:4])
dl=lambda f: diff(f,y)/b
K=[dl(n)/n]+[dl(a)/a]*3; tr=sum(K)
DDN=lambda m:(diff(b,X[m],2)-sum(G4[l][m][m]*diff(b,X[l]) for l in range(4)))*hi[m,m]/b
for m in (0,1):
  print('mixed',m,simplify(R(m,m)*gi[m,m]-(R4(m,m)*hi[m,m]-dl(K[m])-tr*K[m]-DDN(m))))
box=sum(DDN(m) for m in range(4))
print('nn',simplify(R(4,4)/b**2-(-dl(tr)-sum(q*q for q in K)-box)))
R4s=sum(R4(m,m)*hi[m,m] for m in range(4))
R5=sum(R(m,m)*gi[m,m] for m in range(5))
print('Gnn',simplify(2*(R(4,4)/b**2-R5/2)-(tr**2-sum(q*q for q in K)-R4s)))
# algebra for u'
up,u,p2,V,df,r,s,bx=symbols('up u p2 V df r s bx')  # df=|dphi|_h^2, r=R4, s=tr sigma^2, bx=boxN/N
e1=r+4*k*up-16*k**2*u**2-bx-6*k*(df+Rational(8,3)*V)
e2=12*k**2*u**2-s-r-12*k*(p2/2-df/2-V)
sol=solve([e1,e2],[up,V],dict=True)[0]
print(simplify(sol[up]-(2*p2+s/(3*k)+r/(12*k)+bx/(4*k)-df/2)))
E0=p2/2-sol[V]-k*u**2
print(simplify(E0-(df/2-(s+r)/(12*k))))
