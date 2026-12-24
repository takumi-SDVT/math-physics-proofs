# S_ab = G_ab + 2 g_ab - 2 T_ab for ds^2=-N^2dt^2+A^2dx^2+R^2 dOmega, phi=t. Relations to E1,E2,E3, and the divergence identities.
import sympy as sp
t,x,th,ph=X=sp.symbols('t x theta varphi')
N,A,R=[sp.Function(n)(t,x) for n in 'NAR']
g=sp.diag(-N**2,A**2,R**2,R**2*sp.sin(th)**2); gi=g.inv(); d=sp.diff; r4=range(4)
G=[[[sum(gi[a,e]*(d(g[e,b],X[c])+d(g[e,c],X[b])-d(g[b,c],X[e])) for e in r4)/2 for c in r4] for b in r4] for a in r4]
Ric=sp.Matrix(4,4,lambda b,c: sum(d(G[a][b][c],X[a])-d(G[a][b][a],X[c])+sum(G[a][a][e]*G[e][b][c]-G[a][c][e]*G[e][b][a] for e in r4) for a in r4))
Rs=sum(gi[a,a]*Ric[a,a] for a in r4)
dphi=[1,0,0,0]; T=sp.Matrix(4,4,lambda a,b: dphi[a]*dphi[b]-g[a,b]*gi[0,0]/2)
S=(Ric-Rs*g/2+2*g-2*T).applyfunc(sp.simplify)
q=sp.Rational; Rt,Rx=d(R,t),d(R,x); M=R*(1+Rt**2/N**2-Rx**2/A**2-q(2,3)*R**2)
E1=d(R,t,x)-Rt*d(N,x)/N-Rx*d(A,t)/A
E3=d(Rt/N,t)/N-Rx*d(N,x)/(A**2*N)+M/(2*R**2)+R/(2*N**2)-q(2,3)*R
E2=d(M,x)-R**2*Rx/N**2
print('off-diagonal zero:',all(S[a,b]==0 for a in r4 for b in r4 if a!=b and {a,b}!={0,1}))
print('S_tx=-(2/R)E1:',sp.simplify(S[0,1]+2*E1/R)==0)
print('S_xx=-(2A^2/R)E3:',sp.simplify(S[1,1]+2*A**2*E3/R)==0)
print('R^2R_x S_tt=N^2 E2 + (multiple of E1):',sp.simplify(R**2*Rx*S[0,0]/N**2-E2+2*R*Rt*E1/N**2)==0)
print('S_phph=sin^2 S_thth:',sp.simplify(S[3,3]-sp.sin(th)**2*S[2,2])==0)
# divergence of a tensor with only angular part s*(R^2 dOmega)/R^2
f=sp.Function('f')(t,x); U=sp.diag(0,0,f,f*sp.sin(th)**2)
div=[sp.simplify(sum(gi[a,a]*(d(U[a,b],X[a])-sum(G[e][a][a]*U[e,b]+G[e][a][b]*U[a,e] for e in r4)) for a in r4)) for b in r4]
print('div:',div)
