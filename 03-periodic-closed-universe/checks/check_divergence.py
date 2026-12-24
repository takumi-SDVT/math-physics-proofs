"""Checks for divergence_theorem.md (exact, sympy).
 1. leading part of E1, E2, E3 under b=-u(w), a=-v(w), w=zeta*Y, y=-Y, Y->infinity;   2. elimination down to the scalar equation;
 3. the numbers u_n from the scalar equation = highest coefficients of the full series (formal_series.py, orders 1 to 9);  4. c_k >= k!/2."""
import sympy as sp, sys, io, contextlib, math, os
from fractions import Fraction as Fr
Y,w,p,r,thp,T,V=sp.symbols('Y w p r thp T V'); q=sp.Rational
# E1,E2,E3 as in formal_series.py, written with the logarithmic derivatives that survive.  D=zeta d/dzeta; d/dtau -> iD; omega=2, q=1.
# On functions of w: D=theta, y d/dy=theta.  b_y = theta(b)/y = p/Y, a_y=r/Y (b=-u, a=-v, y=-Y, p=theta u, r=theta v).
z=1+Y; y=-Y; ssp=sp.Symbol('thp')          # theta p
b_y=p/Y; a_y=r/Y; Db=-p; Da=-r; D2b=-thp; Db_y=thp/Y     # D(b_y)=theta(p)/Y
U=sp.Symbol('U',positive=True)              # e^{2u}, U^2=T ; V=e^{2v}
be,G,Ni=1/U,V,U**2*V                        # e^{2b}, e^{-2a}, e^{-2a-4b}
k=1-2*z*b_y; ny=a_y+2*b_y
E1=k*(Db-Da)-2*z*Db_y+2*z*Db*ny             # common factor i removed
bt2,btat,btt=-4*Db**2,-4*Db*Da,-4*D2b       # (d/dt)=2 i D
mh=1+z*be*Ni*bt2-y*be*G*k**2-q(2,3)*z*be
E3=2*z*be*Ni*(btt-bt2-btat)+4*y*z*be*G*k*ny+mh+z*be*Ni-q(4,3)*z*be
# mh_y : total derivative of mh along y at fixed zeta: d/dy = -d/dY, acting on explicit Y and, through theta/Y, on u,v,p,r
def dY(e): return sp.diff(e,Y)+(sp.diff(e,U)*2*p*U+sp.diff(e,V)*2*r*V+sp.diff(e,p)*thp)/Y
E2=k*mh+2*z*dY(mh)-z*be*Ni*k
lead=lambda e,d:sp.factor(sp.limit(sp.expand(sp.together(e)/Y**d),Y,sp.oo))
L1,L2,L3=lead(E1,0),lead(E2,1),lead(E3,1)
e1=r*(1-4*p)-p-2*thp-2*p**2
print('1. E1 ->',sp.factor(L1),'  equals the stated form:',sp.expand(L1-e1)==0)
sb=lambda e:sp.numer(sp.together(sp.factor(sp.together(e.subs(thp,(r*(1-4*p)-p-2*p**2)/2)))))
A2=sp.cancel(sb(L2)/(2*p-1)); A3=sb(L3)
if sp.expand(A2+A3).coeff(V,0)==0: A3=-A3
dif=sp.factor(A3-A2); st=2*p*(1+U**2)+2*r*(1-U**2)+1-U**2
print('   (E3)-(E2) after E1:',dif,'  multiple of 2p(1+T)+2r(1-T)+(1-T), T=U^2:',sp.cancel(dif/st).free_symbols<={V,U})
dl=w; rr=(p*(2+dl)-dl/2)/dl
print('2. scalar equation delta*theta(p)=p(1-4p)-delta(1-4p+12p^2)/4:',sp.simplify(dl*(rr*(1-4*p)-p-2*p**2)/2-(p*(1-4*p)-dl*(1-4*p+12*p**2)/4))==0)
# 3. series.  u from  theta(delta)=P(1+delta), delta=e^{4u}-1, P=4 theta u, delta theta P=(P-delta)(1-P)-3/4 delta P^2, delta=16 w+...
N=int(sys.argv[1]) if len(sys.argv)>1 else 40
c=[Fr(0),Fr(1)]
def co(f,g,n): return sum((f[i]*g[n-i] for i in range(n+1) if i<len(f) and n-i<len(g)),Fr(0))
for n in range(2,N+1):     # P = delta + delta(1+delta)P P' + (3/4) delta P^2 + P(P-delta)
    dc=[i*c[i] for i in range(1,len(c))]; PP=[co(c,dc,m) for m in range(n)]; P2=[co(c,c,m) for m in range(n)]; pd=[Fr(0),Fr(0)]+c[2:]
    c.append(PP[n-1]+(PP[n-2] if n>1 else 0)+Fr(3,4)*P2[n-1]+co(c,pd,n))
print('4. c_k =',[str(x) for x in c[1:8]],' c_k>=k!/2 for k<=%d:'%N,all(2*c[j]>=math.factorial(j) for j in range(1,N+1)))
M=10; dlt=[Fr(0),Fr(16)]   # solve theta(delta)=(1+delta)P(delta)
def comp(d,n):   # coefficient of w^n of P(d)
    pw=[Fr(1)]+[Fr(0)]*n; tot=Fr(0)
    for j in range(1,n+1): pw=[co(pw,d,m) for m in range(n+1)]; tot+=c[j]*pw[n]
    return tot
def Pser(d,n): return [Fr(0)]+[comp(d+[Fr(0)]*(n+1-len(d)),m) for m in range(1,n+1)]
for n in range(2,M):
    d=dlt+[Fr(0)]; P=Pser(d,n); rhs=P[n]+co(d,P,n)      # n d_n = d_n + rhs(without d_n)
    dlt.append(rhs/(n-1))
P=Pser(dlt,M-1); u=[P[n]/(4*n) for n in range(1,M)]
sys.argv=['x','9']
with contextlib.redirect_stdout(io.StringIO()):
    src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'formal_series.py')).read(); g={'__name__':'fs'}; exec(src,g)
b=g['b']; full=[Fr(int(b[n].get((n,n),0).numerator),int(b[n].get((n,n),0).denominator))*(-1)**(n+1) for n in range(1,10)]
print('3. u_n from the scalar equation:',[str(x) for x in u]); print('   from the full series        :',[str(x) for x in full],' equal:',u==full)
