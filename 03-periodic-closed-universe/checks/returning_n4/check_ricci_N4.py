"""(G2) tested without modes_N.py: the Ricci tensor is computed from the Christoffel symbols of the metric
-N^2dt^2+A^2dx^2+R^2dOmega^2, N=A R^2/(q sin^2 x), A=e^a, R=sin x e^b, tau=omega t, phi=t.  a_2, b_2, q_2 are read from second_order_N4_output.txt.
R_ab-2g_ab-2phi_a phi_b is expanded to second order at points with rational cos x, sin x, cos tau, sin tau; exact."""
import re,sys
from sympy import *
t,x,h,e,w,q2,al,C,c=symbols('t x h e w q2 al C c')
a=Function('a')(t,x);b=Function('b')(t,x);q=Symbol('q')
A=exp(a);R=sin(x)*exp(b);N=A*R**2/(q*sin(x)**2);X=[t,x,h,Symbol('p')]
g=diag(-N**2,A**2,R**2,R**2*sin(h)**2);gi=g.inv()
G=[[[sum(gi[i,l]*(diff(g[l,j],X[k])+diff(g[l,k],X[j])-diff(g[j,k],X[l])) for l in range(4))/2 for k in range(4)] for j in range(4)] for i in range(4)]
def ric(j,k): return sum(diff(G[i][j][k],X[i])-diff(G[i][j][i],X[k])+sum(G[i][i][l]*G[l][j][k]-G[i][k][l]*G[l][j][i] for l in range(4)) for i in range(4))
S=[simplify(ric(j,k)-2*g[j,k]-(2 if j==k==0 else 0)) for j,k in((0,0),(0,1),(1,1),(2,2))]
txt=open('second_order_N4_output.txt').read();z=lambda s:sympify(s,locals={'C':C,'c':c})
al_be=txt.split('al*be part:')[1];be2=txt.split('be^2 part:')[1]
pa,pb=z(al_be.split('a=')[1].split('\n')[0]),z(al_be.split('b=')[1].split('\n')[0])
qa,qb=z(be2.split('a=')[1].split('\n')[0]),z(be2.split('b=')[1].split('\n')[0]);Q2=z(be2.split('q2=')[1].split('\n')[0])
P7=c**6-Rational(3,4)*c**4+Rational(3,40)*c**2+Rational(1,320);A7=7*c**6-Rational(39,4)*c**4+Rational(129,40)*c**2-Rational(47,320)
al2=Rational(3,40);W1=Rational(21,32)                               # B=1
b1=al*c**3*C+P7*(2*C**2-1);a1=al*(4*c**3-3*c)*C+A7*(2*C**2-1)
fa=e*a1+e**2*(al*pa+qa);fb=e*b1+e**2*(al*pb+qb);sub={C:cos(w*t),c:cos(x)}
D=[(i,j) for i in range(3) for j in range(3-i)]
def test(W1,Q2,pts):
    worst=set()
    for cx,sx,ct,st in pts:
        val={}
        for F,f in((a,fa),(b,fb)):
            f=f.subs(sub)
            for i,j in D:
                d=diff(f,*([t]*i+[x]*j)) if i+j else f
                d=expand(d.subs({cos(w*t):ct,sin(w*t):st,cos(x):cx,sin(x):sx}))
                val[(F,i,j)]=d
        r=[]
        for s in S:
            m={}
            for (F,i,j) in sorted(val,key=lambda k:-k[1]-k[2]):
                if i+j: m[Derivative(F,*([(t,i)] if i else []),*([(x,j)] if j else []))]=val[(F,i,j)]
            v=s.subs(m).subs({a:val[(a,0,0)],b:val[(b,0,0)]}).subs({cos(x):cx,sin(x):sx,tan(x):sx/cx,sin(2*x):2*sx*cx,cos(2*x):cx**2-sx**2,sin(h):Rational(3,5)}).subs(q,1+e**2*Q2)
            assert not v.has(t) and not v.has(x),v.free_symbols
            for n in range(3):
                u=diff(v,e,n).subs(e,0);u=expand(expand(u).subs(w**2,11+e*W1)) if 0 else expand(u)
                r.append(u)
        # omega^2=11+e W1: collect powers of omega^2 and re-expand in e
        for k in range(4):
            o=[r[3*k+n]/factorial(n) for n in range(3)]
            o=[expand(y/w) if k==1 else y for y in o]
            tot=expand(sum(y*e**n for n,y in enumerate(o)).subs(w**4,(11+e*W1)**2).subs(w**2,11+e*W1))
            assert not tot.has(w)
            for n in range(3):
                u=expand(tot).coeff(e,n);u=rem(Poly(u,al),Poly(al**2-al2,al)).as_expr() if u.has(al) else u
                if simplify(u)!=0: worst.add((('tt','tx','xx','theta theta')[k],n))
    return worst
R5=Rational
pts=[(R5(3,5),R5(4,5),R5(5,13),R5(12,13)),(R5(-8,17),R5(15,17),R5(20,29),R5(-21,29)),(R5(7,25),R5(24,25),R5(-9,41),R5(40,41)),(R5(-12,37),R5(35,37),R5(-4,5),R5(3,5))]
print('points',len(pts),'; nonzero components (component, order):',test(W1,Q2,pts) or 'none')
print('control, W_1 changed by 1/1000:',sorted(test(W1+R5(1,1000),Q2,pts[:1])))
print('control, q_2 changed by 1/1000:',sorted(test(W1,Q2+R5(1,1000),pts[:1])))
