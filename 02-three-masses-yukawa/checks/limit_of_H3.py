# condition 5 phi'''^2 >= 3 phi'' phi''''  <=> (phi'')^(-2/3) convex in R ; phi=(1+a e^-u)/u, R=u^2
import sympy as sp
u,a,y=sp.symbols('u a y',positive=True)
D=lambda f: sp.diff(f,u)/(2*u)
f=(1+a*sp.exp(-u))/u; d=[f]
for k in range(4): d.append(sp.simplify(D(d[-1])))
P=[]
for k in range(5):
    c=sp.simplify(d[k]*u**(2*k+1)); one=sp.simplify(c.subs(a,0)); p=sp.expand(sp.simplify((c-one)/(a*sp.exp(-u)*one))); P.append((one,p)); print(k,one,p)
p2,p3,p4=P[2][1],P[3][1],P[4][1]
c2,c3,c4=P[2][0],P[3][0],P[4][0]
print('ratio 5c3^2,3c2c4:',5*c3**2,3*c2*c4)
# with y=a e^-u : F=5c3^2(1+y p3)^2-3c2c4(1+y p2)(1+y p4)
F=sp.expand((5*c3**2*(1+y*p3)**2-3*c2*c4*(1+y*p2)*(1+y*p4))/ (sp.Rational(45,64)))
print('F=',sp.collect(F,y))
A,B,C=[sp.factor(F.coeff(y,k)) for k in (2,1,0)]
print('A',A);print('B',B);print('C',C)
import numpy as np
from scipy.optimize import minimize_scalar
def ath(x):
    r=np.roots([float(A.subs(u,x)),float(B.subs(u,x)),float(C)]); r=[z.real for z in r if abs(z.imag)<1e-12 and z.real>0]
    return min(r)*np.exp(x) if r else np.inf
xs=np.linspace(.5,60,1200); v=[ath(x) for x in xs]; i=int(np.argmin(v)); 
o=minimize_scalar(ath,bounds=(xs[max(i-1,0)],xs[i+1]),method='bounded',options=dict(xatol=1e-12)); print('alpha1=',o.fun,'at x=',o.x)
# negative side: log-convexity e>=1, phi'<0, phi''>0, planar Laplacian>0, condition
def neg(expr,name):
    s=sp.lambdify((u,a),expr,'numpy'); X=np.exp(np.linspace(-8,4,4000)); 
    for al in np.arange(0,-1.0001,-.01):
        if not (s(X,al)>0).all(): print(name,'fails at alpha=',round(al,2),'x~',X[np.argmin(s(X,al))]); return
    print(name,'ok to -1')
neg(5*(d[3]*u**7)**2-3*(d[2]*u**5)*(d[4]*u**9),'cond'); neg((d[1]*u**3)*(d[3]*u**7)-(d[2]*u**5)**2,'logconvex'); neg(-d[1]*u**3,'phi1'); neg(d[2]*u**5,'phi2')
neg(sp.simplify(4*u**2*d[2]+4*d[1])*u**3,'lap')
