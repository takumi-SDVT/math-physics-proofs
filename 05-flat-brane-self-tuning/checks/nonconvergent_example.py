# A good solution whose scalars do not converge: W = 2 - phi, with phi from Haraux-Jendoubi, arXiv:1502.06841, Theorem 9.1.1
from sympy import *
r,th,k,K=symbols('r theta k K',positive=True)   # k: the constant k = kappa^2/6; the integer n of the paper is checked for 1 and 2
for n in (1,2):
    g=(1-r**2)**(-n)
    D=4*n**2*r**4+(1-r**2)**(2*n+2)
    f=exp(-g)*(1-4*n**2*r**4/D*sin(th-g))
    # polar form of u' = -grad f: r' = -f_r, th' = -f_th/r^2. Is theta = g(r) invariant?
    rd=-diff(f,r).subs(th,g); td=(-diff(f,th)/r**2).subs(th,g)
    print('n=%d  change of theta-g(r) ='%n, simplify(td-diff(g,r)*rd), '  r\'>0:', simplify(rd*exp(g)))
# The solution built from W satisfies (1), (2) (any W of two variables)
x,y=symbols('x y'); W=Function('W')(x,y); q=(x,y)
p=[diff(W,a)/2 for a in q]
V=(diff(W,x)**2+diff(W,y)**2)/8-K*W**2
print('energy', simplify((p[0]**2+p[1]**2)/2-V-K*W**2))
print('p eq', [simplify(sum(diff(p[i],q[j])*p[j] for j in (0,1))-4*K*W*p[i]-diff(V,q[i])) for i in (0,1)])
print('u eq', simplify(sum(diff(W,q[j])*p[j] for j in (0,1))-2*(p[0]**2+p[1]**2)))
