"""Checks for strip_theorem.md and for Lemma 0 of divergence_theorem.md. 1: linear algebra used in Lemma 0; 2: degrees and Fourier coefficients for orders 1..NM (exact);
3: Proposition B (formal solution and the integral)."""
import sympy as sp, sys, io, contextlib, os
y,z=sp.symbols('y z'); b=sp.Function('b')(y); g=sp.Function('g')(y); btt=sp.Symbol('btt'); e=sp.Symbol('e')
z=1-y; a=b-2*z*b.diff(y)+g
L=4*y*z*b.diff(y,2)-(2+8*y)*b.diff(y)+4*b
# E3*2R, linearised at a=b=0, q=1 (b_t^2 and a_t b_t are quadratic)
def E3(a,b,btt):
    k=1-2*z*b.diff(y); m=1-y*sp.exp(2*b-2*a)*k**2-sp.Rational(2,3)*z*sp.exp(2*b)
    return 2*z*sp.exp(-2*a-2*b)*btt+4*y*z*sp.exp(2*b-2*a)*k*(a.diff(y)+2*b.diff(y))+m+z*sp.exp(-2*a-2*b)-sp.Rational(4,3)*z*sp.exp(2*b)
lin=sp.diff(E3(e*a,e*b,e*btt),e).subs(e,0).doit()
print('1. E3 with a=b-2zb_y+g gives 2z(b_tt-Lb)+4yz g_y+2yg-2zg:',sp.simplify(sp.expand(lin-(2*z*(btt-L)+4*y*z*g.diff(y)+2*y*g-2*z*g)))==0,' zero order:',sp.simplify(E3(0*b,0*b,0))==0)
d=sp.symbols('d',integer=True,positive=True)
print('   (2y-1)P-2yzP\' on y^d: leading coefficient',[sp.Poly((2*y-1)*y**k-2*y*z*sp.diff(y**k,y),y).LC() for k in range(1,5)],'= 2(d+1)')
NM=int(sys.argv[1]) if len(sys.argv)>1 else 7
sys.argv=['x',str(NM)]
here=os.path.dirname(os.path.abspath(__file__)); src=open(os.path.join(here,'formal_series.py')).read(); src=src[:src.index('W2=W[2] if')]
ns={}
with contextlib.redirect_stdout(io.StringIO()): exec(src,ns)
from math import comb
from fractions import Fraction as Fr
ok=True
for n in range(1,NM+1):
    p=ns['b'][n]; T={m:Fr(int(c.numerator),int(c.denominator)) for m,c in p.terms()}
    ok&=all(i<=n and j<=n for i,j in T)
    for N in range(n,n+2):   # coefficient of e^{iN tau} e^{2iNx} in C^i y^j is 2^-i binom(i,(i-N)/2) 4^-j binom(2j,j-N)
        f=sum(c*Fr(comb(i,(i-N)//2),2**i)*Fr(comb(2*j,j-N),4**j) for (i,j),c in T.items() if i>=N and (i-N)%2==0 and j>=N)
        ok&=(f==(T.get((n,n),Fr(0))/8**n if N==n else 0))
print('2. orders 1..%d: degrees <= n; Fourier coefficient (n,2n) of b_n is [b_n]/8^n, (n+1,2n+2) is 0:'%NM,ok)
xi,ep=sp.symbols('xi epsilon'); Y=[sp.I*sp.cos(2*xi)]
for n in range(1,5): Y.append(sp.expand(-2*sp.I*sp.cos(2*xi)*sp.diff(Y[-1],xi)))
res=2*ep*sp.cos(2*xi)*sum(ep**n*sp.diff(v,xi) for n,v in enumerate(Y))-sp.I*sum(ep**n*v for n,v in enumerate(Y))-sp.cos(2*xi)
print('3. formal solution of (M) to order 4:',all(sp.simplify(sp.expand(res).coeff(ep,n))==0 for n in range(5)))
import mpmath as mp
for E in (.3,.1,.05): print('   eps=%.2f integral/closed form:'%E,mp.nstr(mp.quad(lambda s:mp.cos(s/(2*E))*mp.sech(2*s)/(2*E),mp.linspace(-15,15,61))/(mp.pi/(4*E)*mp.sech(mp.pi/(8*E))),12))
