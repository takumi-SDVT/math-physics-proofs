"""returning_spherical_even_N.md: the formula for d_v(X_u/phi_u) in the Corollary of Section 2, formula (2.2a),
and the rotation number of the single trip N -> S and of the round trip (6.6), for a generic odd H_N."""
import sympy as sp, math
ru,rv,pu,pv,w,wu,wv,puu,pvv,r=sp.symbols('ru rv pu pv w wu wv puu pvv r')
ew=sp.exp(w);H=(ru*rv+ew/4)/r**2
ruv=-r*(H-ew/2);wuv=2*H-2*pu*pv;puv=-(ru*pv+rv*pu)/r;ruu=wu*ru-r*pu**2
rep={'ru':ru,'rv':rv}
# derivative in v of X_u/phi_u, with phi_uuv from d_u(phi_uv)
def du(f): return sp.diff(f,r)*ru+sp.diff(f,ru)*ruu+sp.diff(f,rv)*ruv+sp.diff(f,pu)*puu+sp.diff(f,pv)*puv+sp.diff(f,w)*wu
puuv=du(puv);Xu=puu/pu-wu;B=Xu/pu
dB=(puuv/pu-puu*puv/pu**2-wuv)/pu-Xu*puv/pu**2
lu,lv,chi=ru/pu,rv/pv,pu*pv*sp.exp(-w);L=lu+lv;t=-L/r;Q=(1/(4*r)-r/2)/chi
rhs=t**2+(-(-r-lu*B+lv**2/r-Q)/r+L*lu/r**2)-2*(lu*lv+1/(4*chi))/r**2+2-B*t
print('Corollary: d_v B / phi_v - formula =',sp.simplify(dB/pv-rhs))
m,n,ms,ns,a,b,d=sp.symbols('m n ms ns a b d') # A1'=a, A2'/r^2=b, d=r*^2/r^2
s=sp.solve([ms+ns-m-n-a,(n-m)+d*(ns-ms)-b],[m,n],dict=True)[0];Bq=ns-ms
print('(2.2a):',sp.simplify(s[m]-ns-((d-1)*Bq-a-b)/2),sp.simplify(s[n]-ms-(-(d-1)*Bq-a+b)/2))
# 6.6 numerically: rotation number of the one-way map and of the round trip, generic odd h
A=math.pi*math.sqrt(31)
for s0 in (.02,.04):
    HN=lambda x:x+s0*(math.sin(x))
    def inv(H,y):
        x=y
        for _ in range(60): x=y-(H(x)-x)
        return x
    HS=lambda x:HN(x-math.pi)+math.pi
    F=lambda t:HS(inv(HN,t)+A);G=lambda t:HN(inv(HS,t)+A)
    M=40000;t=0.3;
    for _ in range(M): t=F(t)
    rot=(t-.3)/M;t2=.3
    for _ in range(M//2): t2=G(F(t2))
    print('6.6 amplitude %g one way: (rot-A)/s^2=%.5f, formula %.5f ; round trip: rot-2A=%.1e'%(s0,(rot-A)/s0**2,-2/math.tan(A/2)*.5,(t2-.3)/(M//2)-2*A))
