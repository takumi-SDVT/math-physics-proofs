# (1) finite-difference check of h_v''=-kappa and the formula for kappa''/kappa ; (2) check of the lower bound; phi: Yukawa, different alpha_i, mu_i, m_i
import mpmath as mp, random
mp.mp.dps=40
random.seed(5)
class K:
    def __init__(s,m,al,mu): s.m,s.al,s.mu=m,al,mu
    def ph(s,R): u=mp.sqrt(R); return s.m*(1+s.al*mp.exp(-s.mu*u))/u
    def ds(s,R):   # derivatives 0..4 in R by closed forms
        u=mp.sqrt(R)*s.mu; y=s.al*mp.exp(-u); c=s.m*s.mu
        P=[1,u+1,u**2/3+u+1,u**3/15+2*u**2/5+u+1,u**4/105+2*u**3/21+3*u**2/7+u+1]
        C=[1,-mp.mpf(1)/2,mp.mpf(3)/4,-mp.mpf(15)/8,mp.mpf(105)/16]
        return [c*C[k]*(1+y*P[k])/u**(2*k+1)*s.mu**(2*k) for k in range(5)]
    def Rof(s,w):  # -phi'(R)=w, bisection in log R
        lo,hi=mp.mpf(-60),mp.mpf(60)
        for _ in range(20):
            mid=(lo+hi)/2
            if -s.ds(mp.e**mid)[1]>w: lo=mid
            else: hi=mid
        x=(lo+hi)/2
        for _ in range(60):
            d=s.ds(mp.e**x); st=(-d[1]-w)/(d[2]*mp.e**x); x+=st
            if abs(st)<mp.mpf(10)**-36: break
        return mp.e**x
def h(ks,lam,v):
    lo,hi=mp.mpf(-60),mp.mpf(60)
    V=lambda ls: sum(k.ds(k.Rof(mp.e**ls*l))[0] for k,l in zip(ks,lam))
    for _ in range(25):
        mid=(lo+hi)/2
        if V(mid)<v: lo=mid
        else: hi=mid
    x=mp.findroot(lambda z:V(z)-v,((lo+hi)/2,(lo+hi)/2+mp.mpf(10)**-6),tol=mp.mpf(10)**-60)
    s=mp.e**x; Rs=[k.Rof(s*l) for k,l in zip(ks,lam)]
    return sum(l*R for l,R in zip(lam,Rs)),s,Rs   # (G-v)/s = sum lam_i R_i
def kap(ks,lam,de,v):
    _,s,Rs=h(ks,lam,v); D=[k.ds(R) for k,R in zip(ks,Rs)]
    a=[1/d[2] for d in D]; e=[d[1]*d[3]/d[2]**2 for d in D]
    ep=[d[1]/d[2]*(d[3]/d[2]+d[1]*d[4]/d[2]**2-2*d[1]*d[3]**2/d[2]**3) for d in D]
    P=sum(x*l*l for x,l in zip(a,lam)); c=sum(x*l*q for x,l,q in zip(a,lam,de))/P
    z=[q/l-c for q,l in zip(de,lam)]; p=[x*l*l/P for x,l in zip(a,lam)]
    V=sum(x*y*y for x,y in zip(p,z)); k=s*P*V
    E1=sum(x*f*y*y for x,f,y in zip(p,e,z)); T=sum(x*f*y**3 for x,f,y in zip(p,e,z))/V
    X=12*c*c+8*c*T+sum(x*(f*f+f-g)*y**4 for x,f,g,y in zip(p,e,ep,z))/V+6*E1-3*V-3*E1**2/V
    B=E1/V; low=sum(x*(f-f*f/3-g)*y**4 for x,f,g,y in zip(p,e,ep,z))/V+V/3*(3-B)*(5*B-3)
    return k,X,low
for tr in range(6):
    N=random.choice([2,3,4])
    ks=[K(mp.mpf(random.uniform(.2,5)),mp.mpf(random.choice([-.8,0,3,500,3000])),mp.mpf(random.uniform(.3,20))) for _ in range(N)]
    r=lambda: [mp.mpf(random.uniform(.05,1)) for _ in range(N)]
    n=lambda q:[x/sum(q) for x in q]
    A,Bv=n(r()),n(r()); de=[y-x for x,y in zip(A,Bv)]; at=lambda t:[x+t*q for x,q in zip(A,de)]
    v=mp.mpf(random.uniform(.5,30)); t=mp.mpf('.4'); H=mp.mpf(10)**-6
    h2=(h(ks,at(t+H),v)[0]-2*h(ks,at(t),v)[0]+h(ks,at(t-H),v)[0])/H**2
    k,X,low=kap(ks,at(t),de,v); k2=(kap(ks,at(t+H),de,v)[0]-2*k+kap(ks,at(t-H),de,v)[0])/H**2
    kv=kap(ks,at(t),de,v*mp.mpf('1.01'))[0]
    print(N,'h2+k rel',mp.nstr((h2+k)/k,3),' k2/k-X rel',mp.nstr((k2/k-X)/X,3),' X>=low',X>=low,low>0,' kappa dec in v',kv<k)
