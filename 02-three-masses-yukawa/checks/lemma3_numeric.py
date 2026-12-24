# Direct numerical test of the kappa''/kappa formula and of Lemma 3 with Yukawa sources (closed-form derivatives)
from mpmath import *
import random,sys
mp.dps=32; random.seed(int(sys.argv[1]))
def D(par,R):
    m,al,mu=par; u=mu*sqrt(R); y=al*exp(-u)
    Ps=[1,1+u,1+u+u**2/3,1+u+2*u**2/5+u**3/15,1+u+3*u**2/7+2*u**3/21+u**4/105]
    c=[1,-mpf(1)/2,mpf(3)/4,-mpf(15)/8,mpf(105)/16]
    return [m*c[k]*R**(-mpf(1)/2-k)*(1+y*Ps[k]) for k in range(5)]
# check the closed forms once
print('deriv check',[nstr(diff(lambda R:D((2,7,mpf('.6')),R)[0],mpf('1.7'),k)/D((2,7,mpf('.6')),mpf('1.7'))[k]-1,3) for k in range(5)])
def bis(F,a,b):
    for _ in range(105):
        c=(a+b)/2
        if F(c)>0: a=c
        else: b=c
    return (a+b)/2
bad=0; tight=inf
for tr in range(8):
    N=random.choice([2,3,4]); al=[random.choice([-0.9,0.5,30,1000,3175]) for _ in range(N)]
    f=[(mpf(random.uniform(.2,3)),mpf(a),mpf(random.uniform(.3,3))) for a in al]
    def nor(x): S=sum(x); return [q/S for q in x]
    l0=nor([mpf(random.random()) for _ in range(N)]); l1=nor([mpf(random.random()) for _ in range(N)]); d=[b-a for a,b in zip(l0,l1)]
    R=lambda i,w: exp(bis(lambda x:-D(f[i],exp(x))[1]-w,mpf(-40),mpf(40)))
    s0=mpf(10)**random.uniform(-3,2); t0=mpf('0.5')
    V=lambda s,t: sum(D(f[i],R(i,s*(l0[i]+t*d[i])))[0] for i in range(N))
    v=V(s0,t0)
    def kap(t):
        s=s0
        for _ in range(5): # Newton: dV/ds = s*sum a_i lam_i^2
            lam=[l0[i]+t*d[i] for i in range(N)]; ds=[D(f[i],R(i,s*lam[i])) for i in range(N)]; a=[1/q[2] for q in ds]
            s-= (sum(q[0] for q in ds)-v)/(s*sum(a[i]*lam[i]**2 for i in range(N)))
        ds=[D(f[i],R(i,s*lam[i])) for i in range(N)]; a=[1/q[2] for q in ds]
        c=sum(a[i]*lam[i]*d[i] for i in range(N))/sum(a[i]*lam[i]**2 for i in range(N))
        return s*sum(a[i]*(d[i]-c*lam[i])**2 for i in range(N)),lam,a,c,ds
    h=mpf('1e-5'); k0,lam,ai,c,ds=kap(t0); num=(kap(t0+h)[0]+kap(t0-h)[0]-2*k0)/h**2/k0
    e=[q[1]*q[3]/q[2]**2 for q in ds]; ep=[q[1]*(q[3]/q[2]+q[1]*q[4]/q[2]**2-2*q[1]*q[3]**2/q[2]**3)/q[2] for q in ds]
    P=sum(ai[i]*lam[i]**2 for i in range(N)); p=[ai[i]*lam[i]**2/P for i in range(N)]; z=[d[i]/lam[i]-c for i in range(N)]
    Ex=lambda g:sum(p[i]*g(i) for i in range(N)); Z=Ex(lambda i:z[i]**2);E1=Ex(lambda i:e[i]*z[i]**2);T=Ex(lambda i:e[i]*z[i]**3)/Z
    th=12*c*c+8*c*T+Ex(lambda i:(e[i]**2+e[i]-ep[i])*z[i]**4)/Z+6*E1-3*Z-3*E1**2/Z
    B=E1/Z; bd=Z/3*(3-B)*(5*B-3); good=abs(num/th-1)<1e-6 and th>=bd>0; bad+=not good; tight=min(tight,th/bd)
    if tr<6 or not good: print(N,al,nstr(num,10),nstr(th,10),'bound',nstr(bd,6),good,flush=True)
print('cases 8, bad',bad,'min ratio value/bound',nstr(tight,5))
