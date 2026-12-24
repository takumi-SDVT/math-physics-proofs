"""Grassmann check of two constants used in the proof (the second belongs to an earlier, longer version):
(1) phi(Delta_X) = (n+1)! t_1...t_n ;  (2) psi(F) = 8(2(k-1)! + 4(k-2)!).
phi: M(a,b) -> a1 b2 + b1 a2.  Exterior algebra elements are dicts bitmask -> int."""
import itertools, math
def mul(f,g):
    r={}
    for a,x in f.items():
        for b,y in g.items():
            if a&b: continue
            s=sum(bin(a>>(i+1)).count('1') for i in range(b.bit_length()) if b>>i&1)
            r[a|b]=r.get(a|b,0)+(-1)**s*x*y
    return {k:v for k,v in r.items() if v}
def add(f,g,c=1):
    r=dict(f)
    for k,v in g.items(): r[k]=r.get(k,0)+c*v
    return {k:v for k,v in r.items() if v}
e=lambda i,s:{1<<(2*i+s):1}
M=lambda i,j:add(mul(e(i,0),e(j,1)),mul(e(j,0),e(i,1)))
def sgn(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def det(R,C):
    r={}
    for p in itertools.permutations(range(len(R))):
        t={0:sgn(p)}
        for i in range(len(R)): t=mul(t,M(R[i],C[p[i]]))
        r=add(r,t)
    return r
T=lambda idx:__import__('functools').reduce(mul,[mul(e(i,0),e(i,1)) for i in idx],{0:1})
for n in range(1,6):
    X=list(range(n)); d=det(X,X); t=T(X); k=next(iter(t))
    print('n',n,'det coefficient',d[k]//t[k],'(n+1)! =',math.factorial(n+1),'only top term:',len(d)==1)
for k in range(3,7):
    x,z,Y=0,1,list(range(2,k-1)); X=[x,z]+Y
    # F/8 = Mxx Mxz D(zY) + Mxx Mzz D(xY;zY); d/dM(x,z) hits the explicit Mxz and the corner entry of D(xY;zY)
    f=add(mul(M(x,x),det([z]+Y,[z]+Y)),mul(mul(M(x,x),M(z,z)),det(Y,Y) if Y else {0:1}))
    t=T(X); b=next(iter(t))
    print('k',k,'psi(F)',8*f[b]//t[b],'formula',8*(2*math.factorial(k-1)+4*math.factorial(k-2)))
