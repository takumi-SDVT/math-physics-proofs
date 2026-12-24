"""Exact check of the key identities for every simple Lie algebra tested:
for e, f in the minimal nilpotent orbit, w=[e,f], [e,[e,f]] = c e, [f,[f,e]] = c f:
 I1 = {e, e f w}         = e w^2 + c e^2 f
 I2 = {e, I1}            = 3 c e^2 w
 I3 = {f, e^2 w}         = -2 e w^2 - c e^2 f
 2 I1 + I3               = c e^2 f
S(g) is realised as commuting polynomials in matrix entries of a sum over a basis: each element x of g is the linear
form x, and {x,y}=[x,y].  We check on linear forms evaluated at random points of g* (mod a prime)."""
import numpy as np, sys, random
sys.argv=['x','A','1','2']; src=open('check_theorem1_small_cases.py').read(); src=src[:src.index('import sys\ntest(')]
exec(src)
rnd=random.Random(1)
def run(t,n):
    d,w,br,top,r=algebra(t,n)
    def B(x,y):
        z=[0]*d
        for i in range(d):
            if x[i]:
                for j in range(d):
                    if y[j]:
                        for k,c in br.get((i,j),()): z[k]=(z[k]+x[i]*y[j]*c)%p
        return z
    def ad_exp(i,s,x):                 # exp(s ad x_i) x for a root vector x_i (nilpotent)
        out=list(x); term=list(x); m=1
        while True:
            term=[a*s*pow(m,p-2,p)%p for a in B([int(k==i) for k in range(d)],term)]
            if not any(term): return out
            out=[(a+b)%p for a,b in zip(out,term)]; m+=1
    def orb():
        x=[int(k==top) for k in range(d)]
        for i in range(d):
            if any(w[i]): x=ad_exp(i,rnd.randrange(1,p),x)
        return x
    ok=True; cs=0; rows=[]
    e=orb()
    for _ in range(3*d):
        f=orb(); W=B(e,f); eW=B(e,W); fE=B(f,B(f,e))
        k=next(i for i in range(d) if e[i]); c=eW[k]*pow(e[k],p-2,p)%p
        ok&=eW==[c*a%p for a in e] and fE==[c*a%p for a in f]
        xi=[rnd.randrange(p) for _ in range(d)]; E=lambda x:sum(a*b for a,b in zip(x,xi))%p
        # derivation rule on monomials, evaluated at xi
        fe=B(f,e); fw=B(f,W)
        I1=E(e)*E(W)*E(W)+E(e)*E(f)*E(eW)
        I2=2*E(e)*E(W)*E(eW)+c*E(e)*E(e)*E(W)
        I3=2*E(e)*E(fe)*E(W)+E(e)*E(e)*E(fw)
        ok&=(I1-E(e)*E(W)**2-c*E(e)**2*E(f))%p==0
        ok&=(I2-3*c*E(e)**2*E(W))%p==0
        ok&=(2*I1+I3-c*E(e)**2*E(f))%p==0
        if c: cs+=1; rows.append(f)
    rk=len(rref(np.array(rows,dtype=np.int64))[1])
    print(t,n,'dim',d,'identities hold:',ok,' pairs with c!=0:',cs,'of',3*d,' span of those f:',rk,flush=True)
for t,n in(('A',1),('A',2),('A',4),('B',3),('C',3),('D',4),('G',2)): run(t,n)
