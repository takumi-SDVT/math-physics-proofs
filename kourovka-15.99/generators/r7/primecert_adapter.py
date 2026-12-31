"""Translate our exact recursive Pocklington factors to PrimeCert syntax.
Finding a common witness is untrusted hint generation; the Lean kernel will
check factor primes and modular arithmetic. No probable-prime result is accepted.
"""
import json, math, sys
from pathlib import Path
SMALL=3000
def factor_trial(n):
    d=2; result=[]
    while d*d<=n:
        e=0
        while n%d==0:n//=d;e+=1
        if e:result.append((d,e))
        d+=1
    if n>1:result.append((n,1))
    return result
def cert_for(root):
    small=set(); steps=[]; done=set()
    def walk(c):
        n=int(c['n'])
        if n in done: return
        done.add(n)
        if n<=SMALL:
            small.add(n); return
        if 'factors' in c:
            children=[(int(q),int(e),sub) for q,e,a,sub in c['factors']]
        elif n<10000:
            children=[(q,e,{'n':str(q)}) for q,e in factor_trial(n-1)]
        else: raise ValueError('missing proof node')
        F=math.prod(q**e for q,e,_ in children)
        assert F*F>n and (n-1)%F==0
        for _,_,sub in children:walk(sub)
        root=next((a for a in range(2,10000) if pow(a,n-1,n)==1 and all(math.gcd(pow(a,(n-1)//q,n)-1,n)==1 for q,_,_ in children)),None)
        if root is None:raise ValueError('common witness unavailable')
        fac=' * '.join(str(q) if e==1 else f'{q} ^ {e}' for q,e,_ in children)
        steps.append(f'pock ({n}, {root}, {fac})')
    walk(root)
    n=int(root['n'])
    return f"theorem pilot_prime_{n} : Nat.Prime {n} := prime_cert%\n  [small {{{'; '.join(map(str,sorted(small)))}}},\n   "+",\n   ".join(steps)+"]\n"
if __name__=='__main__':
    rows=json.load(open(sys.argv[1]));take=int(sys.argv[2]) if len(sys.argv)>2 else 5
    print('import PrimeCert\n\nnamespace Kourovka1599\n')
    for c in rows[:take]: print(cert_for(c))
    n=int(rows[0]['n']);print(f'#print axioms pilot_prime_{n}\n\nend Kourovka1599')
