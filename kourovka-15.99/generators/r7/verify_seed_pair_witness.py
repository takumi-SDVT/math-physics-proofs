import json,sys,hashlib
from math import isqrt
for fname in sys.argv[1:]:
    data=json.load(open(fname));X=data['X'];lo,hi=data['Rlo'],data['Rhi']
    assert X in (100000,1000000) and (lo,hi)==(48*X//100,56*X//100)
    P,Q=set(data['p']),set(data['q'])
    assert len(P)==len(data['p']) and len(Q)==len(data['q'])
    def prime(p):
        return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
    for p in P|Q: assert X<=p<=3*X//2 and prime(p)
    assert all(p%6==1 for p in P) and all(q%4==1 for q in Q)
    assert len(data['witnesses'])==hi-lo+1
    for R,row in enumerate(data['witnesses'],lo):
        assert len(row)==3 and len({p for p,q in row})==3 and len({q for p,q in row})==3
        for p,q in row:
            assert p in P and q in Q and p!=q and (p-1)//6+(q-1)//4==R
    print('PASS',X,hi-lo+1,'R values',len(P|Q),'unique primes',hashlib.sha256(open(fname,'rb').read()).hexdigest())
