"""Untrusted witness generator for real seed p2/p3 prime bitmap.
All generated declarations are intended for PrimeCert kernel checking.
A mask bit is not certified until its corresponding theorem builds."""
import json, pathlib, sys, functools, hashlib, sympy
from primecert_adapter import cert_for, SMALL
X=300000000; BMIN=(170*X//100-1+11)//12
kind,start,count,prefix=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
@functools.lru_cache(None)
def tree(n):
    if n<=SMALL:return {'n':str(n)}
    # Complete factorization is only a generator hint; Lean proves all primes.
    ff=sympy.factorint(n-1)
    assert int(sympy.prod(q**e for q,e in ff.items()))==n-1
    return {'n':str(n),'factors':[[str(q),str(e),'0',tree(int(q))] for q,e in sorted(ff.items())]}
if kind=='p2':
    a=json.loads(pathlib.Path('seed-bitset-p2-4096.json').read_text())
    inds=a[start:start+count]; primes=[6*j+1 for j in inds]
elif kind=='p3':
    # start is block bit offset, count is bit width, not count of prime bits.
    B=int.from_bytes(pathlib.Path('seed-bitset-p3-mask.bin').read_bytes(),'little')
    block=(B>>start)&((1<<count)-1)
    inds=[]
    while block:
        low=block&-block; j=low.bit_length()-1; inds.append(start+j); block^=low
    primes=[12*(BMIN+j)+1 for j in inds]
else: raise ValueError(kind)
out=pathlib.Path('Kourovka')/(prefix+'.lean')
body='import PrimeCert\nnamespace Kourovka1599.'+prefix+'\n\n'+'\n'.join(cert_for(tree(n)) for n in primes)+'\n#print axioms pilot_prime_'+str(primes[0])+'\nend Kourovka1599.'+prefix+'\n'
if out.exists() and out.read_text()!=body: raise RuntimeError(f'differing source {out}')
if not out.exists(): out.write_text(body)
print(kind,start,count,'actual prime count',len(primes),'source bytes',out.stat().st_size,'SHA256',hashlib.sha256(out.read_bytes()).hexdigest())
