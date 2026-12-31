"""Untrusted rapid coverage experiment; no Lean proof of bits yet.
A fixed p2 subset translates the p3 prime indicator. Seven threshold layers
record whether each residual has at least seven distinct candidate pairs."""
import numpy as np, math, time, sys, hashlib, json, pathlib
X=int(sys.argv[1]) if len(sys.argv)>1 else 3_000_000
def ceildiv(a,b):return -((-a)//b)
amin=ceildiv(X-1,6); amax=(169*X//100-1)//6
bmin=ceildiv(ceildiv(170*X,100)-1,12); bmax=(2*X-2)//12
U=49*X//100; V=71*X//100; W=V-U+1
def sieve(lo,hi,m):
    v=np.ones(hi-lo+1,dtype=np.bool_)
    P=math.isqrt(2*X); p=np.ones(P+1,dtype=np.bool_);p[:2]=False
    for i in range(2,math.isqrt(P)+1):
        if p[i]:p[i*i::i]=False
    for q in np.flatnonzero(p):
        q=int(q)
        if m%q==0:continue
        root=(-pow(m,-1,q))%q
        start=(root-lo)%q
        v[start::q]=False
    return v
t=time.monotonic()
as_=np.flatnonzero(sieve(amin,amax,6))+amin
bs=sieve(bmin,bmax,12)
B=int.from_bytes(np.packbits(bs,bitorder='little').tobytes(),'little')
mask=(1<<W)-1
if X == 300000000:
    bb=np.packbits(bs,bitorder='little').tobytes()
    ss=as_[np.linspace(0,len(as_)-1,4096,dtype=np.int64)]
    pathlib.Path('seed-bitset-p3-mask.bin').write_bytes(bb)
    pathlib.Path('seed-bitset-p2-4096.json').write_text(json.dumps(list(map(int,ss)),separators=(',',':'))+'\n')
    print('mask_sha256',hashlib.sha256(bb).hexdigest(), 'sample_sha256',hashlib.sha256(pathlib.Path('seed-bitset-p2-4096.json').read_bytes()).hexdigest())
print('X',X,'R',U,V,'a primes',len(as_),'b primes',int(bs.sum()),'setup',time.monotonic()-t)
for n in map(int,sys.argv[2:] or ['512','1024','2048','4096']):
    if n>len(as_):continue
    sample=as_[np.linspace(0,len(as_)-1,n,dtype=np.int64)]
    C=[mask]+[0]*7
    t=time.monotonic()
    for a in sample:
        off=2*int(a)+bmin-U
        bits=((B<<off) if off>=0 else (B>>(-off)))&mask
        for j in range(7,0,-1):
            C[j] |= C[j-1]&bits
    print(n,'covered 7',C[7].bit_count(),'need',W-C[7].bit_count(),'time',round(time.monotonic()-t,3),flush=True)
    if C[7]==mask:break
