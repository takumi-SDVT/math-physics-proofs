# R4/R7 positive-witness generation; no assumption of exhaustive search.
# Choose a small subset of p, then 3 ordered distinct prime pairs per R.
# Complete sieve used only for finding candidates; each actual prime can be certified separately.
import sys, hashlib, json, time
from math import isqrt
X=int(sys.argv[1]); assert X in (100000,1000000)
lo,hi=48*X//100,56*X//100
end=3*X//2
s=bytearray(b'\x01')*(end+1); s[0]=s[1]=0
for p in range(2,isqrt(end)+1):
    if s[p]:s[p*p:end+1:p]=b'\x00'*((end-p*p)//p+1)
P=[p for p in range(X,end+1) if s[p] and p%6==1]
Q=[q for q in range(X,end+1) if s[q] and q%4==1]
W=hi-lo+1; full=(1<<W)-1
# Bit indices b=(q-1)/4. Shift to R-lo for actual p candidate.
bb=bytearray((end//4+8)//8+1)
for q in Q:
    b=(q-1)//4;bb[b//8]|=1<<(b%8)
bm=int.from_bytes(bb,'little')
def mask(p):
    a=(p-1)//6
    u=(bm>>(lo-a))&full if lo>=a else (bm<<(a-lo))&full
    if p%4==1:
        r=a+(p-1)//4-lo
        if 0<=r<W:u&=~(1<<r)
    return u
# Deterministic evenly spaced escalating p subset, then delete redundant candidates.
for k in (32,64,128,256,512,1024,2048,len(P)):
    k=min(k,len(P))
    inds=sorted({i*(len(P)-1)//max(1,k-1) for i in range(k)})
    psel=[P[i] for i in inds]
    ms=[mask(p) for p in psel]
    one=two=three=0
    for u in ms:
        three|=two&u;two|=one&u;one|=u
    print('X',X,'candidate_p',len(psel),'coverage3',three.bit_count(),flush=True)
    if three==full:break
else: raise RuntimeError('uncovered')
# Per-index witness: choose first three among the selected p. q is uniquely determined.
# Use bitset masks to write only covered entries, skips already completed.
ws=[[] for _ in range(W)]
one=two=three=0
usedp=[]; usedq=set()
for p,u in zip(psel,ms):
    u&=~three
    if not u:continue
    usedp.append(p)
    three|=two&u;two|=one&u;one|=u
    # convert set bits to bytes first, then visit only 3W entries in total
    raw=u.to_bytes((W+7)//8,'little')
    for j,x in enumerate(raw):
        while x:
            bit=(x&-x).bit_length()-1; r=8*j+bit; x&=x-1
            q=4*(lo+r-(p-1)//6)+1
            assert X<=q<=end and s[q] and p!=q
            ws[r].append([p,q]);usedq.add(q)
    if three==full:break
assert all(len(row)==3 and len({p for p,q in row})==3 and len({q for p,q in row})==3 for row in ws)
out={'X':X,'Rlo':lo,'Rhi':hi,'p':usedp,'q':sorted(usedq),'witnesses':ws}
p=f'r{4 if X==100000 else 7}-seed-witness.json'
with open(p,'w') as f:json.dump(out,f,separators=(',',':'));f.write('\n')
print('PASS',W,'R indices; p',len(usedp),'q',len(usedq),'witnesses',3*W,'SHA',hashlib.sha256(open(p,'rb').read()).hexdigest())
