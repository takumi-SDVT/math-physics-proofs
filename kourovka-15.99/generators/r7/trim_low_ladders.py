"""Retain only sufficient original ladder prefixes, no new primality search.
Every original source hash must match. Produces a reduced yet gapless bridge to the F5 start.
"""
import hashlib,json
from pathlib import Path
expected={'r4':'ec315d1633f4d3c58c8dccc292f798a70f6d48e6cde407cd4d4f96a35d79b7a9','r7':'1fcf0081ff3ccb01d6ce7cfb0bccd2ce04b1a394eda1fac019cb7995700c9e7b'}
# Inclusive end needed: one below next component's proven first.
params={'r4':(100000,48000,56000,16182384-1),'r7':(1000000,480000,560000,71036188131-1)}
info={}
for tag,(X,U,V,target) in params.items():
    p=Path(tag+'-ladder.tsv')
    with p.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==expected[tag]
    lanes=[[] for _ in range(8)]
    with p.open() as f:
        for r in f:
            c,t=map(int,r.split());lanes[c].append(t)
    out=Path(tag+'-trimmed.tsv');counts=[];Ls=[];Hs=[]
    with out.open('w') as f:
        for c,l in enumerate(lanes):
            cut=next(i for i,t in enumerate(l) if 1039+16*V+17*((t-1)//3)+6>=target)
            li=l[:cut+1];assert len(li)
            assert all(t%48==6*c+1 and 2*t>3*X and t-1<X*X for t in li)
            assert all(17*((b-a)//48)<=V-U+1 for a,b in zip(li,li[1:]))
            L=1039+16*U+17*((li[0]-1)//3); H=1039+16*V+17*((li[-1]-1)//3)
            Ls.append(L);Hs.append(H);counts.append(len(li))
            for t in li:f.write(f'{c}\t{t}\n')
    lo=max(Ls)-15;hi=min(Hs)+6
    assert hi>=target
    info[tag]={'original_rows':sum(map(len,lanes)),'retained_rows':sum(counts),'per_lane':counts,'lo':lo,'hi':hi,
               'required_hi':target,'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'bytes':out.stat().st_size}
assert info['r4']['lo']==1621132 and info['r4']['hi']+1>=info['r7']['lo'] and info['r7']['hi']+1>=71036188131
print(json.dumps(info,indent=2))
Path('trimmed-ladder-manifest.json').write_text(json.dumps(info,indent=2)+'\n')
