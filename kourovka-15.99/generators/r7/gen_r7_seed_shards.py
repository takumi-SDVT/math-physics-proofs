"""Restartable R7 seed production or bounded pilot with exact input SHA.
Shared proof of primes (blocks of 1024) and raw certified rows (width configurable).
Only generation hints are computed in Python. No accepted proof except Lean kernel.
"""
import argparse,functools,hashlib,json,time
from pathlib import Path
from primecert_adapter import factor_trial,cert_for,SMALL
@functools.lru_cache(None)
def tree(n):
    if n<=SMALL:return {'n':str(n)}
    return {'n':str(n),'factors':[[str(q),str(e),'0',tree(q)] for q,e in factor_trial(n-1)]}
p=argparse.ArgumentParser();p.add_argument('--width',type=int,default=512);p.add_argument('--limit-blocks',type=int,default=1);p.add_argument('--prime-width',type=int,default=1024);a=p.parse_args()
assert 0<a.width<=1024 and 0<a.prime_width<=2048 and a.limit_blocks>=0
src=Path('r7-seed-witness.json');assert hashlib.sha256(src.read_bytes()).hexdigest()=='c6b516383237f86921edfafb846633892d352334317356c4df7e4fc8c5424345'
d=json.loads(src.read_bytes());X,lo,hi=d['X'],d['Rlo'],d['Rhi'];ws=d['witnesses'];assert len(ws)==hi-lo+1==80001
N=len(ws);n=(N+a.width-1)//a.width;lim=n if a.limit_blocks==0 else min(a.limit_blocks,n)
rows=ws[:min(N,lim*a.width)];pr=sorted({p for row in rows for pair in row for p in pair})
if lim==n:assert len(pr)==10748
name='R7SeedShards' if lim==n else 'R7SeedShardPilot'
outdir=Path('Kourovka')/name;outdir.mkdir(parents=True,exist_ok=True)
manifest={'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'width':a.width,'prime_width':a.prime_width,'full_rows':N,'generated_rows':len(rows),'full_shards':n,'generated_shards':lim,'primes':len(pr),'files':{}}
def put(f,body):
    f.write_text('\n'.join(body)+'\n')
    b=f.read_bytes();manifest['files'][str(f)]={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
tic=time.monotonic();primeBlock={p:j//a.prime_width for j,p in enumerate(pr)}
for b in range((len(pr)+a.prime_width-1)//a.prime_width):
    ps=pr[b*a.prime_width:(b+1)*a.prime_width];mod=f'Primes{b:03d}';ns=f'Kourovka1599.{name}.{mod}'
    body=['import PrimeCert',f'namespace {ns}','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']
    body += [cert_for(tree(p)) for p in ps]
    body += [f'#print axioms pilot_prime_{ps[0]}',f'#print axioms pilot_prime_{ps[-1]}',f'end {ns}']
    put(outdir/(mod+'.lean'),body)
for b in range(lim):
    start=b*a.width;stop=min(N,start+a.width);L=lo+start;sz=stop-start;mod=f'Seed{b:03d}';ns=f'Kourovka1599.{name}.{mod}'
    ps={p for row in ws[start:stop] for pair in row for p in pair}
    imports=sorted({primeBlock[p] for p in ps})
    body=['import Kourovka.LowSeedRaw']+[f'import Kourovka.{name}.Primes{i:03d}' for i in imports]+[f'namespace {ns}','open LowSeedRaw LowSeedPairs','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']
    def vec(seq):return '!['+', '.join(f'⟨{p},Kourovka1599.{name}.Primes{primeBlock[p]:03d}.pilot_prime_{p}⟩' for p in seq)+']'
    body += ['def rows : List Raw := [',',\n'.join(f'⟨{lo+k}, {vec([p for p,q in ws[k]])}, {vec([q for p,q in ws[k]])}⟩' for k in range(start,stop))+']',
             f'theorem covered : ∀ R, {L} ≤ R → R < {L}+{sz} → Nonempty (Seed {X} R) :=',
             '  certified_raw_seed_range rows (by decide) (by decide)', '#print axioms covered',f'end {ns}']
    put(outdir/(mod+'.lean'),body)
if lim==n:
    body=[f'import Kourovka.{name}.Seed{i:03d}' for i in range(n)]+['namespace Kourovka1599.R7SeedAll','open LowSeedPairs','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']
    def join(a0,b0):
        if a0==b0:return f'Kourovka1599.{name}.Seed{a0:03d}.covered'
        mid=(a0+b0)//2;x,y=join(a0,mid),join(mid+1,b0);nm=f'joined{a0:03d}_{b0:03d}';start=lo+a0*a.width;sz=min(N,(b0+1)*a.width)-a0*a.width;left=(mid+1-a0)*a.width;right=sz-left
        body.extend([f'theorem {nm} : ∀ R, {start} ≤ R → R < {start}+{sz} → Nonempty (Seed {X} R) :=',f'  seed_range_join (X := {X}) (lo := {start}) (a := {left}) (b := {right}) {x} {y}'])
        return nm
    root=join(0,n-1)
    body+=['theorem all_seeds : ∀ R, 480000 ≤ R → R ≤ 560000 → Nonempty (Seed 1000000 R) := by','  intro R hlo hhi',f'  exact {root} R hlo (by omega)','#print axioms all_seeds','end Kourovka1599.R7SeedAll']
    put(Path('Kourovka/R7SeedAll.lean'),body)
elapsed=time.monotonic()-tic
Path('r7-seed-shards-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:v for k,v in manifest.items() if k!='files'}), 'bytes',sum(v['bytes'] for v in manifest['files'].values()),'elapsed',elapsed)
