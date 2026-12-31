"""Generate exact R7 trimmed-ladder proof modules with bounded shards.
Full generation requires explicit --full; pilot mode verifies join of two shards of one lane.
All prime factorizations are untrusted hints; Lean PrimeCert validates each prime.
"""
import argparse,functools,hashlib,json,math,time
from pathlib import Path
from sympy import factorint
from primecert_adapter import cert_for,SMALL
@functools.lru_cache(maxsize=65536)
def tree(n):
    if n<=SMALL:return {'n':str(n)}
    fs=sorted((int(q),int(e)) for q,e in factorint(n-1).items())
    assert math.prod(q**e for q,e in fs)==n-1
    return {'n':str(n),'factors':[[str(q),str(e),'0',tree(q)] for q,e in fs]}
p=argparse.ArgumentParser();p.add_argument('--width',type=int,default=1024);p.add_argument('--full',action='store_true');a=p.parse_args()
assert 0<a.width<=2048
d=json.load(open('trimmed-ladder-manifest.json'))['r7'];src=Path('r7-trimmed.tsv')
assert hashlib.sha256(src.read_bytes()).hexdigest()==d['sha256']=='94d5e3fa5085e627515d4a76ad60df6e587e01ea8e967009999ef5f187d73eb3'
ls=[[] for _ in range(8)]
for line in src.read_text().splitlines():
 c,t=map(int,line.split());ls[c].append(t)
assert [len(l) for l in ls]==d['per_lane'] and sum(map(len,ls))==444999
X,U,V=1000000,480000,560000
name='R7LadderShards' if a.full else 'R7LadderJoinPilot'
outdir=Path('Kourovka')/name;outdir.mkdir(parents=True,exist_ok=True)
manifest={'input_sha256':d['sha256'],'width':a.width,'full':a.full,'lane_counts':d['per_lane'],'files':{},'shards':[],'lane_targets':[]}
tic=time.monotonic()
def lo(t):return 1039+16*U+17*((t-1)//3)
def hi(t):return 1039+16*V+17*((t-1)//3)
def put(f,body):
 f.write_text('\n'.join(body)+'\n');b=f.read_bytes();manifest['files'][str(f)]={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def typ(c,l,h):return f'Offers {X} {U} {V} ({c}:Fin 8) {l} {h}'
def shard(c,b,start,ts):
 mod=f'L{c}S{b:03d}';ns=f'Kourovka1599.{name}.{mod}'
 L=['import Kourovka.LowLadderOffers','import PrimeCert','import Mathlib.Data.Fin.VecNotation','import Mathlib.Tactic.FinCases',f'namespace {ns}','open LowLadderOffers LowSeedPairs','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']
 for t in ts:L.append(cert_for(tree(t)))
 def emit(i,j):
  nm=f'node_{i}_{j}';T=typ(c,lo(ts[i]),hi(ts[j]))
  if i==j:L.append(f'theorem {nm} : {T} := single {X} {U} {V} {ts[i]} ({c}:Fin 8) pilot_prime_{ts[i]} (by decide) (by decide) (by decide)')
  else:
   m=(i+j)//2;x,y=emit(i,m),emit(m+1,j);assert lo(ts[m+1])<=hi(ts[m])+16
   L.append(f'theorem {nm} : {T} := join {x} {y} (by decide) (by decide) (by decide)')
  return nm
 root=emit(0,len(ts)-1);L += [f'theorem covered : {typ(c,lo(ts[0]),hi(ts[-1]))} := {root}','#print axioms covered',f'end {ns}']
 f=outdir/(mod+'.lean');put(f,L)
 rec={'lane':c,'index':b,'start':start,'count':len(ts),'first_t':ts[0],'last_t':ts[-1],'lo':lo(ts[0]),'hi':hi(ts[-1]),'target':f'Kourovka.{name}.{mod}','theorem':f'{ns}.covered'}
 manifest['shards'].append(rec);return rec
lane_records=[]
for c in (range(8) if a.full else [7]):
 ts=ls[c]
 if not a.full:
  begin=len(ts)-2*a.width;assert begin>=0
 else:begin=0
 records=[]
 for b,start in enumerate(range(begin,len(ts),a.width)):
  rec=shard(c,b,start,ts[start:min(start+a.width,len(ts))]);records.append(rec)
  if b%8==0:print('lane',c,'shard',b,'generated',flush=True)
 mod=f'Lane{c}';ns=f'Kourovka1599.{name}.{mod}'
 body=['import '+r['target'] for r in records]+[f'namespace {ns}','open LowLadderOffers LowSeedPairs','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']
 def merge(i,j):
  if i==j:return records[i]['theorem']
  m=(i+j)//2;x,y=merge(i,m),merge(m+1,j);assert records[m+1]['lo']<=records[m]['hi']+16
  nm=f'joined{i}_{j}';body.append(f'theorem {nm} : {typ(c,records[i]["lo"],records[j]["hi"])} := join {x} {y} (by decide) (by decide) (by decide)')
  return nm
 root=merge(0,len(records)-1)
 body += [f'theorem covered : {typ(c,records[0]["lo"],records[-1]["hi"])} := {root}', '#print axioms covered',f'end {ns}']
 put(outdir/(mod+'.lean'),body)
 lane_records.append({'lane':c,'lo':records[0]['lo'],'hi':records[-1]['hi'],'target':f'Kourovka.{name}.{mod}','theorem':f'{ns}.covered'})
manifest['lane_targets']=[r['target'] for r in lane_records]
if a.full:
 assert len(lane_records)==8
 L=['import '+r['target'] for r in lane_records]+['namespace Kourovka1599.R7TrimLadder','open LowLadderOffers LowSeedPairs','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']
 L += [f'def ls : Fin 8 → Nat := ![{", ".join(str(r["lo"]) for r in lane_records)}]',
       f'def hs : Fin 8 → Nat := ![{", ".join(str(r["hi"]) for r in lane_records)}]',
       f'theorem offers (c : Fin 8) : Offers {X} {U} {V} c (ls c) (hs c) := by','  fin_cases c']+[f'  · exact {r["theorem"]}' for r in lane_records]
 L += ['theorem endpoints : (∀ c, (ls c)%16 = residue c) ∧ (∀ c, (hs c)%16 = residue c) := by decide',
       f'theorem actualLadder (seeds : ∀ R, {U} ≤ R → R ≤ {V} → Nonempty (Seed {X} R)) :',
       f'    ∀ k, {d["lo"]} ≤ k → k ≤ {d["hi"]} → ∃ R t : Nat, Nonempty (Triple {X} R t) ∧ (if k%2=1 then k else k+9) = 1039+16*R+17*((t-1)/3) :=',
       '  triple_cover (by decide) ls hs seeds offers endpoints.1 endpoints.2 (by decide) (by decide)',
       '#print axioms offers','#print axioms actualLadder','end Kourovka1599.R7TrimLadder']
 put(Path('Kourovka/R7TrimLadder.lean'),L)
 put(Path('Kourovka/R7Arithmetic.lean'),['import Kourovka.R7TrimLadder','import Kourovka.R7SeedAll','namespace Kourovka1599.R7Arithmetic','open LowSeedPairs',
   f'theorem covered : ∀ k, {d["lo"]} ≤ k → k ≤ {d["hi"]} → ∃ R t : Nat, Nonempty (Triple {X} R t) ∧ (if k%2=1 then k else k+9) = 1039+16*R+17*((t-1)/3) :=',
   '  R7TrimLadder.actualLadder R7SeedAll.all_seeds','#print axioms covered','end Kourovka1599.R7Arithmetic'])
out=Path('r7-ladder-shards-manifest.json');out.write_text(json.dumps(manifest,indent=2)+'\n')
print('shards',len(manifest['shards']),'primes',sum(x['count'] for x in manifest['shards']),'generated bytes',sum(x['bytes'] for x in manifest['files'].values()),'generation secs',time.monotonic()-tic,'manifest SHA',hashlib.sha256(out.read_bytes()).hexdigest())
