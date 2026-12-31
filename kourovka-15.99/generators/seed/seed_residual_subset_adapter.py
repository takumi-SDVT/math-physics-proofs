"""Source-only adapter for the exact pinned residual producer.
No fabricated build fields. Experimental subset of fixed A; unmodified emit_residual rechecks C[7]==cap and exact imports. No old proofs overwritten. Requires independently read-back ordinary kernel proofs
and exact local source/olean SHA identities for every conservative dependency.
Call in an isolated directory with the fixed producer, masks and proof imports.
This script never invokes Lean or Lake; direct elaboration/check is separate.
"""
import argparse, hashlib, json, pathlib, re, sys
from seed_production_residual import emit_residual, X, U0, V, RW, BW, NR, BMIN, A_SHA, B_SHA

P=pathlib.Path
H=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
FROZEN="00728c9824ad59fede35fe804de69b4ca4e76ce5ce343ffb797fdeedab6412fe"
SUPER_N=(7500000+BW-1)//BW
assert H(P(__file__).resolve().parent/"seed_production_residual.py")==FROZEN
ap=argparse.ArgumentParser()
ap.add_argument("--index",type=P,required=True)
ap.add_argument("--index-sha256",required=True)
ap.add_argument("--fixed-map",type=P,required=True)
ap.add_argument("--fixed-map-sha256",required=True)
ap.add_argument("--dependency-index",type=P,required=True)
ap.add_argument("--residual",type=int,required=True)
ap.add_argument("--subset",type=P,required=True)
ap.add_argument("--subset-sha256",required=True)
args=ap.parse_args(); r=args.residual; assert 0<=r<NR
aa=json.loads(P("seed-bitset-p2-4096.json").read_text())
assert len(aa)==4096 and len(set(aa))==4096
assert H(P("seed-bitset-p2-4096.json"))==A_SHA and H(P("seed-bitset-p3-mask.bin"))==B_SHA
B=int.from_bytes(P("seed-bitset-p3-mask.bin").read_bytes(),"little")
U=U0+r*RW; W=min(RW,V-U+1)
lo=max(0,(U-2*max(aa)-BMIN)//BW)
hi=min(SUPER_N-1,(U+W-1-2*min(aa)-BMIN)//BW)
assert 0<=lo<=hi<SUPER_N
assert H(args.dependency_index)=="ca09f70fed87e18a69c93c888014444b7a1e56eab04ba5899d4dfd97c4e058c3"
dep=json.loads(args.dependency_index.read_text())["rows"][r]
assert dep[:3]==[r,U,W]
assert H(args.subset)==args.subset_sha256
subrows=[json.loads(l) for l in args.subset.read_text().splitlines() if l.strip()]
matches=[x for x in subrows if x["chunk"]==r]
assert len(matches)==1
sr=matches[0]
assert sr.get("static_full_coverage") is True
assert sr["U"]==U and sr["W"]==W and sr["original_rows"]==dep[3]
ii=sr["selected_a_indices"]; assert ii==sorted(set(ii)) and len(ii)==sr["kept_rows"] and all(0<=i<len(aa) for i in ii)
chosen=[aa[i] for i in ii]
assert sr["super_indices"]==sorted(set(sr["super_indices"]))
needed_super=set(sr["super_indices"])
needed_p2={i//512 for i in ii}
assert len(needed_super)==sr["kept_super"]
assert needed_super<={k for first,last in dep[4] for k in range(first,last+1)} and needed_p2<=set(dep[5])
assert needed_super<=set(range(lo,hi+1)) and needed_p2<=set(range(8)) and needed_p2
assert H(args.index)==args.index_sha256
assert H(args.fixed_map)==args.fixed_map_sha256
fixed=json.loads(args.fixed_map.read_text())
for n in ["SeedPackedEntries","SeedShiftMasks","SeedThresholdBits","BridgeSeed","SeedBlockJoin"]:
    for rel in ["Kourovka/"+n+".lean",".lake/build/lib/lean/Kourovka/"+n+".olean"]:
        assert rel in fixed and H(P(rel))==fixed[rel],rel
index=json.loads(args.index.read_text())
# The index is created only from actual readback records, never from mere presence.
# The schema uses "ordinary_kernel_exit":0 irrespective of direct or Lake mode.
by=index["verified_modules"]
def check(n):
    e=by[n]
    assert e["name"]==n and e["ordinary_kernel_exit"]==0
    assert e["verification_mode"] in {"ordinary-direct","ordinary-lake","ordinary-replay"}
    assert e["archive_readback"] is True and re.fullmatch(r"[a-f0-9]{64}",e["archive_sha256"])
    if "axioms" in e: assert set(e["axioms"])<={"propext","Classical.choice","Quot.sound"}
    src=P("Kourovka")/(n+".lean")
    ole=P(".lake/build/lib/lean/Kourovka")/(n+".olean")
    assert H(src)==e["source_sha256"] and H(ole)==e["olean_sha256"],n
    return e
metas={}
for k in sorted(needed_super):
    n=f"SeedProdP3Super{k:04d}";e=check(n)
    m=json.loads((P("seed-production-manifest")/(n+".json")).read_text())
    assert m["offset"]==k*BW and m["base"]==BMIN+k*BW
    assert m["width"]==min(BW,7500000-k*BW) and m["source_sha256"]==e["source_sha256"]
    # Geometry from actual matching manifest; "build" is neither required nor changed.
    metas[k]=dict(m,module=n)
for k in sorted(needed_p2):check("SeedP2Prime512" if k==0 else f"SeedP2PrimeBlock{k:02d}")
# Common base must also be known checked in the same exact environment.
check("SeedBlockJoin")
class VerifiedSuperMap:
    def __len__(self):return SUPER_N
    def __getitem__(self,k):
        if k not in metas:raise RuntimeError(f"unverified super dependency: {k}")
        return metas[k]
amap={a:i for i,a in enumerate(aa)}
def pm_for(a):
    k=amap[a]//512
    pmod="SeedP2Prime512" if k==0 else f"SeedP2PrimeBlock{k:02d}"
    return pmod,f"Kourovka1599.{pmod}.pilot_prime_{6*a+1}"
name=f"SeedProdResidual{r:04d}"
out=P("Kourovka")/(name+".lean")
assert not out.exists() and not out.is_symlink() and not out.with_suffix(".tmp").exists() and not out.with_suffix(".tmp").is_symlink(),"use a separate never-written pilot workspace"
m=emit_residual(name,U,W,chosen,B,VerifiedSuperMap(),pm_for)
text=out.read_text()
imports=re.findall(r"^import Kourovka\.(\w+)$",text,re.M)
assert len(re.findall(r"^import\s+(.+)$",text,re.M))==len(imports)
want={f"SeedProdP3Super{k:04d}" for k in needed_super}|{"SeedP2Prime512" if k==0 else f"SeedP2PrimeBlock{k:02d}" for k in needed_p2}|{"SeedBlockJoin"}
assert set(imports)==want and all(n in by for n in imports)
assert m["entries"]==sr["kept_rows"]
m.update(mode="source-only; direct kernel not yet run",residual=r,conservative_super_range=[lo,hi],actual_imports=imports,verified_index_sha256=H(args.index),dependency_index_sha256=H(args.dependency_index), subset_sha256=H(args.subset), original_entries=dep[3], selected_indices=ii)
fn=P("seed-production-manifest")/(name+".direct-source-only.json")
assert not fn.exists() and not fn.is_symlink()
tmp=fn.with_suffix(".tmp")
assert not tmp.exists() and not tmp.is_symlink()
with tmp.open("x") as fh: fh.write(json.dumps(m,indent=2)+"\n")
assert not fn.exists() and not fn.is_symlink()
tmp.replace(fn)
print(json.dumps(m,indent=2))
