"""Untrusted producer of actual residual interval Lean proofs using certified
source p3 superblocks. No large per-entry mask literals. Run after p2 proof
modules and all source superblocks exist. For each R block, shifts and packed
coverage are checked by kernel. Checkpoint each result. 
"""
import argparse,hashlib,json,pathlib,sys,subprocess,time
from seed_production_primes import completed
X=300000000; U0=147000000; V=213000000; BMIN=(170*X//100-1+11)//12
RW=65536; BW=65536; NR=(V-U0+1+RW-1)//RW
A_SHA="0f9a62844ad6402997e0ff4fa9d0d0b7034b20a4e888b022b572f10613abda7e"
B_SHA="f1b742f4a3daf653a02d2f60fa31adb2b8e09683a3c284e2da631549f403f4bc"
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,s):
    if p.exists() and p.read_text()!=s:raise RuntimeError(f"differing source {p}")
    if not p.exists():
        tmp=p.with_suffix(".tmp");tmp.write_text(s);tmp.replace(p)
def build(n,d):
    d.mkdir(parents=True,exist_ok=True);f=d/(n+".log")
    if f.exists():f=d/(n+f".{int(time.time())}.log")
    t=time.monotonic()
    with f.open("w") as out: rc=subprocess.run(["lake","build","Kourovka."+n],stdout=out,stderr=subprocess.STDOUT).returncode
    info={"exit":rc,"wall":time.monotonic()-t,"log":str(f),"sha256":sha(f)}
    print(n,info,flush=True)
    if rc:raise RuntimeError("kernel build failed; preserve logs")
    return info
def checkpoint(path,obj):
    tmp=path.with_suffix(".tmp");tmp.write_text(json.dumps(obj,indent=2)+"\n");tmp.replace(path)

def emit_residual(name,U,W,aa,B,supermeta,pm_for):
    cap=(1<<W)-1
    allrows=[]
    for a in aa:
        off=2*a+BMIN-U
        raw=((B<<off) if 0<=off<W else (B>>(-off)) if off<0 else 0)&cap
        if raw:allrows.append((a,raw))
    C=[cap]+[0]*7
    for a,raw in allrows:
        for i in range(7,0,-1): C[i] |= C[i-1]&raw
    assert C[7]==cap
    imports={"Kourovka.SeedBlockJoin"}
    lines=[f"namespace Kourovka1599.Bridge.{name}","set_option maxRecDepth 100000","set_option maxHeartbeats 0",""]
    ms=[]
    for n,(a,raw) in enumerate(allrows):
        b=U-2*a
        k=max(0,(b-BMIN)//BW);m0=supermeta[k];n0=m0["module"];β=m0["base"];w0=m0["width"]
        assert β==BMIN+k*BW
        expr=f"Kourovka1599.Bridge.{n0}.raw";hp3=f"Kourovka1599.Bridge.{n0}.raw_sound"
        imports.add("Kourovka."+n0)
        # Required source interval is [U-2a,U+W-1-2a]. At most two
        # adjacent uniform blocks (plus left/right zero padding).
        if b+W>β+w0 and k+1<len(supermeta):
            m1=supermeta[k+1];n1=m1["module"];assert m1["base"]==β+w0
            imports.add("Kourovka."+n1)
            expr=f"({expr} ||| (Kourovka1599.Bridge.{n1}.raw <<< {w0}))"
            h=f"p3_sound_{n}"
            lines.append(f"theorem {h} (j : Nat) (hj : {expr}.testBit j = true) : Nat.Prime (12*({β}+j)+1) ∧ 170*{X}≤100*(12*({β}+j)+1) ∧ 12*({β}+j)+1<2*{X} := concatPrimeMasks_sound (X := {X}) (bmin := {β}) (W := {w0}) {hp3} Kourovka1599.Bridge.{n1}.raw_sound j hj")
            hp3=h
            merged=(B>>(β-BMIN))&((1<<(w0+m1["width"]))-1)
        else: merged=(B>>(β-BMIN))&((1<<w0)-1)
        off=2*a+β-U
        actual=((merged<<off) if off>=0 and off<W else (merged>>(-off)) if off<0 else 0)&cap
        assert raw==actual, (U,W,a,β,raw,actual)
        pmod,ptheorem=pm_for(a);imports.add("Kourovka."+pmod)
        mn=f"mask_{n}";tn=f"candidate_{n}";ms.append((a,mn,tn))
        lines.append(f"def {mn} : Nat := seedShift {expr} {U} {β} {a} {W}")
        lines.append(f"theorem {tn} : ∀ i<{W}, {mn}.testBit i = true → BaseCandidate {X} ({U}+i) ({a},{U}+i-2*{a}) := by\n  intro i hi hbit\n  exact seedShift_candidate (X := {X}) ⟨{ptheorem},by decide,by decide⟩ {hp3} hbit")
    lines += ["def es : List (Nat×Nat) := ["+", ".join(f"({a},{mn})" for a,mn,t in ms)+"]",
    f"theorem es_sound : ∀ e∈es, ∀ i<{W}, e.2.testBit i=true → BaseCandidate {X} ({U}+i) (e.1,{U}+i-2*e.1) := by\n  simp only [es,List.forall_mem_cons]\n  exact ⟨"+", ".join(t for a,m,t in ms)+", (by intro e he; simp at he)⟩",
    f"theorem full : (packedCoverage (es.map Prod.snd)).seven = 2^{W}-1 := by decide +kernel",
    f"theorem actualSeedRange : SeedRange {X} {U} {W} := seed_of_packed_entries {X} {U} {W} es (by decide) es_sound full",
    "#print axioms actualSeedRange",f"end Kourovka1599.Bridge.{name}"]
    p=pathlib.Path("Kourovka")/(name+".lean");put(p,"\n".join(["import "+n for n in sorted(imports)]+lines)+"\n")
    return dict(module=name,U=U,W=W,source_sha256=sha(p),entries=len(ms))
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--first",type=int,default=0);ap.add_argument("--stop",type=int,required=True)
    ap.add_argument("--build",action="store_true");args=ap.parse_args()
    assert sha(pathlib.Path("seed-bitset-p2-4096.json"))==A_SHA and sha(pathlib.Path("seed-bitset-p3-mask.bin"))==B_SHA
    aa=json.loads(pathlib.Path("seed-bitset-p2-4096.json").read_text());B=int.from_bytes(pathlib.Path("seed-bitset-p3-mask.bin").read_bytes(),"little")
    amap={a:i for i,a in enumerate(aa)};assert len(amap)==4096
    def pm_for(a):
        k=amap[a]//512
        pmod="SeedP2Prime512" if not k else f"SeedP2PrimeBlock{k:02d}"
        return pmod,f"Kourovka1599.{pmod}.pilot_prime_{6*a+1}"
    root=pathlib.Path("seed-production-manifest");logs=root/"logs"
    supers=[]
    for k in range((7500000+BW-1)//BW):
        m=json.loads((root/f"SeedProdP3Super{k:04d}.json").read_text())
        assert m["build"]["exit"]==0 and m["offset"]==k*BW and m["base"]==BMIN+k*BW
        assert m["source_sha256"]==sha(pathlib.Path("Kourovka")/(f"SeedProdP3Super{k:04d}.lean"))
        m["module"]=f"SeedProdP3Super{k:04d}";supers.append(m)
    assert 0<=args.first<args.stop<=NR
    for k in range(args.first,args.stop):
        name=f"SeedProdResidual{k:04d}"; U=U0+k*RW; W=min(RW,V-U+1)
        target=root/(name+".json")
        if target.exists():
            old=json.loads(target.read_text())
            assert old["module"]==name and old["U"]==U and old["W"]==W
            if args.build and completed(old,name,[(name,old["source_sha256"])]):
                print(name,"checkpoint verified",flush=True);continue
            if not args.build and old.get("build",{}).get("exit")==0:continue
        m=emit_residual(name,U,W,aa,B,supers,pm_for)
        if args.build:m["build"]=build(name,logs)
        checkpoint(root/(name+".json"),m)
if __name__=="__main__":main()
