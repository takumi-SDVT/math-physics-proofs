"""Generate/check resumable p3 source bitmap certificates, and assemble superblocks.
Untrusted producer. No use of external primality as a proof. 
Run seed_bitset_pilot.py 300000000 999999999 first to recreate the exact mask/list.
Use --first/--stop for bounded pilot or partitioning; full scope is 1832 blocks.
"""
import argparse, hashlib, json, pathlib, subprocess, sys,time, math
X=300000000; BMIN=(170*X//100-1+11)//12; BMAX=(2*X-2)//12; N=BMAX-BMIN+1
BITWIDTH=4096; SUPER=16; BLOCKS=(N+BITWIDTH-1)//BITWIDTH
EXPECTED_B="f1b742f4a3daf653a02d2f60fa31adb2b8e09683a3c284e2da631549f403f4bc"
EXPECTED_A="0f9a62844ad6402997e0ff4fa9d0d0b7034b20a4e888b022b572f10613abda7e"
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(cmd):
    subprocess.run(cmd,check=True)
def put(p,s):
    if p.exists() and p.read_text()!=s:raise RuntimeError(f"differing source {p}")
    if not p.exists():
        p.parent.mkdir(parents=True,exist_ok=True)
        tmp=p.with_suffix(".tmp");tmp.write_text(s);tmp.replace(p)
def check_existing_sources(path,pr,bit):
    data=json.loads(path.read_text())
    assert data["prime_source_sha256"]==sha(pathlib.Path("Kourovka")/(pr+".lean"))
    assert data["bitmap_source_sha256"]==sha(pathlib.Path("Kourovka")/(bit+".lean"))
def completed(meta,target,sources):
    info=meta.get("build",{})
    if info.get("exit")!=0:return False
    for filename,digest in sources:
        assert sha(pathlib.Path("Kourovka")/(filename+".lean"))==digest,filename
    assert sha(pathlib.Path(info["log"]))==info["sha256"]
    return subprocess.run(["lake","--no-build","build","Kourovka."+target],
                          stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0

def build(target,logdir):
    logdir.mkdir(parents=True,exist_ok=True)
    log=logdir/(target+".log")
    if log.exists():log=logdir/(target+f".{int(time.time())}.log")
    t=time.monotonic()
    with log.open("w") as f: rc=subprocess.run(["lake","build","Kourovka."+target],stdout=f,stderr=subprocess.STDOUT).returncode
    info=dict(exit=rc,wall=time.monotonic()-t,log=str(log),sha256=sha(log))
    print(target,info,flush=True)
    if rc:raise RuntimeError("kernel build failed; stop and preserve log")
    return info
def write_manifest(path,data):
    tmp=path.with_suffix(".tmp");tmp.write_text(json.dumps(data,indent=2)+"\n");tmp.replace(path)

def p3_blocks(args, B):
    manifests=pathlib.Path("seed-production-manifest");manifests.mkdir(exist_ok=True)
    logdir=manifests/"logs"
    for k in range(args.first,args.stop):
        offset=k*BITWIDTH; w=min(BITWIDTH,N-offset)
        pr=f"SeedProdP3Primes{k:04d}"; bit=f"SeedProdP3Bitmap{k:04d}"
        target=manifests/(bit+".json")
        if target.exists():
            check_existing_sources(target,pr,bit)
            old=json.loads(target.read_text())
            assert old["offset"]==offset and old["width"]==w and old["source_mask_sha256"]==EXPECTED_B
            if args.build and completed(old,bit,[(pr,old["prime_source_sha256"]),(bit,old["bitmap_source_sha256"])]):
                print(bit,"checkpoint verified",flush=True);continue
        else:
            # Generators are exact deterministic on the archived mask. If interrupted
            # before manifest, regenerate to the same file; no data is overwritten.
            run([sys.executable,"seed_prime_cert_gen.py","p3",str(offset),str(w),pr])
            run([sys.executable,"seed_prime_bitmap_cert_gen.py",str(offset),str(w),pr,bit])
        data=dict(block=k,offset=offset,width=w,source_mask_sha256=EXPECTED_B,
          prime_source_sha256=sha(pathlib.Path("Kourovka")/(pr+".lean")),
          bitmap_source_sha256=sha(pathlib.Path("Kourovka")/(bit+".lean")),
          prime_count=((B>>offset)&((1<<w)-1)).bit_count())
        if args.build:data["build"]=build(bit,logdir)
        else:
            if target.exists() and json.loads(target.read_text()).get("build",{}).get("exit")==0:
                continue # never replace a real certificate record with a preparation-only record
        write_manifest(target,data)

def super_blocks(args,B):
    manifests=pathlib.Path("seed-production-manifest");logdir=manifests/"logs"
    for k in range(args.first,args.stop):
        group=args.super_group; first=k*group; last=min(BLOCKS,first+group)
        leaves=[]
        for j in range(first,last):
            n=f"SeedProdP3Bitmap{j:04d}"
            m=json.loads((manifests/(n+".json")).read_text())
            assert m.get("build",{}).get("exit")==0 and m["offset"]==j*BITWIDTH
            assert m["bitmap_source_sha256"]==sha(pathlib.Path("Kourovka")/(n+".lean"))
            leaves.append((n,m["offset"],m["width"]))
        name=f"SeedProdP3Super{k:04d}" if group==SUPER else f"SeedProdP3SuperTest{group}B{k:04d}"
        target=manifests/(name+".json")
        if target.exists():
            old=json.loads(target.read_text())
            assert old["children"]==[n for n,_,_ in leaves]
            if args.build and completed(old,name,[(name,old["source_sha256"])]):
                print(name,"checkpoint verified",flush=True);continue
            if not args.build and old.get("build",{}).get("exit")==0:continue
        imports=[f"import Kourovka.{n}" for n,_,_ in leaves]+["import Kourovka.SeedPackedEntries"]
        lines=imports+[f"namespace Kourovka1599.Bridge.{name}","set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
        def join(l,r):
            if l==r:
                n,off,w=leaves[l]; return (f"Kourovka1599.Bridge.{n}.raw",f"Kourovka1599.Bridge.{n}.raw_sound",off,w)
            m=(l+r)//2
            a,ha,off,wa=join(l,m);b,hb,offb,wb=join(m+1,r)
            assert off+wa==offb
            n=f"raw_{l}_{r}"; h=f"sound_{l}_{r}"; e=f"eq_{l}_{r}"
            val=(B>>off)&((1<<(wa+wb))-1)
            lines.append(f"def {n} : Nat := {hex(val)}")
            lines.append(f"theorem {e} : {n} = {a} ||| ({b} <<< {wa}) := by decide +kernel")
            base=BMIN+off
            lines.append(f"theorem {h} (j : Nat) (hj : {n}.testBit j = true) : Nat.Prime (12*({base}+j)+1) ∧ 170*{X} ≤ 100*(12*({base}+j)+1) ∧ 12*({base}+j)+1 < 2*{X} := by\n  rw [{e}] at hj\n  exact concatPrimeMasks_sound (X := {X}) (bmin := {base}) (W := {wa}) {ha} {hb} j hj")
            return n,h,off,wa+wb
        raw,hs,off,w=join(0,len(leaves)-1);base=BMIN+off
        lines += [f"def raw : Nat := {raw}",f"theorem raw_sound (j : Nat) (hj : raw.testBit j = true) : Nat.Prime (12*({base}+j)+1) ∧ 170*{X}≤100*(12*({base}+j)+1) ∧ 12*({base}+j)+1<2*{X} := {hs} j hj",
          "#print axioms raw_sound",f"end Kourovka1599.Bridge.{name}"]
        out=pathlib.Path("Kourovka")/(name+".lean");put(out,"\n".join(lines)+"\n")
        data=dict(super=k,offset=off,base=base,width=w,source_sha256=sha(out),children=[n for n,_,_ in leaves])
        if args.build:data["build"]=build(name,logdir)
        write_manifest(manifests/(name+".json"),data)
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("mode",choices=["p3","super"])
    ap.add_argument("--first",type=int,default=0);ap.add_argument("--stop",type=int,required=True)
    ap.add_argument("--build",action="store_true");ap.add_argument("--super-group",type=int,default=SUPER);args=ap.parse_args()
    assert args.super_group>0
    bm=pathlib.Path("seed-bitset-p3-mask.bin")
    assert sha(bm)==EXPECTED_B and sha(pathlib.Path("seed-bitset-p2-4096.json"))==EXPECTED_A
    B=int.from_bytes(bm.read_bytes(),"little");assert B.bit_length()<=N
    assert B.bit_count()==1118129
    assert 0<=args.first<args.stop<=(BLOCKS if args.mode=="p3" else (BLOCKS+args.super_group-1)//args.super_group)
    print("p3 bits",N,"blocks",BLOCKS,"mode",args.mode,"requested",args.first,args.stop)
    (p3_blocks if args.mode=="p3" else super_blocks)(args,B)
