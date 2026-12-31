"""Generate resumable Lean modules for real Pocklington lanes.
Untrusted producer: each prime/cluster/band/overlap is checked by Lean.
Run from lean-prep with original production run mounted read-only.
A lane directory has exact config.json, chunk_%08d.jsonl.gz, result.json.
Example: python production_lean_lane.py /path/run/stage1/lane5 --stage 1 --build
For a bounded pilot, --only-chunk 0. No conclusion about unbuilt chunks.
"""
from pathlib import Path
import argparse, gzip, json, hashlib, time, subprocess
from primecert_adapter import cert_for

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def put(path, body):
    path.parent.mkdir(parents=True,exist_ok=True)
    new=body.encode()
    if path.exists() and path.read_bytes()!=new:
        raise RuntimeError("refuse overwrite differing proof source: "+str(path))
    if not path.exists():
        tmp=path.with_suffix(path.suffix+".tmp")
        tmp.write_bytes(new);tmp.replace(path)
    return sha(path)
def load_rows(path,config_sha,i,previous):
    with gzip.open(path,'rt') as f:
        meta=json.loads(next(f))
        assert meta["config_sha256"]==config_sha and meta["index"]==i
        if previous is not None: assert meta["previous_sha256"]==previous
        rows=[json.loads(line) for line in f if line.strip()]
    assert rows
    return rows,meta
def params(stage,c):
    X,P,m,M,r,K,A,H,coeff=(int(c[k]) for k in ("X","P","m","M","r","L","A","H","c"))
    assert X==300000000 and M%m==0 and (r-1)%m==0
    expected={
        1:(2000000000000,4,8,9,38*147000000,38*213000000,323,{1,5}),
        2:(680000000000000000,12,228,5,54036062985,161506493353797,136,{1,13,25,37,49}),
        3:(120000000000000000000000,4,76,1,60836151385,7706771649447389981,68,{1,5,41,45}),
    }[stage]
    assert (P,m,M,K,A,H,coeff)==expected[:7] and r in expected[7], (stage,c,expected)
    return X,P,m,M//m,(r-1)//m,K,A,H,coeff

def generate_leaf(name,rows,param):
    X,P,m,M,r,K,A,H,c=param
    pr=name+"Primes"; of=name+"Offers"
    ps=[[int(p["n"]) for p in row] for row in rows]
    assert all(len(z)==K and len(set(z))==K and max(z)-min(z)<X and
      all(p==m*((p-1)//m)+1 and (p-1)//m%M==r and 2*X<=p<=P for p in z) for z in ps)
    allcerts={int(p["n"]):p for row in rows for p in row}
    prime_text="import PrimeCert\nnamespace Kourovka1599."+pr+"\n\n"+"\n".join(cert_for(z) for z in allcerts.values())+"\nend Kourovka1599."+pr+"\n"
    psha=put(Path("Kourovka/Production")/(pr+".lean"),prime_text)
    pstr=" ".join(map(str,param))
    bounds=[(min(z),max(z),(min(z)-1)//m,(max(z)-1)//m) for z in ps]
    lo=[A+c*z[3] for z in bounds]; hi=[H+c*z[2] for z in bounds]
    lines=[f"import Kourovka.Production.{pr}","import Kourovka.BridgeClusterCheck",f"namespace Kourovka1599.Bridge.{of}","set_option maxHeartbeats 0",""]
    def emit(l,rr):
        n=f"offer_{l}_{rr}"
        if l==rr:
            z=ps[l]; pmin,pmax,al,au=bounds[l]
            proofs=", ".join("Kourovka1599."+pr+".pilot_prime_"+str(p) for p in z)
            plist=", ".join(map(str,z))
            lines.append(f"theorem {n} : LaneOffers {pstr} {lo[l]} {hi[rr]} := by\n  exact cluster_single_offer (checkedCluster {X} {P} {m} {M} {r} {K} {pmin} {pmax} {al} {au} [{plist}] (by decide) (by decide) (by simp [{proofs}]) (by decide) (by decide))\n")
        else:
            j=(l+rr)//2
            x=emit(l,j);y=emit(j+1,rr)
            assert lo[j+1]<=hi[j]+1
            lines.append(f"theorem {n} : LaneOffers {pstr} {lo[l]} {hi[rr]} :=\n  lane_offers_adjacent (by decide) {x} {y}\n")
        return n
    root=emit(0,len(rows)-1)
    lines += [f"#print axioms {root}",f"end Kourovka1599.Bridge.{of}"]
    osha=put(Path("Kourovka/Production")/(of+".lean"),"\n".join(lines)+"\n")
    return dict(module=of,theorem=f"Kourovka1599.Bridge.{of}.{root}",low=lo[0],high=hi[-1],
                source_sha256=osha,prime_source_sha256=psha,rows=len(rows),primes=len(allcerts))

def generate_join(name,children,param):
    assert children
    pstr=" ".join(map(str,param))
    lines=[f"import Kourovka.Production.{k['module']}" for k in children]+[f"namespace Kourovka1599.Bridge.{name}","set_option maxHeartbeats 0",""]
    def emit(l,r):
        if l==r:return children[l]["theorem"]
        mid=(l+r)//2; x=emit(l,mid); y=emit(mid+1,r)
        n=f"offer_{l}_{r}"
        assert children[mid+1]["low"]<=children[mid]["high"]+1
        lines.append(f"theorem {n} : LaneOffers {pstr} {children[l]['low']} {children[r]['high']} :=\n  lane_offers_adjacent (by decide) {x} {y}\n")
        return n
    root=emit(0,len(children)-1)
    # Stable name for assembly.
    lines.append(f"theorem whole : LaneOffers {pstr} {children[0]['low']} {children[-1]['high']} := {root}")
    lines += ["#print axioms whole",f"end Kourovka1599.Bridge.{name}"]
    s=put(Path("Kourovka/Production")/(name+".lean"),"\n".join(lines)+"\n")
    return dict(module=name,theorem=f"Kourovka1599.Bridge.{name}.whole",low=children[0]["low"],high=children[-1]["high"],source_sha256=s,children=[k["module"] for k in children])

def build(module,logdir):
    logdir.mkdir(parents=True,exist_ok=True)
    # Lake rechecks dependency traces on resume. Previous exit data retained.
    path=logdir/(module+".log")
    if path.exists(): path=logdir/(module+f".{int(time.time())}.log")
    t=time.monotonic()
    with path.open("w") as f: rc=subprocess.run(["lake","build","Kourovka.Production."+module],stdout=f,stderr=subprocess.STDOUT).returncode
    print(module,"exit",rc,"wall",round(time.monotonic()-t,3),"log",str(path),flush=True)
    if rc: raise RuntimeError("build failed; preserve log and resume without changing sources")
    return {"exit":rc,"log":str(path),"wall":time.monotonic()-t,"log_sha256":sha(path)}

def checkpoint(path, data):
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data,indent=2)+"\n")
    tmp.replace(path)

def evidence(meta):
    """Only resume a module when original source/log hashes match and Lake
    independently confirms its build trace is current. Missing artifacts
    lead to rebuild, not a claim of success."""
    info=meta.get("build",{})
    if info.get("exit")!=0:return False
    log=Path(info["log"])
    source=Path("Kourovka/Production")/(meta["module"]+".lean")
    assert log.is_file() and sha(log)==info["log_sha256"], log
    assert source.is_file() and sha(source)==meta["source_sha256"], source
    if "prime_source_sha256" in meta:
        prime=source.with_name(source.name.replace("Offers.lean","Primes.lean"))
        assert prime.is_file() and sha(prime)==meta["prime_source_sha256"],prime
    return all(evidence(x) for x in meta.get("leaves",[]))

def completed(meta):
    if not evidence(meta):return False
    return subprocess.run(["lake","--no-build","build","Kourovka.Production."+meta["module"]],
                          stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("lane",type=Path);ap.add_argument("--stage",type=int,required=True)
    ap.add_argument("--leaf-rows",type=int,default=128);ap.add_argument("--only-chunk",type=int)
    ap.add_argument("--build",action="store_true");ap.add_argument("--tag",default="")
    ap.add_argument("--first-chunk",type=int,default=0)
    ap.add_argument("--stop-chunk",type=int)
    ap.add_argument("--join-only",action="store_true")
    args=ap.parse_args(); lane=args.lane; stage=args.stage
    assert args.leaf_rows>0
    config=lane/"config.json";c=json.loads(config.read_text());cs=sha(config);param=params(stage,c)
    tag=f"ProdS{stage}L{int(c['r'])}{args.tag}"
    outdir=Path("production-lean-manifest")/tag; outdir.mkdir(parents=True,exist_ok=True)
    allchunks=sorted(lane.glob("chunk_*.jsonl.gz"))
    prev="0"*64; chunks=[]; total=0; countp=0; raw_hashes=[]
    stop=len(allchunks) if args.stop_chunk is None else args.stop_chunk
    assert 0<=args.first_chunk<stop<=len(allchunks)
    if args.join_only:
        assert args.build and args.only_chunk is None and args.first_chunk==0 and stop==len(allchunks)
    partial=args.only_chunk is not None or args.first_chunk!=0 or stop!=len(allchunks)
    for path in allchunks:
        i=int(path.name.split("_")[1].split(".")[0])
        assert i==len(raw_hashes)
        rows,meta=load_rows(path,cs,i,prev)
        actual=sha(path);raw_hashes.append(actual);prev=actual
        total+=len(rows);countp+=sum(len(z) for z in rows)
        if args.only_chunk is not None and i!=args.only_chunk: continue
        if not args.first_chunk<=i<stop:continue
        name=f"{tag}C{i:05d}"
        cpath=outdir/(name+".json")
        if cpath.is_file():
            old=json.loads(cpath.read_text())
            assert old["raw_sha256"]==actual and old["config_sha256"]==cs and old["index"]==i
            assert old["previous_sha256"]==meta["previous_sha256"]
            if args.build and completed(old):
                print(name,"checkpoint verified",flush=True);chunks.append(old);continue
        if args.join_only:raise RuntimeError("missing/stale completed chunk: "+str(cpath))
        leaves=[]
        for off in range(0,len(rows),args.leaf_rows):
            leafname=f"{name}B{off//args.leaf_rows:03d}"
            lpath=outdir/(leafname+".json")
            if lpath.is_file():
                old=json.loads(lpath.read_text())
                assert old["raw_sha256"]==actual and old["config_sha256"]==cs and old["row_offset"]==off
                assert old["rows"]==min(args.leaf_rows,len(rows)-off)
                if args.build and completed(old):
                    print(leafname,"checkpoint verified",flush=True);leaves.append(old);continue
            leaf=generate_leaf(leafname,rows[off:off+args.leaf_rows],param)
            leaf.update(raw_sha256=actual,config_sha256=cs,row_offset=off)
            if args.build:leaf["build"]=build(leaf["module"],outdir/"logs")
            checkpoint(lpath,leaf)
            leaves.append(leaf)
        root=generate_join(name,leaves,param)
        if args.build:root["build"]=build(root["module"],outdir/"logs")
        root.update(index=i,raw_sha256=actual,config_sha256=cs,previous_sha256=meta["previous_sha256"],leaves=leaves)
        checkpoint(cpath,root)
        chunks.append(root)
    assert chunks
    if partial:
        print("bounded chunk range only",tag,args.only_chunk,args.first_chunk,stop);return
    result=json.loads((lane/"result.json").read_text())
    assert int(result["clusters"])==total and int(result["certs"])==countp and int(result["chunks"])==len(chunks)
    assert result["last_sha256"]==raw_hashes[-1]
    joined=generate_join(tag+"Complete",chunks,param)
    assert joined["low"]==int(result["low"]) and joined["high"]==int(result["high"])
    if args.build: joined["build"]=build(joined["module"],outdir/"logs")
    joined.update(raw_sha256=raw_hashes,config_sha256=cs,total_clusters=total,total_primes=countp)
    checkpoint(outdir/"complete.json",joined)
    print("lane",tag,"rows",total,"certs",countp,"interval",joined["low"],joined["high"],flush=True)
if __name__=="__main__":main()
