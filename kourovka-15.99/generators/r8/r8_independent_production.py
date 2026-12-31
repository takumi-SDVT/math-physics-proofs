"""Checkpointed pure-Lean R8 arithmetic production using independent private-row value intervals.
The proof generator is untrusted. Every source is checked by lean and leanchecker; only
the actual theorem `covered` is exported. No mathlib, no native_decide, no group semantics.
Default is plan-only. --execute is explicit; --lo/--hi may restrict to a genuine pilot.
"""
from array import array
from concurrent.futures import ThreadPoolExecutor
import argparse, hashlib, json, os, pathlib, shutil, subprocess, tempfile, time
from gen_r8_independent_range import emit

EXPECTED="e25fe328b83166daa65b25e28a4a198d4a5581fcff0041098ed5019f322dae65"
DAG_SHA="4b10b99669978589a9c85a7cc8920067ba0e81dc6b311b2f671cbf72b9a134cb"
RANGE_SHA="bbbe88fa853149a84477fe74eef09cfb0232a517d0925d37e0c87d46f32cdb76"
N=1621131; M=3134517
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def atomic(p,data):
    tmp=p.with_suffix(p.suffix+".tmp")
    tmp.write_bytes(data);os.replace(tmp,p)
def jsonbytes(d):return (json.dumps(d,sort_keys=True,indent=2)+"\n").encode()
def load_input(src):
    assert sha(src)==EXPECTED, "unexpected canonical TSV SHA"
    X,Y,U,V=array('I'),array('I'),array('I'),array('I');ops=bytearray()
    with src.open() as f:
        mg,n,m=f.readline().split();assert (mg,int(n),int(m))==("R8-DAG-v1",N,M)
        for i in range(M):
            op,x,y,a,b=map(int,f.readline().split())
            assert (i==0 and (op,x,y,a,b)==(0,0,0,1,1)) or (op in (1,2,3,4,5,15) and 0<=x<i and 0<=y<i and a>0)
            X.append(x);Y.append(y);U.append(a);V.append(b);ops.append(op)
        assert f.readline().strip()=="WITNESSES"
        W=array("I")
        for k in range(1,N+1):
            i=int(f.readline());assert i<M and U[i]==k;W.append(i)
        assert not f.read().strip()
    return X,Y,U,V,ops,W

class Runner:
    def __init__(self,a):
        self.a=a;self.out=a.out.resolve();self.out.mkdir(parents=True,exist_ok=True)
        self.attempts=self.out/"attempts";self.attempts.mkdir(exist_ok=True)
        self.ver=subprocess.check_output(["lean","--version"],text=True).strip()
        assert "version 4.35.0" in self.ver and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in self.ver
        self.settings={"format":"r8-independent-range-v1","canonical_sha":EXPECTED,"lean_version":self.ver,
                       "lo":a.lo,"hi":a.hi,"width":a.width,"dag_sha":DAG_SHA,"range_sha":RANGE_SHA}
        assert sha(a.dag)==DAG_SHA and sha(a.range)==RANGE_SHA
        assert sha(a.tsv)==EXPECTED
        plan=self.out/"plan.json"
        if plan.exists():assert json.loads(plan.read_text())==self.settings,"mismatched checkpoint plan"
        else:atomic(plan,jsonbytes(self.settings))
    def source(self,name,data):
        p=self.out/(name+".lean")
        if p.exists(): assert p.read_bytes()==data, f"source mismatch {name}"
        else:atomic(p,data)
        return p
    def marker(self,name):return self.out/(name+".checkpoint.json")
    def checked(self,name,deps):
        m=self.marker(name)
        if not m.exists():return None
        d=json.loads(m.read_text())
        assert d["settings"]==self.settings and d["name"]==name and d["deps"]==deps
        assert d["exit_lean"]==0 and d["exit_leanchecker"]==0
        p=self.out/(name+".lean");assert sha(p)==d["source_sha"]
        assert sha(self.out/(name+".build.log"))==d["log_sha"]
        for k,v in d["artifacts"].items(): assert sha(self.out/k)==v
        return sha(m)
    def compile(self,name,depnames):
        deps={n:sha(self.marker(n)) for n in depnames}
        old=self.checked(name,deps)
        if old is not None:
            print("RESUME",name,old,flush=True);return old
        src=self.out/(name+".lean"); assert src.exists()
        leftover=[self.out/(name+s) for s in (".olean",".olean.private",".olean.server",".build.log")]
        if any(f.exists() for f in leftover):
            orphan=pathlib.Path(tempfile.mkdtemp(prefix=name+"-orphan-",dir=self.attempts))
            for f in leftover:
                if f.exists():os.replace(f,orphan/f.name)
        tmp=pathlib.Path(tempfile.mkdtemp(prefix=name+"-",dir=self.attempts))
        env=dict(os.environ);env["LEAN_PATH"]=str(tmp)+os.pathsep+str(self.out)
        log=tmp/(name+".build.log");start=time.monotonic()
        def run(cmd,f):
            f.write(("$ "+" ".join(map(str,cmd))+"\n").encode());f.flush()
            t=time.monotonic()
            r=subprocess.run(cmd,cwd=self.out,env=env,stdout=f,stderr=subprocess.STDOUT)
            f.write((f"exit={r.returncode} elapsed={time.monotonic()-t:.3f}\n").encode());f.flush()
            return r.returncode
        with log.open("wb") as f:
            r1=run(["lean","-o",str(tmp/(name+".olean")),str(src)],f)
            r2=run(["leanchecker",name],f) if r1==0 else -1
        if r1 or r2:
            raise RuntimeError(f"{name}: lean={r1} leanchecker={r2}, preserved attempt {tmp}")
        artifacts={}
        for suffix in (".olean",".olean.private",".olean.server"):
            art=tmp/(name+suffix);assert art.exists(),f"missing module artifact {art}"
            artifacts[art.name]=sha(art)
        # Marker is published last; no partial output is treated as verified.
        for k in artifacts:os.replace(tmp/k,self.out/k)
        os.replace(log,self.out/log.name)
        d={"settings":self.settings,"name":name,"deps":deps,"source_sha":sha(src),"exit_lean":r1,
           "exit_leanchecker":r2,"artifacts":artifacts,"log_sha":sha(self.out/log.name),
           "elapsed_sec":round(time.monotonic()-start,3)}
        atomic(self.marker(name),jsonbytes(d))
        print("PASS",name,d["elapsed_sec"],"publicBytes",(self.out/(name+".olean")).stat().st_size,flush=True)
        return sha(self.marker(name))
    def base(self):
        d=b'module\npublic import Init\n@[expose] public section\n'+self.a.dag.read_bytes()
        self.source("R8DAG",d);self.compile("R8DAG",[])
        r=self.a.range.read_bytes().replace(b"import R8DAG\n",b"public import R8DAG\n@[expose] public section\n",1)
        self.source("R8Range",b"module\n"+r);self.compile("R8Range",["R8DAG"])
    def leaf(self,j,lo,hi,arrays):
        name=f"Range{j:04d}"
        if self.marker(name).exists():
            self.compile(name,["R8Range"]);return (lo,hi,name)
        # Write temporary source, compare any existing incomplete source exactly.
        X,Y,U,V,ops,W=arrays
        with tempfile.TemporaryDirectory(dir=self.attempts,prefix="gen-") as td:
            p=pathlib.Path(td)/(name+".lean")
            emit(p,lo,hi,X,Y,U,V,ops,W[lo-1:hi])
            self.source(name,p.read_bytes())
        self.compile(name,["R8Range"]);return (lo,hi,name)
    def join(self,intervals):
        lev=0;ls=intervals
        while len(ls)>1:
            out=[]
            for j in range(0,len(ls),2):
                if j+1==len(ls):out.append(ls[j]);continue
                lo,mid,a=ls[j];lo2,hi,b=ls[j+1];assert mid+1==lo2
                name=f"Join{lev:02d}_{j//2:04d}"
                s=(f"module\npublic import {a}\npublic import {b}\nopen R8DAG\nnamespace {name}\n"
                   f"public theorem covered : ∀ k, {lo} ≤ k → k < {lo}+{hi-lo+1} → ValueReach k := "
                   f"rangeJoin {lo} {mid-lo+1} {hi-mid} {a}.covered {b}.covered\n#print axioms covered\nend {name}\n")
                self.source(name,s.encode());self.compile(name,[a,b]);out.append((lo,hi,name))
            ls=out;lev+=1
        lo,hi,name=ls[0];assert (lo,hi)==(self.a.lo,self.a.hi)
        s=(f"module\npublic import {name}\nopen R8DAG\nnamespace R8Production\n"
           f"public theorem covered : ∀ k, {lo} ≤ k → k < {hi+1} → ValueReach k := {name}.covered\n"
           "#print axioms covered\nend R8Production\n")
        self.source("R8Production",s.encode());self.compile("R8Production",[name])
        print("FINAL_KERNEL_PASS",lo,hi,"manifest",sha(self.marker("R8Production")),flush=True)

def main():
    p=argparse.ArgumentParser()
    for arg in ("tsv","dag","range","out"):p.add_argument("--"+arg,type=pathlib.Path,required=True)
    p.add_argument("--lo",type=int,default=1);p.add_argument("--hi",type=int,default=N)
    p.add_argument("--width",type=int,default=4096);p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--first",type=int,default=0);p.add_argument("--stop",type=int)
    p.add_argument("--execute",action="store_true");p.add_argument("--join-only",action="store_true")
    a=p.parse_args();assert 1<=a.lo<=a.hi<=N and a.width>0 and 1<=a.jobs<=8
    ls=[(lo,min(lo+a.width-1,a.hi),f"Range{j:04d}") for j,lo in enumerate(range(a.lo,a.hi+1,a.width))]
    end=len(ls) if a.stop is None else a.stop;assert 0<=a.first<=end<=len(ls)
    print("PLAN",a.lo,a.hi,"leaves",len(ls),"selected",a.first,end,"jobs",a.jobs,flush=True)
    if not a.execute:return
    r=Runner(a);r.base()
    if not a.join_only:
        arrays=load_input(a.tsv)
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            futures=[ex.submit(r.leaf,j,ls[j][0],ls[j][1],arrays) for j in range(a.first,end)]
            for f in futures:f.result()
    if all(r.marker(n).exists() for _,_,n in ls):
        for _,_,n in ls:r.compile(n,["R8Range"])
        r.join(ls)
    else:
        assert not a.join_only, "missing leaf checkpoint"
        print("PARTIAL_NO_FINAL",sum(r.marker(n).exists() for _,_,n in ls),"/",len(ls),flush=True)
if __name__=="__main__":main()
