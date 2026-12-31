"""Emit the R8 production sources exactly as r8_independent_production.py does, without compiling."""
import sys,pathlib,hashlib,tempfile,json
gen=pathlib.Path(sys.argv[1]).resolve(); out=pathlib.Path(sys.argv[2]).resolve(); out.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(gen))
import r8_independent_production as P
from gen_r8_independent_range import emit
lo0,hi0,width=1,P.N,4096
dag=(gen/'R8DAG.lean').read_bytes(); rng=(gen/'R8Range.lean').read_bytes()
assert hashlib.sha256(dag).hexdigest()==P.DAG_SHA and hashlib.sha256(rng).hexdigest()==P.RANGE_SHA
src={}
src['R8DAG']=b'module\npublic import Init\n@[expose] public section\n'+dag
src['R8Range']=b"module\n"+rng.replace(b"import R8DAG\n",b"public import R8DAG\n@[expose] public section\n",1)
X,Y,U,V,ops,W=P.load_input(gen/'r8-pilot.tsv')
ls=[(lo,min(lo+width-1,hi0),f"Range{j:04d}") for j,lo in enumerate(range(lo0,hi0+1,width))]
for j,(lo,hi,name) in enumerate(ls):
    with tempfile.TemporaryDirectory() as td:
        p=pathlib.Path(td)/(name+".lean"); emit(p,lo,hi,X,Y,U,V,ops,W[lo-1:hi]); (out/(name+'.lean')).write_bytes(p.read_bytes())
lev=0
while len(ls)>1:
    o=[]
    for j in range(0,len(ls),2):
        if j+1==len(ls): o.append(ls[j]); continue
        lo,mid,a=ls[j];lo2,hi,b=ls[j+1];assert mid+1==lo2
        name=f"Join{lev:02d}_{j//2:04d}"
        s=(f"module\npublic import {a}\npublic import {b}\nopen R8DAG\nnamespace {name}\n"
           f"public theorem covered : ∀ k, {lo} ≤ k → k < {lo}+{hi-lo+1} → ValueReach k := "
           f"rangeJoin {lo} {mid-lo+1} {hi-mid} {a}.covered {b}.covered\n#print axioms covered\nend {name}\n")
        src[name]=s.encode(); o.append((lo,hi,name))
    ls=o;lev+=1
lo,hi,name=ls[0]
src['R8Production']=(f"module\npublic import {name}\nopen R8DAG\nnamespace R8Production\n"
   f"public theorem covered : ∀ k, {lo} ≤ k → k < {hi+1} → ValueReach k := {name}.covered\n"
   "#print axioms covered\nend R8Production\n").encode()
for n,b in src.items(): (out/(n+'.lean')).write_bytes(b)
man={p.stem:{'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in sorted(out.glob('*.lean'))}
(out.parent/'r8-sources-manifest.json').write_text(json.dumps(man,indent=1)+'\n')
print('files',len(man),'bytes',sum(v['bytes'] for v in man.values()),'top',name)
