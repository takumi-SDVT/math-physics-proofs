"""Regenerate one F5 chunk's Lean sources with the fixed production_lean_lane.py, without building."""
import sys,os,json,hashlib,gzip
from pathlib import Path
gen,lane,stage,idx,out=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),int(sys.argv[3]),int(sys.argv[4]),Path(sys.argv[5]).resolve()
sys.path.insert(0,str(gen)); import production_lean_lane as G
cfg=lane/'config.json'; c=json.loads(cfg.read_text()); cs=G.sha(cfg); param=G.params(stage,c)
p=lane/f'chunk_{idx:08d}.jsonl.gz'
with gzip.open(p,'rt') as f: meta=json.loads(next(f))
rows,meta=G.load_rows(p,cs,idx,meta['previous_sha256'])
out.mkdir(parents=True,exist_ok=True); os.chdir(out)
tag=f"ProdS{stage}L{int(c['r'])}"; name=f"{tag}C{idx:05d}"; leaves=[]
for off in range(0,len(rows),128):
    lf=G.generate_leaf(f"{name}B{off//128:03d}",rows[off:off+128],param); lf.update(raw_sha256=G.sha(p),config_sha256=cs,row_offset=off); leaves.append(lf)
root=G.generate_join(name,leaves,param)
print(json.dumps({'chunk':name,'config_sha256':cs,'raw_sha256':G.sha(p),'root':root['source_sha256'],'leaves':[(l['module'],l['source_sha256'],l['prime_source_sha256']) for l in leaves]}))
