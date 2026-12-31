"""R11/F5 finite ladder: exact recursive-primality witness generation.
No claim on the analytic threshold. Requires certified seed minimum. Each lane
stores deterministic compressed JSONL chunks, each with SHA256 in the header of
the next chunk; restart verifies and reuses prior complete chunks. Separate
verifier checks every primality proof, inequality, and coverage endpoint.
"""
import argparse, concurrent.futures as cf, functools, gzip, hashlib, json, os, sys, time
from pathlib import Path
from math import gcd,isqrt,prod
from sympy import isprime,factorint
D=38
def die(msg): raise RuntimeError(msg)
def trial(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
@functools.lru_cache(maxsize=32768)
def proof(n):
    if n<10000:
        if not trial(n):die('trial failed')
        return {'n':str(n)}
    f=factorint(n-1)
    F=1; out=[]
    for q,e in sorted(f.items(),reverse=True):
        q,e=int(q),int(e); sub=proof(q)
        a=next((a for a in range(2,1000) if pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1),None)
        if a is None:die(f'missing Pocklington witness {n} {q}')
        F*=q**e;out.append([str(q),str(e),str(a),sub])
        if F*F>n:break
    if F*F<=n or (n-1)%F:die('factorization failed')
    return {'n':str(n),'factors':out}
def digest(b):return hashlib.sha256(b).hexdigest()
def stable(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def atomic(path,data):
    tmp=path.with_suffix(path.suffix+'.tmp')
    with open(tmp,'wb') as f:
        f.write(data);f.flush();os.fsync(f.fileno())
    os.replace(tmp,path)
def ascending(start,cap,M,r,size,X):
    p=start+(r-start)%M; a=[]
    while p<=cap:
        if isprime(p):
            a.append(p)
            while a and a[-1]-a[0]>=X:a.pop(0)
            if len(a)==size:return a
        p+=M
    die('initial cluster missing')
def descending(end,lo,M,r,size,X):
    p=end-(end-r)%M;a=[]
    while p>=lo:
        if isprime(p):
            a.append(p)
            if a[0]-a[-1]>=X:die('cluster diameter exceeds X')
            if len(a)==size:return a[::-1]
        p-=M
    die('next cluster missing')
def row_check(cur,prev,cfg):
    X,A,H,m,c,M,r,P,L=(int(cfg[k]) for k in ('X','A','H','m','c','M','r','P','L'))
    thr=m*((H-A-2*D)//c)
    if len(cur)!=L or cur!=sorted(set(cur)) or cur[0]<2*X or cur[-1]>P or cur[-1]-cur[0]>=X:die('cluster shape')
    if any((p-r)%M or (p-1)%m for p in cur):die('cluster congruence')
    if prev is not None and (cur[0]<=prev[0] or cur[-1]-prev[0]>thr):die('cluster gap')
def lane(job):
    cfg,folder,chunk_size=job; p=Path(folder);p.mkdir(parents=True,exist_ok=True)
    cfg_bytes=stable(cfg);cfg_path=p/'config.json'
    if cfg_path.exists():
        if cfg_path.read_bytes()!=cfg_bytes:die('changed lane config')
    else:atomic(cfg_path,cfg_bytes)
    X,A,H,m,c,M,r,P,L=(int(cfg[k]) for k in ('X','A','H','m','c','M','r','P','L'))
    thr=m*((H-A-2*D)//c)
    if thr<=0:die('insufficient incoming width')
    prev=None;first=None;total=0;seq=0;prior='0'*64
    for path in sorted(p.glob('chunk_*.jsonl.gz')):
        if path.name!=f'chunk_{seq:08d}.jsonl.gz':die('missing chunk sequence')
        raw=path.read_bytes();lines=gzip.decompress(raw).splitlines();header=json.loads(lines[0])
        if header!={'config_sha256':digest(cfg_bytes),'index':seq,'previous_sha256':prior}:die('chunk header mismatch')
        if len(lines)<2:die('empty chunk')
        for line in lines[1:]:
            rec=json.loads(line);cur=[int(item['n']) for item in rec]
            row_check(cur,prev,cfg)
            if first is None:first=cur
            prev=cur;total+=1
        seq+=1;prior=digest(raw)
    t=time.monotonic(); buf=[]
    def flush():
        nonlocal buf,seq,prior
        if not buf:return
        head=stable({'config_sha256':digest(cfg_bytes),'index':seq,'previous_sha256':prior})
        raw=gzip.compress(b'\n'.join([head]+buf)+b'\n',compresslevel=3,mtime=0)
        path=p/f'chunk_{seq:08d}.jsonl.gz'
        if path.exists():die('refuse overwrite')
        atomic(path,raw)
        if digest(path.read_bytes())!=digest(raw):die('readback SHA mismatch')
        prior=digest(raw);seq+=1;buf=[]
    while prev is None or prev[0]+thr<P:
        cur=ascending(2*X,P,M,r,L,X) if prev is None else descending(prev[0]+thr,prev[0]+1,M,r,L,X)
        row_check(cur,prev,cfg)
        rec=[proof(q) for q in cur];buf.append(stable(rec))
        if first is None:first=cur
        prev=cur;total+=1
        if len(buf)>=chunk_size:
            flush()
            if seq%20==0:print(f'lane {M}/{r}: {total} clusters, p={prev[0]}, elapsed={time.monotonic()-t:.1f}s',flush=True)
    flush()
    result=dict(low=str(A+c*((first[-1]-1)//m)),high=str(H+c*((prev[0]-1)//m)),clusters=total,certs=total*L,first=[str(v) for v in first],last=[str(v) for v in prev],chunks=seq,last_sha256=prior)
    atomic(p/'result.json',stable(result));return result
def main():
    ap=argparse.ArgumentParser();ap.add_argument('folder');ap.add_argument('--X',type=int,default=300000000);ap.add_argument('--seed-min',type=int,required=True);ap.add_argument('--workers',type=int,default=8);ap.add_argument('--chunk',type=int,default=256);ap.add_argument('--pilot',action='store_true');args=ap.parse_args()
    X=args.X;U=(49*X+99)//100;V=71*X//100
    Ps=(3000000,10000000000,10000000000000) if args.pilot else (2000000000000,680000000000000000,120000000000000000000000)
    if args.pilot and X!=100000:die('pilot X')
    if not args.pilot and X!=300000000:die('production X')
    # Require strict bad-base-pair bound; verify b<=2 via exact products.
    if not max(Ps)<X**3:die('b<=2 not available')
    basebad=0;pp=prod(Ps)
    while pp>=X: pp//=X;basebad+=1
    if args.seed_min<=basebad:die('seed bound insufficient')
    A,H=38*U,38*V
    stages=[(4,323,8,[1,5],9),(12,136,228,[1,13,25,37,49],5),(4,68,76,[1,5,41,45],1)]
    root=Path(args.folder);root.mkdir(parents=True,exist_ok=True)
    cfg={'X':str(X),'U':str(U),'V':str(V),'seed_min':str(args.seed_min),'Ps':[str(p) for p in Ps],'target':str(2*10**24),'basebad':str(basebad),'pilot':args.pilot}
    manifest_path=root/'global_config.json'
    if manifest_path.exists() and manifest_path.read_bytes()!=stable(cfg):die('global config changed')
    if not manifest_path.exists():atomic(manifest_path,stable(cfg))
    result=[]
    for j,(m,c,M,rs,L) in enumerate(stages):
        jobs=[]
        for r in rs:
            lane_cfg={k:str(v) for k,v in dict(X=X,A=A,H=H,m=m,c=c,M=M,r=r,P=Ps[j],L=L).items()}
            jobs.append((lane_cfg,str(root/f'stage{j+1}'/f'lane{r}'),args.chunk))
        with cf.ProcessPoolExecutor(max_workers=min(args.workers,len(jobs))) as pool: rows=list(pool.map(lane,jobs))
        A=max(int(a['low']) for a in rows);H=min(int(a['high']) for a in rows)
        if A>H:die('empty stage')
        stage={'A':str(A),'H':str(H),'rows':rows};result.append(stage)
        atomic(root/f'stage{j+1}_summary.json',stable(stage))
        print('stage',j+1,'A,H',A,H,'certs',sum(a['certs'] for a in rows),flush=True)
    lo,hi=A+9410,H+9410
    out={'stages':result,'GNU_interval':[str(lo),str(hi)],'coverage':lo<=113341017634 and hi>=2*10**24-1}
    atomic(root/'final.json',stable(out))
    print('GNU_interval',lo,hi,'coverage',out['coverage'],flush=True)
    if not args.pilot and not out['coverage']:die('target coverage not reached')
if __name__=='__main__':main()
