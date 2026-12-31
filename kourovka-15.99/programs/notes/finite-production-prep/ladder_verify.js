// Independent verifier: no Sympy, probabilistic primality tests, or generator import.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),zlib=require('zlib');
const root=process.argv[2];if(!root)throw Error('usage: node ladder_verify.js folder');
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
function pow(a,e,m){let r=1n;for(;e;e>>=1n,a=a*a%m)if(e&1n)r=r*a%m;return r}
let nodes=0, certificates=0;
function prime(c){
 let n=BigInt(c.n);nodes++;
 if(n<2n)return false;
 if(n<10000n){for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true}
 if(!Array.isArray(c.factors)||!c.factors.length)return false;
 let F=1n;const s=new Set();
 for(const [q0,e0,a0,sub] of c.factors){
  const q=BigInt(q0),e=BigInt(e0),a=BigInt(a0);
  if(q<2n||q>=n||e<1n||a<2n||s.has(q0)||sub.n!==q0||!prime(sub))return false;
  s.add(q0);F*=q**e;
  if((n-1n)%F||pow(a,n-1n,n)!==1n||gcd(pow(a,(n-1n)/q,n)-1n,n)!==1n)return false;
 }
 return F*F>n;
}
function same(a,b){return String(a)===String(b)}
const cfg=read(path.join(root,'global_config.json'));
const X=BigInt(cfg.X),U=(49n*X+99n)/100n,V=71n*X/100n,Ps=cfg.Ps.map(BigInt);
assert(BigInt(cfg.U)===U&&BigInt(cfg.V)===V,'seed R bounds');
assert(Ps.every(p=>p<X**3n),'cluster bound');let pb=Ps.reduce((a,b)=>a*b,1n),bad=0n;while(pb>=X){bad++;pb/=X}
assert(BigInt(cfg.seed_min)>bad,'pair count guard (requires independently certified seed counts)');
const defs=[[4n,323n,8n,[1n,5n],9],[12n,136n,228n,[1n,13n,25n,37n,49n],5],[4n,68n,76n,[1n,5n,41n,45n],1]];
const residue=new Set;for(let a=0n;a<5n;a++)for(let b of [0n,1n,10n,11n])residue.add(String((2n*a+b)%19n));assert(residue.size===19,'mod19 cover');
let A=38n*U,H=38n*V;
for(let j=0;j<3;j++){
 const [m,c,M,rs,K]=defs[j];let lows=[],highs=[],ct=0;
 for(const r of rs){
  const folder=path.join(root,'stage'+(j+1),'lane'+r);
  const rawCfg=fs.readFileSync(path.join(folder,'config.json')), actual=JSON.parse(rawCfg),expected={X,A,H,m,c,M,r,P:Ps[j],L:BigInt(K)};
  for(const k of Object.keys(expected))assert(BigInt(actual[k])===expected[k],'lane config '+k);
  const J=m*((H-A-76n)/c);assert(J>0n,'positive step');
  const files=fs.readdirSync(folder).filter(f=>/^chunk_\d{8}\.jsonl\.gz$/.test(f)).sort();
  assert(files.length>0,'empty lane');
  let prev=null,first=null,prior='0'.repeat(64),rows=0;
  for(let ix=0;ix<files.length;ix++){
   assert(files[ix]==='chunk_'+String(ix).padStart(8,'0')+'.jsonl.gz','sequence');
   const raw=fs.readFileSync(path.join(folder,files[ix]));const lines=zlib.gunzipSync(raw).toString().trimEnd().split('\n');
   const h=JSON.parse(lines.shift());assert(h.index===ix&&h.previous_sha256===prior&&h.config_sha256===sha(rawCfg),'hash chain');assert(lines.length>0,'chunk empty');
   for(const line of lines){
    const rec=JSON.parse(line);assert(rec.length===K,'cluster count');
    const cur=rec.map(a=>BigInt(a.n));assert(cur[0]>=2n*X&&cur.at(-1)<=Ps[j]&&cur.at(-1)-cur[0]<X,'cluster interval');
    for(let i=0;i<cur.length;i++){
     assert((i===0||cur[i]>cur[i-1])&&(cur[i]-r)%M===0n&&(cur[i]-1n)%m===0n,'order/residue');
     // proof is fully independent from generation
     assert(prime(rec[i]),'primality '+cur[i]);certificates++;
    }
    if(prev)assert(cur[0]>prev[0]&&cur.at(-1)-prev[0]<=J,'overlap');
    if(!first)first=cur;prev=cur;rows++;ct+=K;
   }
   prior=sha(raw)
  }
  assert(prev&&prev[0]+J>=Ps[j],'lane did not reach claimed endpoint');
  const lo=A+c*((first.at(-1)-1n)/m),hi=H+c*((prev[0]-1n)/m);
  const out=read(path.join(folder,'result.json'));
  assert(BigInt(out.low)===lo&&BigInt(out.high)===hi&&out.clusters===rows&&out.certs===rows*K&&out.chunks===files.length&&out.last_sha256===prior,'lane result');
  lows.push(lo);highs.push(hi)
 }
 A=lows.reduce((a,b)=>a>b?a:b);H=highs.reduce((a,b)=>a<b?a:b);assert(A<=H,'empty interval');
 let out=read(path.join(root,'stage'+(j+1)+'_summary.json'));assert(BigInt(out.A)===A&&BigInt(out.H)===H,'stage result');
 console.log('stage',j+1,'A',String(A),'H',String(H),'certificates',ct);
}
let lo=A+9410n,hi=H+9410n,coverage=lo<=113341017634n&&hi>=2n*10n**24n-1n;
const final=read(path.join(root,'final.json'));assert(same(final.GNU_interval[0],lo)&&same(final.GNU_interval[1],hi)&&final.coverage===coverage,'final mismatch');
if(!cfg.pilot)assert(coverage,'finite coverage target not met');
console.log(JSON.stringify({verify:'PASS',certificates,proof_nodes:nodes,GNU_interval:[String(lo),String(hi)],coverage}));
