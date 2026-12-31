// Derive admissible supports from degree table, then exact coefficients.
const D=[[2,3,3,4,4,5],[5,3,4,5,5,5],[5,5,5,3,4,3]];
const gcd=(a,b)=>b?gcd(b,a%b):a, lcm=(a,b)=>a/gcd(a,b)*b;
const S=D.map(ds=>Array.from({length:64},(_,m)=>Array.from({length:6},(_,i)=>i).filter(i=>m>>i&1)).filter(s=>s.reduce((a,i)=>lcm(a,ds[i]),1)<=4 && s.every(i=>ds[i]<=4)));
let coeff=Array(6).fill(0), n=0, counts=Array(6).fill(0);
for(const a of S[0]) for(const b of S[1]) for(const c of S[2]){
  n++;const ss=[a,b,c];let w=ss.reduce((v,s)=>v*(s.length?1:15),1);
  const shared=Array.from({length:6},(_,i)=>i).filter(i=>ss.filter(s=>s.includes(i)).length>1);
  if(shared.length>1)throw Error("multiple shared"); 
  if(a.length===1&&a[0]===0){if(shared.length)throw Error("p1 shared");coeff[0]+=6*w;coeff[1]+=w;counts[1]++;continue}
  if(!shared.length){coeff[0]+=w;counts[0]++;continue}
  const i=shared[0], d=ss.reduce((v,s,j)=>s.includes(i)?lcm(v,D[j][i]):v,1);
  const mult=[4,6,12,12,4,0][i]/d;
  if(i===5||!Number.isInteger(mult))throw Error("bad actor");
  coeff[i+1]+=w*mult;counts[i+1]++;
}
if(JSON.stringify(coeff)!==JSON.stringify([9410,323,76,38,136,68])||n!==165)throw Error("mismatch");
const data={supports:S,triples:n,counts,coeff,checks:[[7,5,3,5,10],[7,5,3,5,13],[7,5,3,5,18],[7,5,3,5,22]].map(a=>coeff[0]+a.reduce((z,x,i)=>z+x*coeff[i+1],0)),status:"PASS"}; console.log(JSON.stringify(data,null,2));
