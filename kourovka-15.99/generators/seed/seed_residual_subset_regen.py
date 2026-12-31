"""Emit SeedProdResidual sources with the fixed producer restricted to the fixed subset-all1008 rows (test)."""
import sys,os,json,pathlib
gen=pathlib.Path(sys.argv[1]).resolve(); inp=pathlib.Path(sys.argv[2]).resolve(); subset=pathlib.Path(sys.argv[3]).resolve(); out=pathlib.Path(sys.argv[4]).resolve(); ks=[int(x) for x in sys.argv[5:]]
sys.path.insert(0,str(gen)); import seed_production_residual as R
aa=json.loads((inp/'seed-bitset-p2-4096.json').read_text()); B=int.from_bytes((inp/'seed-bitset-p3-mask.bin').read_bytes(),'little')
amap={a:i for i,a in enumerate(aa)}
def pm_for(a):
    k=amap[a]//512; pmod="SeedP2Prime512" if not k else f"SeedP2PrimeBlock{k:02d}"
    return pmod,f"Kourovka1599.{pmod}.pilot_prime_{6*a+1}"
N=7500000
supers=[dict(module=f"SeedProdP3Super{k:04d}",base=R.BMIN+k*R.BW,width=min(R.BW,N-k*R.BW)) for k in range((N+R.BW-1)//R.BW)]
sub={json.loads(l)['chunk']:json.loads(l) for l in open(subset)}
(out/'Kourovka').mkdir(parents=True,exist_ok=True); os.chdir(out)
for k in ks:
    s=sub[k]; name=f"SeedProdResidual{k:04d}"; U=R.U0+k*R.RW; W=min(R.RW,R.V-U+1); assert s['U']==U and s['W']==W
    a_sel=[aa[i] for i in s['selected_a_indices']]
    m=R.emit_residual(name,U,W,a_sel,B,supers,pm_for)
    print(name,m['source_sha256'],(out/'Kourovka'/(name+'.lean')).stat().st_size,m['entries'],s['kept_rows'])
