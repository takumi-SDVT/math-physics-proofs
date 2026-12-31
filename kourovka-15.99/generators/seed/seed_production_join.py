"""Assemble all completed actual residual proofs; manifests only select
imports. Lean verifies contiguous exact ranges, and turns the closed result
into SeedData. Missing, changed, or failed leaves are rejected.
"""
import argparse,hashlib,json,pathlib,subprocess,time
from seed_production_residual import X,U0,V,RW,NR,put,sha,build,checkpoint

def emit_join(name, leaves, X, U, V):
    assert leaves and leaves[0]['U']==U
    prev=U
    for m in leaves:
        assert m['U']==prev and m['W']>0
        prev+=m['W']
    assert prev==V+1
    lines=[f"import Kourovka.{m['module']}" for m in leaves]
    lines += ['import Kourovka.SeedBlockJoin',f'namespace Kourovka1599.Bridge.{name}']
    nodes=[(m['U'],m['W'],m['theorem']) for m in leaves]
    level=0
    while len(nodes)>1:
        nxt=[]
        for j in range(0,len(nodes),2):
            a=nodes[j]
            if j+1==len(nodes): nxt.append(a); continue
            b=nodes[j+1]; assert a[0]+a[1]==b[0]
            n=f'join_{level}_{j//2}'
            lines.append(f'theorem {n} : SeedRange {X} {a[0]} {a[1]+b[1]} := seedRange_join {a[2]} {b[2]}')
            nxt.append((a[0],a[1]+b[1],n))
        nodes=nxt;level+=1
    a=nodes[0];assert a[:2]==(U,V-U+1)
    lines += [f'theorem completeSeedRange : SeedRange {X} {U} {V-U+1} := {a[2]}',
       f'theorem completeSeedData : SeedData {X} {U} {V} := by',
       '  intro R hL hH', '  exact completeSeedRange R hL (by omega)',
       '#print axioms completeSeedRange','#print axioms completeSeedData',f'end Kourovka1599.Bridge.{name}']
    out=pathlib.Path('Kourovka')/(name+'.lean');put(out,'\n'.join(lines)+'\n')
    return dict(module=name,U=U,V=V,leaf_count=len(leaves),source_sha256=sha(out))

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--build',action='store_true');args=parser.parse_args()
    root=pathlib.Path('seed-production-manifest');leaves=[]
    for k in range(NR):
        n=f'SeedProdResidual{k:04d}';p=root/(n+'.json')
        m=json.loads(p.read_text());assert m['module']==n and m['build']['exit']==0
        u=U0+k*RW;assert m['U']==u and m['W']==min(RW,V-u+1)
        assert m['source_sha256']==sha(pathlib.Path('Kourovka')/(n+'.lean'))
        assert m['build']['sha256']==sha(pathlib.Path(m['build']['log']))
        m['theorem']=f'Kourovka1599.Bridge.{n}.actualSeedRange';leaves.append(m)
    info=emit_join('CompleteSeed',leaves,X,U0,V)
    if args.build:info['build']=build('CompleteSeed',root/'logs')
    checkpoint(root/'CompleteSeed.json',info)

if __name__=='__main__':main()
