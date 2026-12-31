"""Assemble real completed lane offers. No raw input is trusted in Lean:
each lane theorem is checked and endpoint subinterval inclusion is proved.
Missing lanes / missing complete manifest reject. SeedData remains explicit.
"""
import pathlib,json
root=pathlib.Path('production-lean-manifest')
stages={
1:([1,5],"Fin 2","e","e.val","300000000 2000000000000 4 2","9 (38*147000000) (38*213000000) 323",54036062985,161506493353797),
2:([1,13,25,37,49],"Fin 5","a","a.val","300000000 680000000000000000 12 19","5 54036062985 161506493353797 136",60836151385,7706771649447389981),
3:([1,5,41,45],"Fin 4","b","(bResidue b)","300000000 120000000000000000000000 4 19","1 60836151385 7706771649447389981 68",71036178721,2040005559820223545005553),
}
imports=["import Kourovka.BridgeChunk"];proofs=[]
for stage,(rs,fin,var,r,hdr,rest,lo,hi) in stages.items():
    children=[]
    for rr in rs:
        path=root/f"ProdS{stage}L{rr}"/"complete.json"
        if not path.is_file():raise RuntimeError(f'missing complete lane manifest {path}')
        m=json.loads(path.read_text()); assert m['low']<=lo<=hi<=m['high']
        assert m.get('build',{}).get('exit')==0, path
        children.append(m);imports.append("import Kourovka.Production."+m['module'])
    proofs.append(f"theorem production_stage{stage} : ∀ {var} : {fin}, LaneOffers {hdr} {r} {rest} {lo} {hi} := by\n  intro {var}\n  fin_cases {var}\n"+"\n".join("  · exact lane_offers_subinterval (by decide) (by decide) "+m['theorem'] for m in children))
lines=imports+["namespace Kourovka1599.Bridge",""]+proofs+[
"theorem productionOffers (seed : SeedData 300000000 147000000 213000000) : ProductionBridgeOffers :=",
"  ⟨production_stage1,production_stage2,production_stage3,seed⟩",
"#print axioms production_stage1","#print axioms production_stage2","#print axioms production_stage3","#print axioms productionOffers","end Kourovka1599.Bridge"]
out=pathlib.Path("Kourovka/Production/CompleteOffers.lean")
s="\n".join(lines)+"\n"
if out.exists() and out.read_text()!=s:raise RuntimeError("refuse overwrite different signature")
out.write_text(s)
