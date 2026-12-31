"""Self-contained arithmetic proof module for each consecutive value interval.
Each interval's exact witness ancestor closure is imported from the real full TSV. Private
row theorems are independently checkable; only public covered exports to final joins.
"""
from array import array
from pathlib import Path
import sys,json,hashlib
def generate(src:Path,out:Path,lo:int,hi:int):
    X,Y,U,V=array('I'),array('I'),array('I'),array('I');ops=bytearray()
    with src.open() as f:
        mg,n,m=f.readline().split();n,m=int(n),int(m);assert mg=='R8-DAG-v1'
        assert 1<=lo<=hi<=n
        for i in range(m):
            op,x,y,a,b=map(int,f.readline().split());assert op in (0,1,2,3,4,5,15)
            assert (i==0 and (op,x,y,a,b)==(0,0,0,1,1)) or (0<x+1<=i and 0<y+1<=i and op!=0)
            ops.append(op);X.append(x);Y.append(y);U.append(a);V.append(b)
        assert f.readline().strip()=='WITNESSES'
        W=array('I')
        for k in range(1,n+1):
            i=int(f.readline());assert i<m and U[i]==k
            if lo<=k<=hi:W.append(i)
        assert not f.read().strip()
    return emit(out,lo,hi,X,Y,U,V,ops,W)
def emit(out,lo,hi,X,Y,U,V,ops,W):
    name=out.stem; assert name.isidentifier()
    s=set(W);stack=list(s)
    while stack:
        i=stack.pop()
        if ops[i]:
            for j in X[i],Y[i]:
                if j not in s:s.add(j);stack.append(j)
    def ref(i):return f'r{i}'
    def val(i):return f' (ValueReach.ofPair {ref(i)})' if V[i] else f' {ref(i)}'
    with out.open('w') as f:
        f.write('module\npublic import R8Range\nopen R8DAG\nnamespace '+name+'\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n')
        for i in sorted(s):
            op,x,y,a,b=ops[i],X[i],Y[i],U[i],V[i]
            typ=f'PairReach {a} {b}' if b else f'ValueReach {a}'
            if op==0:pf='PairReach.base'
            elif op in (1,2):pf=f'PairReach.t{op} {ref(x)}'
            elif op==3:pf=f'PairReach.mul {ref(x)} {ref(y)}'
            elif op==4:pf=f'ValueReach.mul{val(x)}{val(y)}'
            elif op in (5,15):pf=f'ValueReach.term{op} {ref(x)}'
            else: raise ValueError(op)
            f.write(f'private theorem {ref(i)} : {typ} := {pf}\n')
        f.write('private def cs : List CertifiedValue := [\n')
        for k,i in enumerate(W,lo):
            f.write(f'  ⟨{k},{val(i)}⟩'+(',' if k<hi else '')+'\n')
        f.write(f']\nprivate theorem cs_ok : cs.map Subtype.val = List.range\' {lo} {hi-lo+1} := by decide\n')
        f.write(f'public theorem covered : ∀ k, {lo} ≤ k → k < {lo}+{hi-lo+1} → ValueReach k := certifiedRange {lo} {hi-lo+1} cs cs_ok\n')
        f.write(f'#print axioms covered\nend {name}\n')
    print(json.dumps({'lo':lo,'hi':hi,'closure':len(s),'source_bytes':out.stat().st_size,'source_sha256':hashlib.sha256(out.read_bytes()).hexdigest()}))
    return len(s)
if __name__=='__main__':
    generate(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
