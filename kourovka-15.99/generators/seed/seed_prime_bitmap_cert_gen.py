"""Generate a *sound* local prime bitmap proof, using separately kernel-compiled PrimeCert
theorems. Python/bitmask literal is an untrusted proposal. Lean proves exact OR mask equality
and membership→prime and bounds. Keep leaf lists small and join their proofs.
"""
import pathlib,sys,hashlib
X=300000000; BMIN=(170*X//100-1+11)//12
offset=int(sys.argv[1]); W=int(sys.argv[2]); prime_mod=sys.argv[3]; name=sys.argv[4]
B=int.from_bytes(pathlib.Path('seed-bitset-p3-mask.bin').read_bytes(),'little')
raw=(B>>offset)&((1<<W)-1); b=raw; js=[]
while b:
    low=b&-b; j=low.bit_length()-1; js.append(j); b^=low
assert js
β=BMIN+offset
lines=[f"import Kourovka.{prime_mod}","import Kourovka.SeedPrimeBitmap",f"namespace Kourovka1599.Bridge.{name}","set_option maxRecDepth 100000","set_option maxHeartbeats 0","",
f"def good (j : Nat) : Prop := Nat.Prime (12*({β}+j)+1) ∧ 170*{X} ≤ 100*(12*({β}+j)+1) ∧ 12*({β}+j)+1 < 2*{X}",
"theorem goodAppend {l r : List Nat} (hl : ∀ j ∈ l, good j) (hr : ∀ j ∈ r, good j) : ∀ j ∈ l++r, good j := by\n  intro j hj\n  rcases List.mem_append.mp hj with h | h\n  · exact hl j h\n  · exact hr j h",""]
blocks=[]
for k in range(0,len(js),32):
    ix=k//32; block=js[k:k+32]; n=f"js_{ix}"; proof=f"sound_{ix}"
    lines.append(f"def {n} : List Nat := ["+", ".join(map(str,block))+"]")
    lines.append(f"theorem {proof} : ∀ j ∈ {n}, good j := by\n  simp only [{n}, List.forall_mem_cons]\n  exact ⟨"+", ".join(f"⟨Kourovka1599.{prime_mod}.pilot_prime_{12*(β+j)+1}, by decide, by decide⟩" for j in block)+", (by intro j hj; simp at hj)⟩")
    blocks.append((n,proof))
def join(l,r):
    if l==r: return blocks[l]
    mid=(l+r)//2
    a,pa=join(l,mid); b,pb=join(mid+1,r)
    n=f"js_{l}_{r}";p=f"sound_{l}_{r}"
    lines.append(f"def {n} : List Nat := {a} ++ {b}")
    lines.append(f"theorem {p} : ∀ j ∈ {n}, good j := goodAppend {pa} {pb}")
    return n,p
n,p=join(0,len(blocks)-1)
lines+=[f"def raw : Nat := {hex(raw)}",f"theorem raw_eq : raw = SeedPrimeBitmap.mask {n} := by decide +kernel",
f"theorem raw_sound (j : Nat) (h : raw.testBit j = true) : good j := {p} j (SeedPrimeBitmap.index_of_testBit raw_eq h)",
"#print axioms raw_eq","#print axioms raw_sound",f"end Kourovka1599.Bridge.{name}"]
out=pathlib.Path('Kourovka')/(name+'.lean');body='\n'.join(lines)+'\n'
if out.exists() and out.read_text()!=body: raise RuntimeError(f'differing source {out}')
if not out.exists(): out.write_text(body)
print("source",out,"prime bits",len(js),"base",β,"bytes",out.stat().st_size,"SHA256",hashlib.sha256(out.read_bytes()).hexdigest())
