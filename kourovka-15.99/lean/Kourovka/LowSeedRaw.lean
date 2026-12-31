import Kourovka.LowSeedCompact

namespace Kourovka1599.LowSeedRaw
open LowSeedPairs LowSeedCompact

/-- Raw rows carry already checked prime values, but arithmetic constraints
are separately reflected by a kernel-computed list predicate. -/
structure Raw where
  R : Nat
  p : Fin 3 → {n : Nat // n.Prime}
  q : Fin 3 → {n : Nat // n.Prime}

def good (X : Nat) (r : Raw) : Prop :=
  Good X r.R (fun i => (r.p i).1) (fun i => (r.q i).1)

instance (X : Nat) (r : Raw) : Decidable (good X r) := by
  unfold good
  infer_instance

def toSeed (X : Nat) (r : Raw) (h : good X r) : Seed X r.R :=
  ofGood X r.R _ _ (fun i => (r.p i).2) (fun i => (r.q i).2) h

theorem certified_raw_seed_range {X lo len : Nat} (rs : List Raw)
    (hindex : rs.map Raw.R = List.range' lo len)
    (hgood : rs.all (fun r => decide (good X r)) = true) :
    ∀ R, lo ≤ R → R < lo+len → Nonempty (Seed X R) := by
  intro R hlo hhi
  have hm : R ∈ List.range' lo len :=
    List.mem_range'.mpr ⟨R-lo,by omega,by omega⟩
  rw [← hindex] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, he⟩
  have hg : good X r := of_decide_eq_true ((List.all_eq_true.mp hgood) r hr)
  exact ⟨he ▸ toSeed X r hg⟩

#print axioms toSeed
#print axioms certified_raw_seed_range
end Kourovka1599.LowSeedRaw
