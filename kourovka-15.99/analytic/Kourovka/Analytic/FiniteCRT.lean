import Kourovka.Analytic.FiniteFourier
import Mathlib.Data.Nat.Totient
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact CRT multiplicativity for joined finite residue constraints.
Once the actual AP/unit conditions are shown to split, this applies to their
local densities. -/
namespace Kourovka.Analytic.FiniteFourier
open scoped BigOperators

variable {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fstCRT (h : m.Coprime n) : ZMod (m*n) →+* ZMod m :=
  (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom

def sndCRT (h : m.Coprime n) : ZMod (m*n) →+* ZMod n :=
  (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom

noncomputable def joinedAllowed (h : m.Coprime n)
    (S : ι → Finset (ZMod m)) (T : ι → Finset (ZMod n)) :
    ι → Finset (ZMod (m*n)) := by
  classical
  exact fun i => Finset.univ.filter (fun r => fstCRT h r ∈ S i ∧ sndCRT h r ∈ T i)

theorem mem_joinedAllowed (h : m.Coprime n) (S : ι → Finset (ZMod m))
    (T : ι → Finset (ZMod n)) (i : ι) (x : ZMod (m*n)) :
    x ∈ joinedAllowed h S T i ↔ fstCRT h x ∈ S i ∧ sndCRT h x ∈ T i := by
  classical
  simp [joinedAllowed]

abbrev Fiber {q : ℕ} [NeZero q] (S : ι → Finset (ZMod q))
    (c : ι → ZMod q) (N : ZMod q) :=
  {r : ∀ i, Allowed S i // (∑ i, c i * (r i).val) = N}

noncomputable def crtFiberEquiv (h : m.Coprime n) (S : ι → Finset (ZMod m))
    (T : ι → Finset (ZMod n)) (c : ι → ZMod (m*n)) (N : ZMod (m*n)) :
    Fiber (joinedAllowed h S T) c N ≃
      Fiber S (fun i => fstCRT h (c i)) (fstCRT h N) ×
      Fiber T (fun i => sndCRT h (c i)) (sndCRT h N) := by
  classical
  let e := ZMod.chineseRemainder h
  refine {
    toFun := fun r => ⟨
      ⟨fun i => ⟨fstCRT h (r.val i).val,
          ((mem_joinedAllowed h S T i _).mp (r.val i).property).1⟩, ?_⟩,
      ⟨fun i => ⟨sndCRT h (r.val i).val,
          ((mem_joinedAllowed h S T i _).mp (r.val i).property).2⟩, ?_⟩⟩
    invFun := fun r => ⟨fun i => ⟨e.symm ((r.1.val i).val,(r.2.val i).val), ?_⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · simpa only [map_sum, map_mul] using congrArg (fstCRT h) r.property
  · simpa only [map_sum, map_mul] using congrArg (sndCRT h) r.property
  · apply (mem_joinedAllowed h S T i _).mpr
    constructor
    · simpa [fstCRT,e] using (r.1.val i).property
    · simpa [sndCRT,e] using (r.2.val i).property
  · apply e.injective
    apply Prod.ext
    · change fstCRT h (∑ i, c i * e.symm ((r.1.val i).val,(r.2.val i).val)) = fstCRT h N
      simp only [map_sum, map_mul]
      simpa [fstCRT,e] using r.1.property
    · change sndCRT h (∑ i, c i * e.symm ((r.1.val i).val,(r.2.val i).val)) = sndCRT h N
      simp only [map_sum, map_mul]
      simpa [sndCRT,e] using r.2.property
  · intro r
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change e.symm (fstCRT h (r.val i).val, sndCRT h (r.val i).val) = (r.val i).val
    change e.symm (e (r.val i).val) = (r.val i).val
    exact e.symm_apply_apply _
  · intro r
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> apply Subtype.ext
    · change fstCRT h (e.symm ((r.1.val i).val, (r.2.val i).val)) = (r.1.val i).val
      simp [fstCRT,e]
    · change sndCRT h (e.symm ((r.1.val i).val, (r.2.val i).val)) = (r.2.val i).val
      simp [sndCRT,e]

theorem tupleCount_crt (h : m.Coprime n) (S : ι → Finset (ZMod m))
    (T : ι → Finset (ZMod n)) (c : ι → ZMod (m*n)) (N : ZMod (m*n)) :
    tupleCount (joinedAllowed h S T) c N =
      tupleCount S (fun i => fstCRT h (c i)) (fstCRT h N) *
      tupleCount T (fun i => sndCRT h (c i)) (sndCRT h N) := by
  rw [count_eq_fiber_card, count_eq_fiber_card, count_eq_fiber_card,
    ← Nat.card_prod]
  exact Nat.card_congr (crtFiberEquiv h S T c N)

noncomputable def density {q : ℕ} [NeZero q] (S : ι → Finset (ZMod q))
    (c : ι → ZMod q) (N : ZMod q) : ℚ :=
  (q : ℚ) * (tupleCount S c N : ℚ) / (q.totient : ℚ)^(Fintype.card ι)

theorem density_crt (h : m.Coprime n) (S : ι → Finset (ZMod m))
    (T : ι → Finset (ZMod n)) (c : ι → ZMod (m*n)) (N : ZMod (m*n)) :
    density (joinedAllowed h S T) c N =
      density S (fun i => fstCRT h (c i)) (fstCRT h N) *
      density T (fun i => sndCRT h (c i)) (sndCRT h N) := by
  unfold density
  rw [tupleCount_crt h S T, Nat.totient_mul h]
  push_cast
  rw [mul_pow]
  ring

#print axioms crtFiberEquiv
#print axioms tupleCount_crt
#print axioms density_crt
end Kourovka.Analytic.FiniteFourier
