import Kourovka.A8.LowPaddedSector
import Kourovka.A8.CommonFactorOrbit

/-! Exact admissible support for a small one-moving-factor row.
Every factor in the prescribed empty/singleton support fits the row,
and the support is realized. -/
noncomputable section
namespace Kourovka.A8.LowFactorSupport
open Kourovka1599.RootCoordinates FactorSupport SimpleSplit RowShapes
open LowPaddedFactor LowPaddedSector
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I→ℕ}
variable (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) (hA : A=∏ i,p i)
variable (hc : Nat.Coprime R A) (n : ℕ)
variable (hlcm : ∀ i j,i≠j → n<Nat.lcm (orderOf (R : ZMod (p i))) (orderOf (R : ZMod (p j))))

def Admissible (S : Finset I) : Prop := S=∅ ∨ ∃ i, S={i} ∧ orderOf (R : ZMod (p i))≤n

include hinj hlcm in
theorem degree_iff (hn : 0<n) (f : Divisor (ZMod R) A) :
    f.1.natDegree≤n ↔ Admissible (R:=R) (p:=p) n (factorSupport hc hp hA f) := by
  constructor
  · intro h
    by_cases h0 : f=trivialDivisor R A
    · subst f
      exact Or.inl (factorSupport_trivialFactor hc hp hA)
    · obtain ⟨i,hi⟩ := moving_support_single hp hinj hA hc n hlcm f h0 h
      exact Or.inr ⟨i,hi, (Nat.le_of_dvd (natDegree_pos_of_divisor f)
        (degree_dvd hp hinj hA hc f (by rw [hi]; simp))).trans h⟩
  · intro h
    rw [natDegree_eq_lcm_factorSupport hc hp hinj hA f]
    rcases h with h|⟨i,hi,hd⟩
    · rw [h,Finset.lcm_empty]; omega
    · rw [hi,Finset.lcm_singleton]; simpa using hd

include hinj hlcm in
theorem exists_support (hn : 0<n) (S : Finset I) (hs : Admissible (R:=R) (p:=p) n S) :
    ∃ f : FactorN (R:=R) (A:=A) n, factorSupport hc hp hA f.1=S := by
  obtain ⟨f,hf⟩ := factorSupport_surjective hc hp hinj hA S
  exact ⟨⟨f,(degree_iff hp hinj hA hc n hlcm hn f).mpr (hf ▸ hs)⟩,hf⟩

include hinj hlcm in
def sectorEquiv (hn : 0<n) (S : Finset I) (hs : Admissible (R:=R) (p:=p) n S) :
    {f : FactorN (R:=R) (A:=A) n // factorSupport hc hp hA f.1=S} ≃
      {f : FactorDivisor R A // factorSupport hc hp hA f=S} where
  toFun f := ⟨f.1.1,f.2⟩
  invFun f := ⟨⟨f.1,(degree_iff hp hinj hA hc n hlcm hn f.1).mpr (by rwa [f.2])⟩,f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

#print axioms degree_iff
#print axioms exists_support
#print axioms sectorEquiv
end Kourovka.A8.LowFactorSupport
