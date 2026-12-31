import Kourovka.A8.LowPaddedFactor
import Kourovka.A8.GLPower

/-! Actual single moving block equivalence in arbitrary small dimension;
the relation preserves the one common unit acting on all coordinates. -/
noncomputable section
namespace Kourovka.A8.LowPaddedSector
open Kourovka1599.RootCoordinates FactorSupport RowShapes SimpleSplit BlockInvariant
open LowPaddedFactor RootBlockLink
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I→ℕ}
variable (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) (hA : A=∏ i,p i)
variable (hc : Nat.Coprime R A) (n : ℕ)
variable (hdeg : ∀ i,n<2*orderOf (R : ZMod (p i)))

abbrev FactorN := {f : Divisor (ZMod R) A // f.1.natDegree ≤ n}

theorem pad_dim (f : Divisor (ZMod R) A) (hf : f.1.natDegree≤n) :
    blockDim (padN n f)=n := by
  unfold padN
  rw [blockDim_cons,blockDim_replicate_trivialDivisor]
  omega

def padMap (f : FactorN (R:=R) (A:=A) n) : DivisorMultiset (ZMod R) A n :=
  ⟨(padN n f.1 : Multiset _), by rw [multisetDim_coe]; exact pad_dim n _ f.2⟩

theorem padMap_injective : Function.Injective (padMap (R:=R) (A:=A) n) := by
  intro f g e
  exact Subtype.ext ((padN_perm_iff n _ _).mp (Multiset.coe_eq_coe.mp (congrArg Subtype.val e)))

include hp hinj hA hc hdeg in
theorem padMap_surjective (hn : 0<n) : Function.Surjective (padMap (R:=R) (A:=A) n) := by
  rintro ⟨m,hd⟩
  obtain ⟨L,rfl⟩ := Quotient.exists_rep m
  change multisetDim (L : Multiset (Divisor (ZMod R) A)) = n at hd
  have hd' : blockDim L = n := by rwa [multisetDim_coe] at hd
  obtain ⟨f,hf⟩ := all_padded hp hinj hA hc n hdeg L hd' hn
  have h := blockDim_perm hf
  rw [hd',padN,blockDim_cons,blockDim_replicate_trivialDivisor] at h
  exact ⟨⟨f,by omega⟩,Subtype.ext (Multiset.coe_eq_coe.mpr hf.symm)⟩

def padEquiv (hn : 0<n) : FactorN (R:=R) (A:=A) n ≃ DivisorMultiset (ZMod R) A n :=
  Equiv.ofBijective (padMap n) ⟨padMap_injective n,padMap_surjective hp hinj hA hc n hdeg hn⟩

include hp hinj hA hc in
theorem factorPow_trivial (u : (ZMod A)ˣ) :
    factorPow (u : ZMod A) (trivialDivisor R A) = trivialDivisor R A := by
  apply (factorSupport_eq_empty_iff hc hp hinj hA _).mp
  rw [factorSupport_factorPow_unit,factorSupport_trivialFactor]

include hp hinj hA hc in
theorem pad_power (u : (ZMod A)ˣ) (f : Divisor (ZMod R) A) :
    (padN n f).map (unitBlockEquiv hc u) = padN n (unitBlockEquiv hc u f) := by
  simp only [padN,List.map_cons,List.map_replicate]
  change _ :: List.replicate _ (factorPow (u : ZMod A) (trivialDivisor R A)) =
    _ :: List.replicate (n-(factorPow (u : ZMod A) f).1.natDegree) _
  rw [factorPow_trivial hp hinj hA hc, factorPow_unit_natDegree hc u f]

include hp hinj hA hc in
theorem padMap_power_iff (u : (ZMod A)ˣ) (f g : FactorN (R:=R) (A:=A) n) :
    ((padMap n g).1.map (unitBlockEquiv hc u)) = (padMap n f).1 ↔
      factorPow (u : ZMod A) g.1 = f.1 := by
  change (Multiset.map (unitBlockEquiv hc u) (padN n g.1 : Multiset _)) =
    (padN n f.1 : Multiset _) ↔ _
  rw [Multiset.map_coe,Multiset.coe_eq_coe,pad_power hp hinj hA hc]
  exact padN_perm_iff n _ _

#print axioms padEquiv
#print axioms padMap_power_iff
end Kourovka.A8.LowPaddedSector
