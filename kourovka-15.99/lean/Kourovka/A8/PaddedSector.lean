import Kourovka.A8.PaddedFactor
import Kourovka.A8.CommonFactorOrbit
import Kourovka.A8.GLPower

/-! Actual factor-simple and dimension-four multiset sector equivalence,
away from row1 support {0}. It preserves the common unit-power relation. -/
noncomputable section
namespace Kourovka.A8.PaddedSector

open Kourovka1599.RootCoordinates FactorSupport RowShapes SimpleSplit BlockInvariant
open PaddedFactor RootBlockLink
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ i, (p i).Prime)
variable (hinj : Function.Injective p) (hA : A = ∏ i, p i) (hc : Nat.Coprime R A)

def multiSupport (m : Multiset (Divisor (ZMod R) A)) : Finset (Fin 6) :=
  totalSupport hc hp hA m.toList

@[simp] theorem multiSupport_coe (L : List (Divisor (ZMod R) A)) :
    multiSupport hp hA hc (L : Multiset (Divisor (ZMod R) A)) =
      totalSupport hc hp hA L := by
  apply totalSupport_perm hc hp hA
  exact Multiset.coe_eq_coe.mp (Multiset.coe_toList _)

abbrev Single (S : Finset (Fin 6)) :=
  {f : FactorDivisor R A // factorSupport hc hp hA f = S}

abbrev Multi (S : Finset (Fin 6)) :=
  {m : DivisorMultiset (ZMod R) A 4 // multiSupport hp hA hc m.1 = S}

variable (r : F5Row) (S : Finset (Fin 6))
variable (hr : RowOrderHyp r R p) (hm : supportCode S ∈ r.supports)

def padMap (f : Single hp hA hc S) : Multi hp hA hc S := by
  refine ⟨⟨(pad (show Divisor (ZMod R) A from f.1) : Multiset _), ?_⟩, ?_⟩
  · rw [multisetDim_coe]
    apply pad_dim hp hinj hA hc hr
    exact f.2.symm ▸ hm
  · rw [multiSupport_coe,pad_support]
    exact f.2

theorem padMap_injective : Function.Injective (padMap hp hinj hA hc r S hr hm) := by
  intro f g e
  have h := congrArg (fun m : Multi hp hA hc S => m.1.1) e
  have h' : (pad (show Divisor (ZMod R) A from f.1)).Perm
      (pad (show Divisor (ZMod R) A from g.1)) :=
    Multiset.coe_eq_coe.mp h
  exact Subtype.ext ((pad_perm_iff _ _).mp h')

theorem padMap_surjective (he : ¬ (r = .row1 ∧ S = {0})) :
    Function.Surjective (padMap hp hinj hA hc r S hr hm) := by
  rintro ⟨⟨m,hd⟩,hs⟩
  obtain ⟨L,rfl⟩ := Quotient.exists_rep m
  change multisetDim (L : Multiset (Divisor (ZMod R) A)) = 4 at hd
  have hd' : blockDim L = 4 := by
    rwa [multisetDim_coe] at hd
  change multiSupport hp hA hc (L : Multiset (Divisor (ZMod R) A)) = S at hs
  have hs' : totalSupport hc hp hA L = S := by
    rwa [multiSupport_coe] at hs
  obtain ⟨f,hf⟩ := exists_pad_of_nonexceptional hp hinj hA hc hr L hd'
    (fun h => he ⟨h.1,hs'.symm.trans h.2⟩)
  have hfs : factorSupport hc hp hA f = S := by
    rw [← pad_support hp hA hc,← totalSupport_perm hc hp hA hf,hs']
  refine ⟨⟨f,hfs⟩,Subtype.ext (Subtype.ext ?_)⟩
  exact Multiset.coe_eq_coe.mpr hf.symm

def padEquiv (he : ¬ (r = .row1 ∧ S = {0})) : Single hp hA hc S ≃ Multi hp hA hc S :=
  Equiv.ofBijective (padMap hp hinj hA hc r S hr hm)
    ⟨padMap_injective hp hinj hA hc r S hr hm,padMap_surjective hp hinj hA hc r S hr hm he⟩

theorem padMap_power_iff (u : (ZMod A)ˣ) (f g : Single hp hA hc S) :
    ((padMap hp hinj hA hc r S hr hm g).1.1.map (unitBlockEquiv hc u)) =
      (padMap hp hinj hA hc r S hr hm f).1.1 ↔
      factorPow (u : ZMod A) g.1 = f.1 := by
  change (Multiset.map (unitBlockEquiv hc u) (pad (show Divisor (ZMod R) A from g.1) : Multiset _)) =
    (pad (show Divisor (ZMod R) A from f.1) : Multiset _) ↔ _
  rw [Multiset.map_coe,Multiset.coe_eq_coe]
  exact pad_power_perm_iff hp hinj hA hc u _ _

#print axioms multiSupport_coe
#print axioms padMap
#print axioms padEquiv
#print axioms padMap_power_iff
end Kourovka.A8.PaddedSector
