import Kourovka.A8.ElementarySupport
import Kourovka.A5.F5NonElementaryOrbit

/-! The actual action on each labelled p⁴ group determines a valid F5
support, and exactly the predicted tags realize each support. -/
noncomputable section
namespace Kourovka.A8.ActualRowSupport
open Kourovka1599.A5.P4Count Kourovka1599.A5.LocalDegreeTwo
open Kourovka1599.A5.F5NonElementaryActions Kourovka1599.A5.F5NonElementaryOrbit
open ActorCoordinates RowShapes OperatorSector SimpleSplit BlockInvariant
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ j,(p j).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ j,p j) (hc : Nat.Coprime R A)
variable (hs : Squarefree A)
abbrev Act (i : Tag) := C A →* MulAut (model R i)

local instance (q : Prop) : Decidable q := Classical.propDecidable q

def actionSupport (i : Tag) (ρ : Act (R:=R) (A:=A) i) : Finset (Fin 6) := by
  classical
  exact if e : i=.inl 0 then ElementarySupport.support hp hA hc (cast (congrArg (fun j => Act (R:=R) (A:=A) j) e) ρ)
    else if ρ=1 then ∅ else {0}

@[simp] theorem actionSupport_elem (ρ : Act (R:=R) (A:=A) (.inl 0)) :
    actionSupport hp hA hc (.inl 0) ρ=ElementarySupport.support hp hA hc ρ := by
  classical
  simp [actionSupport]

theorem actionSupport_nonelt (i : Tag) (he : i≠.inl 0) (ρ : Act (R:=R) (A:=A) i) :
    actionSupport hp hA hc i ρ=(if ρ=1 then ∅ else {0}) := by
  classical
  simp [actionSupport,he]

theorem compatible_trivial_iff {K : Type*} [Group K]
    (ρ σ : C A →* MulAut K) (α : MulAut K) (β : MulAut (C A))
    (h : A3.Compatible ρ σ α β) : ρ=1 ↔ σ=1 := by
  have hgen := (compatible_iff_gen ρ σ α β).mp h
  constructor
  · rintro rfl
    apply hom_ext A
    have h' : σ (g A) ^ ((actorUnits A β : ZMod A)).val = 1 := by simpa using hgen
    have hpow := pow_val_mul (map_pow_card σ) (actorUnits A β : ZMod A)
      (((actorUnits A β)⁻¹ : (ZMod A)ˣ) : ZMod A)
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one,pow_val_one (map_pow_card σ),h',one_pow] at hpow
    exact hpow
  · rintro rfl
    apply hom_ext A
    have hg : α * ρ (g A) * α⁻¹ = 1 := by simpa using hgen.symm
    have hg' := congrArg (fun z => α⁻¹*z*α) hg
    simpa [mul_assoc] using hg'

theorem support_compat (i : Tag) (ρ σ : Act (R:=R) (A:=A) i)
    (α : MulAut (model R i)) (β : MulAut (C A)) (h : A3.Compatible ρ σ α β) :
    actionSupport hp hA hc i ρ=actionSupport hp hA hc i σ := by
  classical
  by_cases he : i=.inl 0
  · subst i
    rw [actionSupport_elem,actionSupport_elem]
    exact ElementarySupport.compatible_support hp hA hc ρ σ α β h
  · rw [actionSupport_nonelt hp hA hc i he, actionSupport_nonelt hp hA hc i he,
      compatible_trivial_iff ρ σ α β h]

include hinj in
theorem support_empty (r : F5Row) (hr : RowOrderHyp r R p)
    (i : Tag) (ρ : Act (R:=R) (A:=A) i) :
    actionSupport hp hA hc i ρ=∅ ↔ ρ=1 := by
  classical
  by_cases he : i=.inl 0
  · subst i
    rw [actionSupport_elem]
    exact ElementarySupport.support_empty_iff hp hinj hA hc r hr ρ
  · rw [actionSupport_nonelt hp hA hc i he]
    split <;> simp_all

include hinj hp hA hc in
theorem support_valid (r : F5Row) (hr : RowOrderHyp r R p)
    (i : Tag) (ρ : Act (R:=R) (A:=A) i) :
    supportCode (actionSupport hp hA hc i ρ)∈r.supports := by
  classical
  by_cases he : i=.inl 0
  · subst i
    rw [actionSupport_elem]
    exact ElementarySupport.support_mem hp hinj hA hc r hr ρ
  · rw [actionSupport_nonelt hp hA hc i he]
    by_cases hρ : ρ=1
    · rw [if_pos hρ,supportCode_empty]
      exact nil_mem_supports r
    · have h1 : r=.row1 := by
        by_contra h
        exact hρ (row23_trivial hp hA hc r h hr i he ρ)
      subst r
      rw [if_neg hρ,supportCode_singleton_zero]
      exact singleton_zero_mem_row1_supports

/-- The exact allowable tag for a support. Empty admits every type, any
nonempty support admits the elementary type, and only row1 singleton0
additionally admits the four active non-elementary types. -/
def allowed (r : F5Row) (S : Finset (Fin 6)) (i : Tag) : Prop :=
  S=∅ ∨ i=.inl 0 ∨ (r=.row1 ∧ S={0} ∧ active i)

include hinj hp hA hc hs in
theorem allowed_of_action (r : F5Row) (hr : RowOrderHyp r R p)
    (i : Tag) (ρ : Act (R:=R) (A:=A) i) :
    allowed r (actionSupport hp hA hc i ρ) i := by
  classical
  by_cases he : i=.inl 0
  · exact Or.inr (Or.inl he)
  · by_cases hρ : ρ=1
    · exact Or.inl ((support_empty hp hinj hA hc r hr i ρ).mpr hρ)
    · have h1 : r=.row1 := by
        by_contra h
        exact hρ (row23_trivial hp hA hc r h hr i he ρ)
      subst r
      have ha := (row1_active_iff hp hA hc hs hr i he).mp ⟨ρ,hρ⟩
      exact Or.inr (Or.inr ⟨rfl,by rw [actionSupport_nonelt hp hA hc i he,if_neg hρ],ha⟩)

include hinj hp hA hc hs in
theorem support_realize (r : F5Row) (hr : RowOrderHyp r R p)
    (S : Finset (Fin 6)) (hS : supportCode S∈r.supports) (i : Tag) (hi : allowed r S i) :
    ∃ ρ : Act (R:=R) (A:=A) i, actionSupport hp hA hc i ρ=S := by
  classical
  rcases hi with h0|he|⟨h1,h0,ha⟩
  · exact ⟨1,((support_empty hp hinj hA hc r hr i 1).mpr rfl).trans h0.symm⟩
  · subst i
    obtain ⟨L,hL,hSupp⟩ := exists_blockDim_eq_four_of_surjective hc hp hinj hA hr hS
    obtain ⟨T,e,hTA,hTe⟩ := decomp_realize (V:=V4 R) L (dim4.trans hL.symm)
    let U : FiniteOrderOp (ZMod R) (V4 R) A := ⟨T,hTA⟩
    let ρ := ElementarySupport.modelOpEquiv.symm U
    refine ⟨ρ,?_⟩
    rw [actionSupport_elem]
    unfold ElementarySupport.support ElementarySupport.modelClass
    rw [Equiv.apply_symm_apply]
    have hm : (opMSet hc (Quotient.mk _ U)).1=(L : Multiset (Divisor (ZMod R) A)) :=
      glEquiv_mk_val_eq (cast_ne_zero hc) U hTe
    rw [hm,PaddedSector.multiSupport_coe]
    exact hSupp
  · subst r S
    have he : i≠.inl 0 := by
      intro e
      subst i
      simp [active] at ha
    obtain ⟨ρ,hρ⟩ := (row1_active_iff hp hA hc hs hr i he).mpr ha
    exact ⟨ρ,by rw [actionSupport_nonelt hp hA hc i he,if_neg hρ]⟩

#print axioms support_compat
#print axioms support_valid
#print axioms allowed_of_action
#print axioms support_realize
end Kourovka.A8.ActualRowSupport
