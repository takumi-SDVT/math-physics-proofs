import Kourovka.A8.ActualRowSupport
import Kourovka.A8.ExceptionalTupleCount

/-! For a fixed tag and support, when the row is elementary or has empty
support, actual actions map surjectively to the actual GL sector. For every
fixed actor unit the equivalence relation is exactly multiset transport.
Non-elementary empty rows are harmless singleton coordinates. -/
noncomputable section
namespace Kourovka.A8.RegularActionSector
open Kourovka1599.A5.P4Count
open ActorCoordinates RowShapes OperatorSector SimpleSplit BlockInvariant
open ActualRowSupport RootBlockLink ExceptionalTupleCount

variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ j,(p j).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ j,p j) (hc : Nat.Coprime R A)
variable (r : F5Row) (hr : RowOrderHyp r R p)
variable (S : Finset (Fin 6)) (i : Tag) (he : i=.inl 0 ∨ S=∅)

abbrev Fiber := {ρ : Act (R:=R) (A:=A) i // actionSupport hp hA hc i ρ=S}

def identityOp : OpSector hp hA hc (∅ : Finset (Fin 6)) :=
  ⟨Quotient.mk _ (⟨1,by simp⟩ : FiniteOrderOp (ZMod R) (V4 R) A),
   ElementarySupport.identity_support hp hA hc⟩

theorem identity_power (u : (ZMod A)ˣ) :
    (opMSet hc (identityOp hp hA hc).1).1.map (unitBlockEquiv hc u) =
      (opMSet hc (identityOp hp hA hc).1).1 := by
  change (opMSet hc (Quotient.mk _ (⟨1,by simp⟩ : FiniteOrderOp (ZMod R) (V4 R) A))).1.map (unitBlockEquiv hc u) =
    (opMSet hc (Quotient.mk _ (⟨1,by simp⟩ : FiniteOrderOp (ZMod R) (V4 R) A))).1
  rw [opMSet_power_iff_intertwines]
  refine ⟨LinearEquiv.refl _ _,?_⟩
  simp only [one_pow]
  exact Intertwines.refl _

def regularClass (ρ : Fiber hp hA hc S i) : OpSector hp hA hc S := by
  classical
  by_cases h : i=.inl 0
  · subst i
    refine ⟨ElementarySupport.modelClass ρ.1, ?_⟩
    change ElementarySupport.support hp hA hc ρ.1 = S
    simpa only [actionSupport_elem] using ρ.2
  · have h0 := he.resolve_left h
    subst S
    exact identityOp hp hA hc

theorem regularClass_elem (h : (.inl (0 : Fin 5) : Tag)=.inl 0 ∨ S=∅)
    (ρ : Fiber hp hA hc S (.inl 0)) :
    (regularClass hp hA hc S (.inl 0) h ρ).1 = ElementarySupport.modelClass ρ.1 := by
  classical
  simp [regularClass]

theorem regularClass_empty_nonelt (h : i=.inl 0 ∨ (∅ : Finset (Fin 6))=∅)
    (hi : i≠.inl 0) (ρ : Fiber hp hA hc ∅ i) :
    regularClass hp hA hc ∅ i h ρ=identityOp hp hA hc := by
  classical
  simp [regularClass,hi]

include hinj hr in
theorem regularClass_surj : Function.Surjective (regularClass hp hA hc S i he) := by
  classical
  intro y
  by_cases hi : i=.inl 0
  · subst i
    obtain ⟨T,hT⟩ := Quotient.exists_rep y.1
    let ρ := ElementarySupport.modelOpEquiv.symm T
    have heq : ElementarySupport.modelClass ρ=y.1 := by
      unfold ElementarySupport.modelClass
      rw [Equiv.apply_symm_apply,hT]
    have hρ : actionSupport hp hA hc (.inl 0) ρ=S := by
      rw [actionSupport_elem]
      unfold ElementarySupport.support
      rw [heq]
      exact y.2
    refine ⟨⟨ρ,hρ⟩,Subtype.ext ?_⟩
    rw [regularClass_elem]
    exact heq
  · have hz := he.resolve_left hi
    subst S
    let x : Fiber hp hA hc ∅ i := ⟨1,(support_empty hp hinj hA hc r hr i 1).mpr rfl⟩
    letI := ElementarySupport.empty_sector_subsingleton hp hinj hA hc r hr
    exact ⟨x,Subsingleton.elim _ _⟩

theorem compatible_one (u : (ZMod A)ˣ) :
    A3.Compatible (1 : Act (R:=R) (A:=A) i) 1 1 ((actorUnits A).symm u) := by
  intro a
  rfl

include hinj hr in
theorem regularClass_rel_iff (ρ σ : Fiber hp hA hc S i) (u : (ZMod A)ˣ) :
    (∃ α : MulAut (model R i), A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u)) ↔
      (opMSet hc (regularClass hp hA hc S i he σ).1).1.map (unitBlockEquiv hc u) =
        (opMSet hc (regularClass hp hA hc S i he ρ).1).1 := by
  classical
  by_cases hi : i=.inl 0
  · subst i
    rw [regularClass_elem,regularClass_elem]
    exact ElementarySupport.compatible_mset_iff hc ρ.1 σ.1 u
  · have hz := he.resolve_left hi
    subst S
    have hρ : ρ.1=1 := (support_empty hp hinj hA hc r hr i ρ.1).mp ρ.2
    have hσ : σ.1=1 := (support_empty hp hinj hA hc r hr i σ.1).mp σ.2
    rw [regularClass_empty_nonelt hp hA hc _ _ hi, regularClass_empty_nonelt hp hA hc _ _ hi]
    exact iff_of_true ⟨1,by simpa [hρ,hσ] using compatible_one (R:=R) i u⟩
      (identity_power hp hA hc u)

#print axioms regularClass_surj
#print axioms regularClass_rel_iff
end Kourovka.A8.RegularActionSector
