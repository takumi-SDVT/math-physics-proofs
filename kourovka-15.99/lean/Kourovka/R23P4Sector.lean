import Kourovka.R23HeisTable
import Kourovka.A5.ElementaryModel
import Kourovka.A8.LowTrivialSector

/-! Actual local p^4 support fibers for R23: only the elementary kernel
can carry either degree-three or degree-four actor. -/
noncomputable section
namespace Kourovka1599.R23P4Sector
open A5.P4Count A5.ElementaryModel ActorCoordinates
open R23OrbitPolynomial R23RowTable R23ChoiceSupport R23TagWeights R23HeisTable R23ActorRestriction
open Kourovka.A8 Kourovka1599.RootCoordinates FactorSupport LowElementaryAction
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]
variable {p : Fin 3→ℕ} (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ i,p i) (hc : Nat.Coprime R A)
variable (m : Mode) (h : RowHyp m 0 R p)
abbrev Act (i : Tag) := C A →* MulAut (model R i)

abbrev hdeg (i : Fin 3) : 4<2*orderOf (R : ZMod (p i)) := actual_gt_half h i
abbrev hlcm (i j : Fin 3) (hne : i≠j) : 4<Nat.lcm (orderOf (R : ZMod (p i))) (orderOf (R : ZMod (p j))) := actual_lcm h i j hne

def support (i : Tag) (ρ : Act (R:=R) (A:=A) i) : Finset (Fin 3) :=
  if hi : i=.inl 0 then
    LowElementarySector.support hp hinj hA hc 4 (hdeg m h) (by decide)
      (elementaryEquiv R) (hi ▸ ρ)
  else ∅

theorem support_elementary (ρ : Act (R:=R) (A:=A) (.inl 0)) :
    support hp hinj hA hc m h (.inl 0) ρ =
      LowElementarySector.support hp hinj hA hc 4 (hdeg m h) (by decide) (elementaryEquiv R) ρ := by
  simp [support]

theorem support_nonelt (i : Tag) (hi : i≠.inl 0) (ρ : Act (R:=R) (A:=A) i) :
    support hp hinj hA hc m h i ρ=∅ := by simp [support,hi]

theorem support_admissible (i : Tag) (ρ : Act (R:=R) (A:=A) i) :
    LowFactorSupport.Admissible (R:=R) (p:=p) 4 (support hp hinj hA hc m h i ρ) := by
  by_cases hi : i=.inl 0
  · subst i; rw [support_elementary]
    exact LowElementarySector.support_admissible hp hinj hA hc 4 (hdeg m h) (by decide) (hlcm m h) (elementaryEquiv R) ρ
  · rw [support_nonelt hp hinj hA hc m h i hi]; exact Or.inl rfl

theorem support_compatible (i : Tag) (ρ σ : Act (R:=R) (A:=A) i)
    (α : MulAut (model R i)) (β : MulAut (C A)) (hβ : A3.Compatible ρ σ α β) :
    support hp hinj hA hc m h i ρ=support hp hinj hA hc m h i σ := by
  by_cases hi : i=.inl 0
  · subst i; rw [support_elementary,support_elementary]
    exact LowElementarySector.support_compatible hp hinj hA hc 4 (hdeg m h) (by decide) (elementaryEquiv R) ρ σ α β hβ
  · simp [support,hi]

variable (j : Fin 3)
abbrev S := choiceSupport (choice m 0 j)
abbrev Fiber (i : Tag) := {ρ : Act (R:=R) (A:=A) i // support hp hinj hA hc m h i ρ=S m j}

theorem allowed (i : Tag) (ρ : Fiber hp hinj hA hc m h j i) : allowed4 (choice m 0 j) i := by
  by_cases hi : i=.inl 0
  · exact Or.inr hi
  · have hs : S m j=∅ := ρ.2.symm.trans (support_nonelt hp hinj hA hc m h i hi ρ.1)
    exact Or.inl ((choice_empty_iff _).mp hs)

def fiberMap (i : Tag) (ρ : Fiber hp hinj hA hc m h j i) :
    {f : FactorDivisor R A // factorSupport hc hp hA f=S m j} := by
  by_cases hi : i=.inl 0
  · subst i
    exact LowElementarySector.fiberMap hp hinj hA hc 4 (hdeg m h) (by decide)
      (elementaryEquiv R) (S m j) ⟨ρ.1,by rw [← support_elementary]; exact ρ.2⟩
  · have hs : S m j=∅ := ρ.2.symm.trans (support_nonelt hp hinj hA hc m h i hi ρ.1)
    exact ⟨trivialFactor R A,(factorSupport_trivialFactor hc hp hA).trans hs.symm⟩

theorem fiberMap_surj (i : Tag) (ha : allowed4 (choice m 0 j) i) :
    Function.Surjective (fiberMap hp hinj hA hc m h j i) := by
  intro f
  by_cases hi : i=.inl 0
  · subst i
    obtain ⟨ρ,hρ⟩ := LowElementarySector.fiberMap_surj hp hinj hA hc 4 (hdeg m h) (by decide) (hlcm m h)
      (elementaryEquiv R) (S m j) (choice_admissible h j) f
    refine ⟨⟨ρ.1,by rw [support_elementary]; exact ρ.2⟩,?_⟩
    simpa [fiberMap] using hρ
  · have hs : S m j=∅ := (choice_empty_iff _).mpr (ha.resolve_right hi)
    have hf : f.1=trivialFactor R A := (factorSupport_eq_empty_iff hc hp hinj hA f.1).mp (f.2.trans hs)
    refine ⟨⟨1,by rw [support_nonelt hp hinj hA hc m h i hi,hs]⟩,Subtype.ext ?_⟩
    simp [fiberMap,hi,hf]

theorem fiberMap_fixed_iff (i : Tag) (ρ σ : Fiber hp hinj hA hc m h j i) (u : (ZMod A)ˣ) :
    (∃ α : MulAut (model R i),A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u)) ↔
      factorPow (u : ZMod A) (fiberMap hp hinj hA hc m h j i σ).1 =
        (fiberMap hp hinj hA hc m h j i ρ).1 := by
  by_cases hi : i=.inl 0
  · subst i
    simpa [fiberMap] using LowElementarySector.fiberMap_fixed_iff hp hinj hA hc 4 (hdeg m h) (by decide)
      (elementaryEquiv R) (S m j) ⟨ρ.1,by rw [← support_elementary]; exact ρ.2⟩
      ⟨σ.1,by rw [← support_elementary]; exact σ.2⟩ u
  · have hr := row0_nonelt_trivial hp hA hc m h i hi ρ.1
    have hs := row0_nonelt_trivial hp hA hc m h i hi σ.1
    have h1 : ∃ α : MulAut (model R i),A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u) := by
      rw [hr,hs]; exact ⟨1,fun _=>rfl⟩
    have h2 : factorPow (u : ZMod A) (fiberMap hp hinj hA hc m h j i σ).1 =
        (fiberMap hp hinj hA hc m h j i ρ).1 := by
      simp only [fiberMap,dif_neg hi]
      exact LowPaddedSector.factorPow_trivial hp hinj hA hc u
    exact iff_of_true h1 h2

#print axioms support_admissible
#print axioms support_compatible
#print axioms allowed
#print axioms fiberMap_surj
#print axioms fiberMap_fixed_iff
end Kourovka1599.R23P4Sector
