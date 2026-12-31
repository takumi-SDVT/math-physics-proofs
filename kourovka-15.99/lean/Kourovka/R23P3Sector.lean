import Kourovka.R23HeisTable
import Kourovka.A8.LowTrivialSector

/-! Actual lower p³ local sectors: elementary and Heisenberg use actual
factor-space classification; other labels carry only the trivial action. -/
noncomputable section
namespace Kourovka1599.R23P3Sector
open ActorCoordinates R23OrbitPolynomial R23RowTable R23ChoiceSupport R23TagWeights R23HeisTable R23ActorRestriction
open Kourovka.A8 Kourovka1599.RootCoordinates FactorSupport LowElementaryAction
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]
variable {p : Fin 3→ℕ} (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ i,p i) (hc : Nat.Coprime R A)
variable (m : Mode) (r : Fin 3) (hr : r≠0) (h : RowHyp m r R p)
abbrev Act (i : Fin 5) := C A →* MulAut (P3.oddModels R i)

def hdeg3 (i : Fin 3) : 3<2*orderOf (R : ZMod (p i)) := by simpa [dim,hr] using actual_gt_half h i
def hlcm3 (i j : Fin 3) (hne : i≠j) : 3<Nat.lcm (orderOf (R : ZMod (p i))) (orderOf (R : ZMod (p j))) := by
  simpa [dim,hr] using actual_lcm h i j hne

def support (i : Fin 5) (ρ : Act (R:=R) (A:=A) i) : Finset (Fin 3) :=
  if hi : i=2 then
    LowElementarySector.support hp hinj hA hc 3 (hdeg3 m r hr h) (by decide)
      (M3Equiv R) (show Act (R:=R) (A:=A) 2 from hi ▸ ρ)
  else if hj : i=3 then
    LowHeisenbergSector.support hp hinj hA hc (heis_gt_half h) (show Act (R:=R) (A:=A) 3 from hj ▸ ρ)
  else ∅

theorem support_elementary (ρ : Act (R:=R) (A:=A) 2) :
    support hp hinj hA hc m r hr h 2 ρ =
      LowElementarySector.support hp hinj hA hc 3 (hdeg3 m r hr h) (by decide) (M3Equiv R) ρ := by
  simp [support]

theorem support_heisenberg (ρ : Act (R:=R) (A:=A) 3) :
    support hp hinj hA hc m r hr h 3 ρ =
      LowHeisenbergSector.support hp hinj hA hc (heis_gt_half h) ρ := by simp [support]

theorem support_inactive (i : Fin 5) (hi : i≠2) (hj : i≠3) (ρ : Act (R:=R) (A:=A) i) :
    support hp hinj hA hc m r hr h i ρ=∅ := by simp [support,hi,hj]

theorem support_admissible (i : Fin 5) (ρ : Act (R:=R) (A:=A) i) :
    LowFactorSupport.Admissible (R:=R) (p:=p) 3 (support hp hinj hA hc m r hr h i ρ) := by
  by_cases hi : i=2
  · subst i; rw [support_elementary]
    exact LowElementarySector.support_admissible hp hinj hA hc 3 (hdeg3 m r hr h) (by decide) (hlcm3 m r hr h) (M3Equiv R) ρ
  · by_cases hj : i=3
    · subst i; rw [support_heisenberg]
      have hh := LowHeisenbergSector.support_admissible hp hinj hA hc (heis_gt_half h) (heis_lcm h) ρ
      rcases hh with hh|⟨k,hk,hd⟩
      · exact Or.inl hh
      · exact Or.inr ⟨k,hk,by omega⟩
    · rw [support_inactive hp hinj hA hc m r hr h i hi hj]; exact Or.inl rfl

theorem support_compatible (i : Fin 5) (ρ σ : Act (R:=R) (A:=A) i)
    (α : MulAut (P3.oddModels R i)) (β : MulAut (C A)) (hβ : A3.Compatible ρ σ α β) :
    support hp hinj hA hc m r hr h i ρ=support hp hinj hA hc m r hr h i σ := by
  by_cases hi : i=2
  · subst i; rw [support_elementary,support_elementary]
    exact LowElementarySector.support_compatible hp hinj hA hc 3 (hdeg3 m r hr h) (by decide) (M3Equiv R) ρ σ α β hβ
  · by_cases hj : i=3
    · subst i; rw [support_heisenberg,support_heisenberg]
      exact LowHeisenbergSector.support_compatible hp hinj hA hc (heis_gt_half h) ρ σ α β hβ
    · simp [support,hi,hj]

variable (j : Fin 3)
abbrev S := choiceSupport (choice m r j)
abbrev Fiber (i : Fin 5) := {ρ : Act (R:=R) (A:=A) i // support hp hinj hA hc m r hr h i ρ=S m r j}

theorem allowed (i : Fin 5) (ρ : Fiber hp hinj hA hc m r hr h j i) : allowed3 (choice m r j) i := by
  by_cases hi : i=2
  · exact Or.inr (Or.inl hi)
  · by_cases hj : i=3
    · subst i
      have hh := LowHeisenbergSector.support_admissible hp hinj hA hc (heis_gt_half h) (heis_lcm h) ρ.1
      have hS : LowFactorSupport.Admissible (R:=R) (p:=p) 2 (S m r j) := by
        rw [← ρ.2,support_heisenberg]; exact hh
      rcases (choice_heis_iff hr h j).mp hS with h0|h2
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨h2,rfl⟩)
    · have hs : S m r j=∅ := ρ.2.symm.trans (support_inactive hp hinj hA hc m r hr h i hi hj ρ.1)
      exact Or.inl ((choice_empty_iff _).mp hs)

def fiberMap (i : Fin 5) (ρ : Fiber hp hinj hA hc m r hr h j i) :
    {f : FactorDivisor R A // factorSupport hc hp hA f=S m r j} := by
  by_cases hi : i=2
  · subst i
    exact LowElementarySector.fiberMap hp hinj hA hc 3 (hdeg3 m r hr h) (by decide)
      (M3Equiv R) (S m r j) ⟨ρ.1,by rw [← support_elementary]; exact ρ.2⟩
  · by_cases hj : i=3
    · subst i
      exact LowHeisenbergSector.fiberMap hp hinj hA hc (heis_gt_half h)
        (S m r j) ⟨ρ.1,by rw [← support_heisenberg]; exact ρ.2⟩
    · have hs : S m r j=∅ := ρ.2.symm.trans (support_inactive hp hinj hA hc m r hr h i hi hj ρ.1)
      exact ⟨trivialFactor R A,(factorSupport_trivialFactor hc hp hA).trans hs.symm⟩

theorem fiberMap_surj (i : Fin 5) (ha : allowed3 (choice m r j) i) :
    Function.Surjective (fiberMap hp hinj hA hc m r hr h j i) := by
  intro f
  by_cases hi : i=2
  · subst i
    have hh : LowFactorSupport.Admissible (R:=R) (p:=p) 3 (S m r j) := by
      simpa [dim,hr] using choice_admissible h j
    obtain ⟨ρ,hρ⟩ := LowElementarySector.fiberMap_surj hp hinj hA hc 3 (hdeg3 m r hr h) (by decide) (hlcm3 m r hr h)
      (M3Equiv R) (S m r j) hh f
    refine ⟨⟨ρ.1,(support_elementary hp hinj hA hc m r hr h (show Act (R:=R) (A:=A) 2 from ρ.1)).trans ρ.2⟩,?_⟩
    simp only [fiberMap,dif_pos rfl,dif_neg (by decide : (3:Fin 5)≠2)]
    exact hρ
  · by_cases hj : i=3
    · subst i
      have hh : LowFactorSupport.Admissible (R:=R) (p:=p) 2 (S m r j) := by
        apply (choice_heis_iff hr h j).mpr
        rcases ha with h0|h2|h3
        · exact Or.inl h0
        · contradiction
        · exact Or.inr h3.1
      obtain ⟨ρ,hρ⟩ := LowHeisenbergSector.fiberMap_surj hp hinj hA hc (heis_gt_half h) (heis_lcm h) (S m r j) hh f
      refine ⟨⟨ρ.1,(support_heisenberg hp hinj hA hc m r hr h (show Act (R:=R) (A:=A) 3 from ρ.1)).trans ρ.2⟩,?_⟩
      simpa [fiberMap] using hρ
    · have h0 : (choice m r j).actor=none := ha.resolve_right (fun a=>a.elim hi (fun b=>hj b.2))
      have hs : S m r j=∅ := (choice_empty_iff _).mpr h0
      have hf : f.1=trivialFactor R A := (factorSupport_eq_empty_iff hc hp hinj hA f.1).mp (f.2.trans hs)
      refine ⟨⟨1,by rw [support_inactive hp hinj hA hc m r hr h i hi hj,hs]⟩,Subtype.ext ?_⟩
      simp [fiberMap,hi,hj,hf]

theorem fiberMap_fixed_iff (i : Fin 5) (ρ σ : Fiber hp hinj hA hc m r hr h j i) (u : (ZMod A)ˣ) :
    (∃ α : MulAut (P3.oddModels R i),A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u)) ↔
      factorPow (u : ZMod A) (fiberMap hp hinj hA hc m r hr h j i σ).1 =
        (fiberMap hp hinj hA hc m r hr h j i ρ).1 := by
  by_cases hi : i=2
  · subst i
    simp only [fiberMap,dif_pos rfl]
    exact LowElementarySector.fiberMap_fixed_iff hp hinj hA hc 3 (hdeg3 m r hr h) (by decide)
      (M3Equiv R) (S m r j) ⟨ρ.1,by rw [← support_elementary]; exact ρ.2⟩
      ⟨σ.1,by rw [← support_elementary]; exact σ.2⟩ u
  · by_cases hj : i=3
    · subst i
      simp only [fiberMap,dif_neg (by decide : (3:Fin 5)≠2),dif_pos rfl]
      exact LowHeisenbergSector.fiberMap_fixed_iff hp hinj hA hc (heis_gt_half h)
        (S m r j) ⟨ρ.1,by rw [← support_heisenberg]; exact ρ.2⟩ ⟨σ.1,by rw [← support_heisenberg]; exact σ.2⟩ u
    · have hr' := p3_inactive_trivial hp hA hc m r h i hi hj ρ.1
      have hs' := p3_inactive_trivial hp hA hc m r h i hi hj σ.1
      have h1 : ∃ α : MulAut (P3.oddModels R i),A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u) := by
        rw [hr',hs']; exact ⟨1,fun _=>rfl⟩
      have h2 : factorPow (u : ZMod A) (fiberMap hp hinj hA hc m r hr h j i σ).1 =
          (fiberMap hp hinj hA hc m r hr h j i ρ).1 := by
        simp only [fiberMap,dif_neg hi,dif_neg hj]
        exact LowPaddedSector.factorPow_trivial hp hinj hA hc u
      exact iff_of_true h1 h2

#print axioms support_admissible
#print axioms support_compatible
#print axioms allowed
#print axioms fiberMap_surj
#print axioms fiberMap_fixed_iff
end Kourovka1599.R23P3Sector
