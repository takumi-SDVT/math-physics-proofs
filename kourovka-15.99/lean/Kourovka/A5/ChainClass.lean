import Kourovka.A5.ChainRecognition
import Kourovka.A5.ChainCanonicalFrame
import Kourovka.A5.ChainParameterOrbits
/-! Actual classification of all groups of order p^4 with center p. -/
noncomputable section
namespace Kourovka1599.A5.ChainClass
open Kourovka.A5.ChainModels
open ChainRecognition ChainCanonicalFrame ChainChange ChainParameterOrbits
variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)]

theorem model_iso_iff_paramRel (s t s' t' : ZMod p) :
    Nonempty (M s t ≃* M s' t') ↔ ParamRel p (s,t) (s',t') := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨u,w,k,_,ht,hs⟩ :=
      change_of_frames_iso e (canonicalFrame s t) (canonicalFrame s' t') (Fact.out : 3 < p)
    exact ⟨u,w,k,by simpa using ht,by simpa using hs⟩
  · intro hr
    have h := (exists_frame_iff (canonicalFrame s t) (Fact.out : 3 < p) s' t').mpr
      (by simpa [ParamRel] using hr)
    obtain ⟨E,hs,ht⟩ := h
    have he : Nonempty (M E.s E.t ≃* M s t) := ⟨recognizeFrame E⟩
    rw [hs,ht] at he
    obtain ⟨e⟩ := he
    exact ⟨e.symm⟩

abbrev Model (p : ℕ) [Fact p.Prime] [Fact (3 < p)] (i : OrbitTag) :=
  M (rep p i).1 (rep p i).2

theorem model_size (i : OrbitTag) : Nat.card (Model p i) = p^4 :=
  size (rep p i).1 (rep p i).2

theorem model_center_size (i : OrbitTag) : Nat.card (Subgroup.center (Model p i)) = p :=
  center_size (rep p i).1 (rep p i).2

theorem models_iso_iff (i j : OrbitTag) :
    Nonempty (Model p i ≃* Model p j) ↔ i = j := by
  rw [model_iso_iff_paramRel]
  exact paramRel_rep_rep_iff p (Fact.out : 3 < p) i j

theorem small_center_class (G : Type*) [Group G] [Finite G]
    (g : Nat.card G = p^4) (z : Nat.card (Subgroup.center G) = p) :
    ∃! i : OrbitTag, Nonempty (Model p i ≃* G) := by
  obtain ⟨s,t,⟨e⟩⟩ := smallCenter_is_model g z
  let i := orbitTag p (s,t)
  have hr := paramRel_rep_orbitTag p (Fact.out : 3 < p) (s,t)
  obtain ⟨ei⟩ := (model_iso_iff_paramRel s t (rep p i).1 (rep p i).2).mpr hr
  let em : Model p i ≃* G := ei.symm.trans e
  refine ⟨i,⟨em⟩,?_⟩
  rintro j ⟨ej⟩
  exact (models_iso_iff j i).mp ⟨ej.trans em.symm⟩

#print axioms model_iso_iff_paramRel
#print axioms model_size
#print axioms model_center_size
#print axioms models_iso_iff
#print axioms small_center_class
end Kourovka1599.A5.ChainClass
