import Kourovka.HeisenbergFixedActor
import Kourovka.A8.LowElementarySector

/-! Use G20 directly at the full coprime composite actor: actual Heisenberg
actions project to elementary plane actions, preserving the same actor
automorphism, triviality, and surjectivity onto all plane actions. -/
noncomputable section
namespace Kourovka.A8.LowHeisenbergSector
open Kourovka1599 P3Group HeisenbergPlane HeisenbergFixedActor ActorCoordinates
open Kourovka1599.RootCoordinates FactorSupport LowElementaryAction LowFactorSupport
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]

def planeEquiv : Multiplicative (Plane R) ≃* Multiplicative (V (R:=R) 2) where
  toFun x := Multiplicative.ofAdd ![x.toAdd.1,x.toAdd.2]
  invFun x := Multiplicative.ofAdd (x.toAdd 0,x.toAdd 1)
  left_inv _ := rfl
  right_inv x := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl

abbrev lin := ElementaryActionBridge.autLinear R (Plane R)

def project (ρ : C A →* MulAut (HeisenbergGroup R)) :
    C A →* MulAut (Multiplicative (Plane R)) :=
  lin.symm.toMonoidHom.comp ((pi R).comp ρ)

theorem project_surj : Function.Surjective (project (R:=R) (A:=A)) := by
  intro σ
  let ρ := liftAction R (by have := (Fact.out : 3<R); omega) (lin.toMonoidHom.comp σ)
  refine ⟨ρ,MonoidHom.ext fun a=>?_⟩
  change lin.symm (pi R (ρ a)) = σ a
  rw [show pi R (ρ a)=lin (σ a) from pi_liftAction R _ _ _,MulEquiv.symm_apply_apply]

theorem project_eq_one_iff (hc : R.Coprime A) (ρ : C A →* MulAut (HeisenbergGroup R)) :
    project ρ=1 ↔ ρ=1 := by
  rw [← pi_comp_eq_one_iff R hc ρ]
  constructor
  · intro h
    apply MonoidHom.ext
    intro a
    apply lin.symm.injective
    have ha := DFunLike.congr_fun h a
    change lin.symm (pi R (ρ a)) = 1 at ha
    simpa using ha
  · intro h
    apply MonoidHom.ext
    intro a
    change lin.symm (pi R (ρ a))=1
    have ha := DFunLike.congr_fun h a
    change pi R (ρ a)=1 at ha
    rw [ha,map_one]

theorem project_compatible_iff (hc : R.Coprime A) (ρ σ : C A →* MulAut (HeisenbergGroup R)) (β : MulAut (C A)) :
    (∃ α : MulAut (HeisenbergGroup R), A3.Compatible ρ σ α β) ↔
      ∃ α : MulAut (Multiplicative (Plane R)), A3.Compatible (project ρ) (project σ) α β := by
  rw [fixedBeta_compatible_iff R (by have := (Fact.out : 3<R); omega) hc]
  constructor
  · rintro ⟨E,hE⟩
    refine ⟨lin.symm E,fun a=>?_⟩
    apply lin.injective
    rw [ActorCoordinates.conj_eq_mul,map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]
    change pi R (σ (β a)) = E * pi R (ρ a) * E⁻¹
    rw [← linearEquiv_conj_eq_mul]
    exact hE a
  · rintro ⟨α,hα⟩
    refine ⟨lin α,fun a=>?_⟩
    have h := hα a
    rw [ActorCoordinates.conj_eq_mul] at h
    have h' := congrArg lin h
    rw [map_mul,map_mul,map_inv] at h'
    change pi R (σ (β a)) = lin α * pi R (ρ a) * (lin α)⁻¹ at h'
    rw [linearEquiv_conj_eq_mul]
    exact h'

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I→ℕ}
variable (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) (hA : A=∏ i,p i)
variable (hc : R.Coprime A)
variable (hdeg : ∀ i,2<2*orderOf (R : ZMod (p i)))
variable (hlcm : ∀ i j,i≠j → 2<Nat.lcm (orderOf (R : ZMod (p i))) (orderOf (R : ZMod (p j))))

def support (ρ : C A →* MulAut (HeisenbergGroup R)) : Finset I :=
  LowElementarySector.support hp hinj hA hc 2 hdeg (by decide) planeEquiv (project ρ)

include hlcm in
theorem support_admissible (ρ : C A →* MulAut (HeisenbergGroup R)) :
    Admissible (R:=R) (p:=p) 2 (support hp hinj hA hc hdeg ρ) :=
  LowElementarySector.support_admissible hp hinj hA hc 2 hdeg (by decide) hlcm planeEquiv (project ρ)

theorem support_empty_iff (ρ : C A →* MulAut (HeisenbergGroup R)) :
    support hp hinj hA hc hdeg ρ=∅ ↔ ρ=1 :=
  (LowElementarySector.support_empty_iff hp hinj hA hc 2 hdeg (by decide) planeEquiv _).trans
    (project_eq_one_iff hc ρ)

theorem support_compatible (ρ σ : C A →* MulAut (HeisenbergGroup R))
    (α : MulAut (HeisenbergGroup R)) (β : MulAut (C A)) (h : A3.Compatible ρ σ α β) :
    support hp hinj hA hc hdeg ρ=support hp hinj hA hc hdeg σ := by
  obtain ⟨a,ha⟩ := (project_compatible_iff hc ρ σ β).mp ⟨α,h⟩
  exact LowElementarySector.support_compatible hp hinj hA hc 2 hdeg (by decide) planeEquiv _ _ a β ha

variable (S : Finset I) (hs : Admissible (R:=R) (p:=p) 2 S)
abbrev Fiber := {ρ : C A →* MulAut (HeisenbergGroup R) // support hp hinj hA hc hdeg ρ=S}
def fiberMap (ρ : Fiber hp hinj hA hc hdeg S) :
    {f : FactorDivisor R A // factorSupport hc hp hA f=S} :=
  LowElementarySector.fiberMap hp hinj hA hc 2 hdeg (by decide) planeEquiv S ⟨project ρ.1,ρ.2⟩

include hlcm hs in
theorem fiberMap_surj : Function.Surjective (fiberMap hp hinj hA hc hdeg S) := by
  intro f
  obtain ⟨τ,hτ⟩ := LowElementarySector.fiberMap_surj hp hinj hA hc 2 hdeg (by decide) hlcm planeEquiv S hs f
  obtain ⟨ρ,hρ⟩ := project_surj τ.1
  have hr : support hp hinj hA hc hdeg ρ=S := by unfold support; rw [hρ]; exact τ.2
  refine ⟨⟨ρ,hr⟩,?_⟩
  unfold fiberMap
  have hh : (⟨project ρ,hr⟩ : LowElementarySector.Fiber hp hinj hA hc 2 hdeg (by decide) planeEquiv S)=τ :=
    Subtype.ext hρ
  rw [hh,hτ]

theorem fiberMap_fixed_iff (ρ σ : Fiber hp hinj hA hc hdeg S) (u : (ZMod A)ˣ) :
    (∃ α : MulAut (HeisenbergGroup R), A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u)) ↔
      factorPow (u : ZMod A) (fiberMap hp hinj hA hc hdeg S σ).1 =
        (fiberMap hp hinj hA hc hdeg S ρ).1 :=
  (project_compatible_iff hc ρ.1 σ.1 ((actorUnits A).symm u)).trans
    (LowElementarySector.fiberMap_fixed_iff hp hinj hA hc 2 hdeg (by decide) planeEquiv S
      ⟨project ρ.1,ρ.2⟩ ⟨project σ.1,σ.2⟩ u)

#print axioms project_surj
#print axioms project_eq_one_iff
#print axioms project_compatible_iff
#print axioms support_admissible
#print axioms support_empty_iff
#print axioms support_compatible
#print axioms fiberMap_surj
#print axioms fiberMap_fixed_iff
end Kourovka.A8.LowHeisenbergSector
