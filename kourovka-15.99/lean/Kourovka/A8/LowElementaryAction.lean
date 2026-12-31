import Kourovka.A8.LowPaddedSector
import Kourovka.A8.ElementaryActionBridge
import Kourovka.P3Count

/-! Connect actual elementary p-group actor homomorphisms to the generic
one-moving factor sectors, retaining the same actor automorphism. -/
noncomputable section
namespace Kourovka.A8.LowElementaryAction
open Kourovka1599.RootCoordinates FactorSupport RowShapes SimpleSplit BlockInvariant
open LowPaddedSector RootBlockLink ElementaryActionBridge ActorCoordinates
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I→ℕ}
variable (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) (hA : A=∏ i,p i)
variable (hc : Nat.Coprime R A) (n : ℕ)
variable (hdeg : ∀ i,n<2*orderOf (R : ZMod (p i))) (hn : 0<n)
abbrev V := Fin n → ZMod R
variable {G : Type*} [Group G] (e : G ≃* Multiplicative (V (R:=R) n))

def actEquiv : (C A →* MulAut G) ≃ (C A →* MulAut (Multiplicative (V (R:=R) n))) where
  toFun ρ := (MulAut.congr e).toMonoidHom.comp ρ
  invFun σ := (MulAut.congr e).symm.toMonoidHom.comp σ
  left_inv ρ := MonoidHom.ext (fun x => (MulAut.congr e).symm_apply_apply (ρ x))
  right_inv σ := MonoidHom.ext (fun x => (MulAut.congr e).apply_symm_apply (σ x))

def opEquiv : (C A →* MulAut G) ≃ FiniteOrderOp (ZMod R) (V (R:=R) n) A :=
  (actEquiv n e).trans (actionOpEquiv R (V (R:=R) n) A)

theorem dimV : Module.finrank (ZMod R) (V (R:=R) n) = n := by simp [V]

def multisetEquiv : OpClasses (ZMod R) (V (R:=R) n) A ≃ DivisorMultiset (ZMod R) A n :=
  (glEquiv (V (R:=R) n) (OperatorSector.cast_ne_zero hc)).trans
    { toFun := fun x => ⟨x.1,x.2.trans (dimV n)⟩
      invFun := fun x => ⟨x.1,x.2.trans (dimV n).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def factorOfAction (ρ : C A →* MulAut G) : FactorN (R:=R) (A:=A) n :=
  (padEquiv hp hinj hA hc n hdeg hn).symm
    (multisetEquiv hc n (Quotient.mk _ (opEquiv n e ρ)))

theorem factorOfAction_surj : Function.Surjective (factorOfAction hp hinj hA hc n hdeg hn e) := by
  intro f
  obtain ⟨T,hT⟩ := Quotient.exists_rep ((multisetEquiv hc n).symm ((padEquiv hp hinj hA hc n hdeg hn) f))
  refine ⟨(opEquiv n e).symm T,?_⟩
  unfold factorOfAction
  rw [Equiv.apply_symm_apply,hT,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem act_compatible_iff (ρ σ : C A →* MulAut G)
    (α : MulAut G) (β : MulAut (C A)) :
    A3.Compatible ρ σ α β ↔ A3.Compatible (actEquiv n e ρ) (actEquiv n e σ) ((MulAut.congr e) α) β := by
  rw [compatible_iff_comm,compatible_iff_comm]
  let E := MulAut.congr e
  change α * ρ (g A) = σ (g A)^_ * α ↔ E α * E (ρ (g A)) = E (σ (g A))^_ * E α
  simpa only [map_mul,map_pow] using (E.injective.eq_iff (a:=α * ρ (g A)) (b:=σ (g A)^((actorUnits A β : ZMod A)).val * α)).symm

theorem compatible_factor_iff (ρ σ : C A →* MulAut G) (u : (ZMod A)ˣ) :
    (∃ α : MulAut G, A3.Compatible ρ σ α ((actorUnits A).symm u)) ↔
      factorPow (u : ZMod A) (factorOfAction hp hinj hA hc n hdeg hn e σ).1 =
        (factorOfAction hp hinj hA hc n hdeg hn e ρ).1 := by
  rw [← padMap_power_iff hp hinj hA hc n]
  have hm (τ : C A →* MulAut G) :
      padMap n (factorOfAction hp hinj hA hc n hdeg hn e τ) =
        multisetEquiv hc n (Quotient.mk _ (opEquiv n e τ)) :=
    (padEquiv hp hinj hA hc n hdeg hn).apply_symm_apply _
  rw [hm,hm]
  change _ ↔ ((glEquiv (V (R:=R) n) (OperatorSector.cast_ne_zero hc)
    (Quotient.mk _ (opEquiv n e σ))).1.map (unitBlockEquiv hc u)) =
      (glEquiv (V (R:=R) n) (OperatorSector.cast_ne_zero hc)
    (Quotient.mk _ (opEquiv n e ρ))).1
  rw [← GLPower.gl_iff_power (OperatorSector.cast_ne_zero hc) hc]
  constructor
  · rintro ⟨α,hα⟩
    obtain ⟨l,hl⟩ := (ElementaryActionBridge.orbit_iff R (V (R:=R) n) A
      (actEquiv n e ρ) (actEquiv n e σ) u).mp
      ⟨(MulAut.congr e) α,(act_compatible_iff n e ρ σ α _).mp hα⟩
    exact ⟨l.symm,hl.symm⟩
  · rintro ⟨l,hl⟩
    obtain ⟨α,hα⟩ := (ElementaryActionBridge.orbit_iff R (V (R:=R) n) A
      (actEquiv n e ρ) (actEquiv n e σ) u).mpr ⟨l.symm,hl.symm⟩
    refine ⟨(MulAut.congr e).symm α,(act_compatible_iff n e ρ σ _ _).mpr ?_⟩
    simpa only [MulEquiv.apply_symm_apply] using hα

def M3Equiv (p : ℕ) : Kourovka1599.P3.M3 p ≃* Multiplicative (Fin 3 → ZMod p) where
  toFun x := Multiplicative.ofAdd ![x.1.toAdd,x.2.1.toAdd,x.2.2.toAdd]
  invFun x := (Multiplicative.ofAdd (x.toAdd 0),Multiplicative.ofAdd (x.toAdd 1),
    Multiplicative.ofAdd (x.toAdd 2))
  left_inv x := by rfl
  right_inv x := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl

#print axioms factorOfAction_surj
#print axioms compatible_factor_iff
#print axioms M3Equiv
end Kourovka.A8.LowElementaryAction
