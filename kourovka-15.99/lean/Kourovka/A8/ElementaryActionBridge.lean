import Kourovka.ActorCoordinates
import Kourovka.A8.OperatorSector
import Kourovka.A5.P4Count

/-! Identify cyclic actor homomorphisms on the actual elementary
abelian group with finite-order linear operators. Compatibility is the
same common actor unit, with the precise A3 orientation. -/
noncomputable section
namespace Kourovka.A8.ElementaryActionBridge
open Kourovka.A8.SimpleSplit Kourovka.A8.BlockInvariant OperatorSector
open ActorCoordinates
open Multiplicative

variable (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V]

def autLinear : MulAut (Multiplicative V) ≃* (V ≃ₗ[ZMod p] V) where
  toFun a :=
    let f : V ≃+ V := a.toAdditive
    { f with
      map_smul' := fun s v => by
        have h : ∀ r : ZMod p, ∀ w : V, r • w = r.val • w := fun r w => by
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
        rw [h,h,RingHom.id_apply]
        exact map_nsmul f s.val v }
  invFun e := e.toAddEquiv.toMultiplicative
  left_inv a := by ext x; rfl
  right_inv e := by ext x; rfl
  map_mul' a b := by ext x; rfl

def endHom : MulAut (Multiplicative V) →* Module.End (ZMod p) V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (autLinear p V).toMonoidHom

theorem endHom_inj : Function.Injective (endHom p V) := by
  intro a b h
  apply (autLinear p V).injective
  apply LinearEquiv.ext
  exact LinearMap.congr_fun h

variable (A : ℕ) [NeZero A]

def fromOp (T : FiniteOrderOp (ZMod p) V A) : V ≃ₗ[ZMod p] V := by
  have hpos : 0<A := NeZero.pos A
  refine LinearEquiv.ofLinearMap T.1 (T.1^(A-1)) ?_ ?_
  · change T.1*T.1^(A-1)=1
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤A),T.2]
  · change T.1^(A-1)*T.1=1
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤A),T.2]

@[simp] theorem fromOp_linear (T : FiniteOrderOp (ZMod p) V A) :
    (fromOp p V A T).toLinearMap = T.1 := rfl

def homOp (ρ : C A →* MulAut (Multiplicative V)) : FiniteOrderOp (ZMod p) V A :=
  ⟨endHom p V (ρ (g A)), by rw [← map_pow,map_pow_card,map_one]⟩

def opHom (T : FiniteOrderOp (ZMod p) V A) : C A →* MulAut (Multiplicative V) :=
  (atGen A _).symm ⟨(autLinear p V).symm (fromOp p V A T), by
    apply endHom_inj p V
    rw [map_pow,map_one]
    change (fromOp p V A T).toLinearMap ^ A = 1
    rw [fromOp_linear,T.2]⟩

theorem homOp_opHom (T : FiniteOrderOp (ZMod p) V A) :
    homOp p V A (opHom p V A T) = T := by
  apply Subtype.ext
  unfold homOp opHom
  have h := congrArg Subtype.val ((atGen A (MulAut (Multiplicative V))).apply_symm_apply
    (⟨(autLinear p V).symm (fromOp p V A T), by
      apply endHom_inj p V
      rw [map_pow,map_one]
      change (fromOp p V A T).toLinearMap ^ A=1
      rw [fromOp_linear,T.2]⟩))
  change (atGen A (MulAut (Multiplicative V))).symm _ (g A) =
    (autLinear p V).symm (fromOp p V A T) at h
  change endHom p V ((atGen A (MulAut (Multiplicative V))).symm _ (g A)) = T.1
  rw [h]
  change (fromOp p V A T).toLinearMap = T.1
  exact fromOp_linear p V A T

def actionOpEquiv : (C A →* MulAut (Multiplicative V)) ≃ FiniteOrderOp (ZMod p) V A where
  toFun := homOp p V A
  invFun := opHom p V A
  right_inv := homOp_opHom p V A
  left_inv ρ := by
    apply hom_ext A
    apply endHom_inj p V
    exact congrArg Subtype.val (homOp_opHom p V A (homOp p V A ρ))

theorem compatible_iff_intertwines (ρ σ : C A →* MulAut (Multiplicative V))
    (α : MulAut (Multiplicative V)) (β : MulAut (C A)) :
    A3.Compatible ρ σ α β ↔
      Intertwines (autLinear p V α) (homOp p V A ρ).1
        ((homOp p V A σ).1 ^ ((actorUnits A β : ZMod A)).val) := by
  rw [compatible_iff_comm]
  unfold Intertwines
  change α * ρ (g A) = σ (g A)^_ * α ↔
    endHom p V α * endHom p V (ρ (g A)) =
    endHom p V (σ (g A))^_ * endHom p V α
  constructor
  · intro h
    simpa only [map_mul,map_pow] using congrArg (endHom p V) h
  · intro h
    apply endHom_inj p V
    simpa only [map_mul,map_pow] using h

theorem orbit_iff (ρ σ : C A →* MulAut (Multiplicative V)) (u : (ZMod A)ˣ) :
    (∃ α : MulAut (Multiplicative V), A3.Compatible ρ σ α ((actorUnits A).symm u)) ↔
    ∃ e : V ≃ₗ[ZMod p] V, Intertwines e (homOp p V A ρ).1 ((homOp p V A σ).1^(u : ZMod A).val) := by
  constructor
  · rintro ⟨α,h⟩
    refine ⟨autLinear p V α,?_⟩
    have h' := (compatible_iff_intertwines p V A ρ σ α ((actorUnits A).symm u)).mp h
    simpa using h'
  · rintro ⟨e,h⟩
    refine ⟨(autLinear p V).symm e,?_⟩
    apply (compatible_iff_intertwines p V A ρ σ _ _).mpr
    simpa using h

#print axioms actionOpEquiv
#print axioms compatible_iff_intertwines
#print axioms orbit_iff
end Kourovka.A8.ElementaryActionBridge
