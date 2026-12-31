import Kourovka.A5.P4Count
import Kourovka.Deg3

/-! Identify exactly the elementary model and instantiate Duet's
degree-three/four rigidity on all other models. -/
noncomputable section
namespace Kourovka1599.A5.ElementaryModel
open Kourovka1599.A5.P4Count
open Kourovka.A5.CentralModels

variable (p : ℕ) [Fact p.Prime] [Fact (3<p)]

def elementaryEquiv : model p (.inl 0) ≃* Multiplicative (Fin 4 → ZMod p) where
  toFun f := Multiplicative.ofAdd (fun i => (ZMod.ringEquivCongr (pow_one p)) (f.toAdd ⟨0,i⟩))
  invFun z := Multiplicative.ofAdd fun ⟨v,i⟩ =>
    match v,i with
    | ⟨0,_⟩, ⟨i,h⟩ => (ZMod.ringEquivCongr (pow_one p)).symm (z.toAdd ⟨i,h⟩)
    | ⟨1,_⟩, ⟨_,h⟩ => False.elim (by simp [counts] at h)
    | ⟨2,_⟩, ⟨_,h⟩ => False.elim (by simp [counts] at h)
    | ⟨3,_⟩, ⟨_,h⟩ => False.elim (by simp [counts] at h)
  left_inv f := by
    apply Multiplicative.toAdd.injective
    funext ⟨v,i⟩
    fin_cases v
    · fin_cases i <;> first | rfl | exact RingEquiv.symm_apply_apply _ _
    · exact False.elim (by have := i.isLt; simp [counts] at this)
    · exact False.elim (by have := i.isLt; simp [counts] at this)
    · exact False.elim (by have := i.isLt; simp [counts] at this)
  right_inv z := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> first | rfl | exact RingEquiv.apply_symm_apply _ _
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    funext i
    exact map_add (ZMod.ringEquivCongr (pow_one p)) _ _

theorem elementary_iff (i : Tag) :
    ((∀ a b : model p i, a*b=b*a) ∧ ∀ g : model p i, g^p=1) ↔ i=.inl 0 := by
  constructor
  · rintro ⟨hcomm,hpow⟩
    let G := model p i
    letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
    letI : Module (ZMod p) (Additive G) :=
      AddCommGroup.zmodModule (fun g => by
        change Additive.ofMul (g.toMul^p)=0
        rw [hpow]; rfl)
    have hc : Nat.card (Additive G)=p^4 := model_card p i
    letI : Finite (Additive G) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    letI : Fintype (Additive G) := Fintype.ofFinite _
    have hdim : Module.finrank (ZMod p) (Additive G)=4 := by
      have h := Module.card_eq_pow_finrank (K:=ZMod p) (V:=Additive G)
      rw [ZMod.card,Fintype.card_eq_nat_card,hc] at h
      exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h.symm
    have he : Module.finrank (ZMod p) (Additive G) =
        Module.finrank (ZMod p) (Fin 4 → ZMod p) := by simpa using hdim
    letI mf : Module.Finite (ZMod p) (Additive G) := Module.Finite.of_finite
    letI ff : Module.Free (ZMod p) (Additive G) := Module.Free.of_divisionRing (ZMod p) (Additive G)
    obtain ⟨e⟩ := @FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (ZMod p) (Additive G) (Fin 4 → ZMod p) _ _ _ ff _ _ _ _ mf _ he
    let m : G ≃* Multiplicative (Fin 4 → ZMod p) :=
      AddEquiv.toMultiplicativeRight e.toAddEquiv
    exact model_distinct p i (.inl 0) (m.trans (elementaryEquiv p).symm)
  · rintro rfl
    let e := elementaryEquiv p
    constructor
    · intro a b
      apply e.injective
      rw [map_mul,map_mul,mul_comm]
    · intro a
      apply e.injective
      rw [map_pow,map_one]
      apply Multiplicative.toAdd.injective
      change p • (e a).toAdd = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]

#print axioms elementaryEquiv
#print axioms elementary_iff
end Kourovka1599.A5.ElementaryModel
