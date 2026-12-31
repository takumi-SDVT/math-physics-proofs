import Kourovka.A5.CenterP2Class
import Kourovka.A5.ChainClass
import Kourovka.AbelianP4Distinct
import Kourovka.GnuCount
import Mathlib.Logic.Equiv.Fin.Basic

/-! Fifteen explicit isomorphism classes for p^4, p > 3, using the original gnu. -/
noncomputable section
namespace Kourovka1599.A5.P4Count
open Subgroup
open scoped IsMulCommutative
open Kourovka.A5.CentralModels
open ChainClass ChainParameterOrbits CenterP2Class

def centralTagEquiv : I ≃ Fin 6 where
  toFun
  | .C0 => 0
  | .C1 => 1
  | .E0 => 2
  | .EL => 3
  | .ET => 4
  | .E2 => 5
  invFun
  | ⟨0,_⟩ => .C0
  | ⟨1,_⟩ => .C1
  | ⟨2,_⟩ => .E0
  | ⟨3,_⟩ => .EL
  | ⟨4,_⟩ => .ET
  | ⟨5,_⟩ => .E2
  left_inv i := by cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

abbrev Tag := Fin 5 ⊕ (I ⊕ OrbitTag)

def tagEquiv : Tag ≃ Fin 15 :=
  (Equiv.sumCongr (Equiv.refl (Fin 5))
    ((Equiv.sumCongr centralTagEquiv orbitTagEquivFin4).trans finSumFinEquiv)).trans finSumFinEquiv

def counts : Fin 5 → Fin 4 → ℕ :=
  ![![4,0,0,0], ![2,1,0,0], ![0,2,0,0], ![1,0,1,0], ![0,0,0,1]]

theorem counts_cases (i : Fin 5) :
    counts i = ![4,0,0,0] ∨ counts i = ![2,1,0,0] ∨ counts i = ![0,2,0,0] ∨
    counts i = ![1,0,1,0] ∨ counts i = ![0,0,0,1] := by fin_cases i <;> simp [counts]

theorem counts_injective : Function.Injective counts := by decide

theorem ab_size (p : ℕ) (i : Fin 5) : Nat.card (AbModel p (counts i)) = p^4 := by
  rw [Nat.card_pi]
  simp only [Nat.card_zmod, Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_four]
  fin_cases i <;> simp [counts] <;> ring

variable (p : ℕ) [Fact p.Prime] [Fact (3 < p)]

def model : Tag → GModel
  | .inl i => ⟨Multiplicative (AbModel p (counts i))⟩
  | .inr (.inl i) => ⟨IModel p i⟩
  | .inr (.inr i) => ⟨ChainClass.Model p i⟩

theorem model_card (i : Tag) : Nat.card (model p i) = p^4 := by
  rcases i with a | (b|c)
  · exact ab_size p a
  · exact (Kourovka.A5.CentralModels.model (Fact.out : p.Prime) (Fact.out : 3 < p) b).1
  · exact ChainClass.model_size c

theorem center_card (i : Tag) :
    Nat.card (center (model p i)) =
    match i with | .inl _ => p^4 | .inr (.inl _) => p^2 | .inr (.inr _) => p := by
  rcases i with a | (b|c)
  · change Nat.card (center (Multiplicative (AbModel p (counts a)))) = p^4
    haveI : IsMulCommutative (Multiplicative (AbModel p (counts a))) :=
      IsMulCommutative.of_comm mul_comm
    rw [Subgroup.center_eq_top, Subgroup.card_top]
    exact ab_size p a
  · exact (Kourovka.A5.CentralModels.model (Fact.out : p.Prime) (Fact.out : 3 < p) b).2.2.1
  · exact ChainClass.model_center_size c

theorem model_distinct (i j : Tag) (e : model p i ≃* model p j) : i = j := by
  have hp : p.Prime := Fact.out
  have hp2 : 1 < p := hp.one_lt
  have h12 : p < p^2 := by nlinarith
  have h24 : p^2 < p^4 := (Nat.pow_lt_pow_iff_right hp2).mpr (by decide)
  have hc := (center_card p i).symm.trans ((Nat.card_congr (Subgroup.centerCongr e).toEquiv).trans (center_card p j))
  rcases i with a | (b|c) <;> rcases j with a' | (b'|c')
  · congr 1
    apply counts_injective
    exact abelian_models_distinct hp (counts_cases a) (counts_cases a') (AddEquiv.toMultiplicative.symm e)
  · exact False.elim (h24.ne hc.symm)
  · exact False.elim ((h12.trans h24).ne hc.symm)
  · exact False.elim (h24.ne hc)
  · have h := Kourovka.A5.CentralModels.models_distinct hp (Fact.out : 3 < p) b b' e
    subst b'
    rfl
  · exact False.elim (h12.ne hc.symm)
  · exact False.elim ((h12.trans h24).ne hc)
  · exact False.elim (h12.ne hc)
  · have h := (ChainClass.models_iso_iff c c').mp ⟨e⟩
    subst c'
    rfl

theorem model_complete (G : Type) [Group G] (hG : Nat.card G = p^4) :
    ∃ i : Tag, Nonempty (G ≃* model p i) := by
  classical
  have hp : p.Prime := Fact.out
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  by_cases hc : IsMulCommutative G
  · letI : IsMulCommutative G := hc
    obtain ⟨c,hc,⟨e⟩⟩ := abelian_p4_exists (G := Additive G) hp hG
    have hh : ∃ i : Fin 5, counts i = c := by
      rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    obtain ⟨i,hi⟩ := hh
    rw [← hi] at e
    refine ⟨.inl i, ?_⟩
    change Nonempty (G ≃* Multiplicative (AbModel p (counts i)))
    exact ⟨AddEquiv.toMultiplicativeRight e⟩
  · rcases CenterSplit.center_card_cases hG hc with hz | hz
    · obtain ⟨i,⟨e⟩,_⟩ := ChainClass.small_center_class G hG hz
      exact ⟨.inr (.inr i),⟨e.symm⟩⟩
    · let ctx : CentralPower.BranchIContext G p := ⟨Fact.out,hG,hz,hc⟩
      obtain ⟨i,hi,_⟩ := center_p2_class ctx
      exact ⟨.inr (.inl i),hi⟩

theorem gnu_prime_four : gnu (p^4) = 15 := by
  have hp : p.Prime := Fact.out
  refine gnu_eq_of_models (pow_pos hp.pos _) (fun i => model p (tagEquiv.symm i))
    (fun i => model_card p _) ?_ ?_
  · rintro i j ⟨e⟩
    exact tagEquiv.symm.injective (model_distinct p _ _ e)
  · intro G _ hG
    obtain ⟨i,hi⟩ := model_complete p G hG
    refine ⟨tagEquiv i, ?_⟩
    change Nonempty (G ≃* model p (tagEquiv.symm (tagEquiv i)))
    rw [tagEquiv.symm_apply_apply]
    exact hi

#print axioms ab_size
#print axioms model_card
#print axioms center_card
#print axioms model_distinct
#print axioms model_complete
#print axioms gnu_prime_four
end Kourovka1599.A5.P4Count
