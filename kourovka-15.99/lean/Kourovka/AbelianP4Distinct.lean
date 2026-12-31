import Kourovka.AbelianP4
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic

/-!
Duet (local fact L1, abelian part). The five models `AbModel p c` are pairwise non-isomorphic.
Invariants: the number of `x` with `p • x = 0` (equal to `p ^ (number of cyclic factors)`), and
whether `p^2 • x = 0` for all `x`.
-/

namespace Kourovka1599

open Fintype

theorem card_zmod_pow_torsion {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Nat.card {y : ZMod (p ^ e) // p • y = 0} = p := by
  classical
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsAddCyclic.card_nsmul_eq_zero_le hp.pos
  · let φ : Fin p → {y : ZMod (p ^ e) // p • y = 0} := fun j =>
      ⟨((j.val * p ^ (e - 1) : ℕ) : ZMod (p ^ e)), by
        rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        refine ⟨j.val, ?_⟩
        have : p * p ^ (e - 1) = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
        rw [← this]; ring⟩
    have hlt : ∀ j : Fin p, j.val * p ^ (e - 1) < p ^ e := by
      intro j
      have : p * p ^ (e - 1) = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
      rw [← this]
      exact Nat.mul_lt_mul_of_pos_right j.2 (pow_pos hp.pos _)
    have hinj : Function.Injective φ := by
      intro a b hab
      have h := congrArg Subtype.val hab
      simp only [φ] at h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt a), Nat.mod_eq_of_lt (hlt b)] at h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h)
    simpa using Nat.card_le_card_of_injective φ hinj

theorem card_torsion_abModel {p : ℕ} (hp : p.Prime) (c : Fin 4 → ℕ) :
    Nat.card {x : AbModel p c // p • x = 0} = p ^ (∑ v, c v) := by
  classical
  have e : {x : AbModel p c // p • x = 0} ≃
      ((i : Σ v : Fin 4, Fin (c v)) → {y : ZMod (p ^ (i.1.val + 1)) // p • y = 0}) := by
    refine (Equiv.subtypeEquivRight ?_).trans Equiv.subtypePiEquivPi
    intro x
    constructor
    · intro h i; exact congrFun h i
    · intro h; funext i; exact h i
  rw [Nat.card_congr e, Nat.card_pi]
  rw [Finset.prod_congr rfl (fun i _ => card_zmod_pow_torsion hp (Nat.succ_le_succ (Nat.zero_le _)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_sigma]
  simp

theorem card_torsion_congr {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (p : ℕ) :
    Nat.card {x : M // p • x = 0} = Nat.card {x : N // p • x = 0} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv (fun x => by
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [← map_nsmul, map_eq_zero_iff e e.injective]))

theorem exp_p2_of_congr {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (n : ℕ)
    (h : ∀ y : N, n • y = 0) : ∀ x : M, n • x = 0 := by
  intro x
  apply e.injective
  rw [map_nsmul, h, map_zero]

theorem abModel_0200_exp {p : ℕ} : ∀ x : AbModel p ![0, 2, 0, 0], (p ^ 2) • x = 0 := by
  intro x
  funext ⟨v, j⟩
  fin_cases v
  · exact j.elim0
  · show (p ^ 2) • x ⟨1, j⟩ = 0
    rw [nsmul_eq_mul]
    have : ((p ^ 2 : ℕ) : ZMod (p ^ (1 + 1))) = 0 := ZMod.natCast_self _
    simp
  · exact j.elim0
  · exact j.elim0

theorem abModel_1010_not_exp {p : ℕ} (hp : p.Prime) : ¬ ∀ x : AbModel p ![1, 0, 1, 0], (p ^ 2) • x = 0 := by
  classical
  intro h
  let i : Σ v : Fin 4, Fin (![1, 0, 1, 0] v) := ⟨2, ⟨0, by decide⟩⟩
  have := congrFun (h (Pi.single i 1)) i
  simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, nsmul_eq_mul, mul_one] at this
  have hlt : p ^ 2 < p ^ (2 + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have : ((p ^ 2 : ℕ) : ZMod (p ^ (2 + 1))) = 0 := by exact_mod_cast this
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd (pow_pos hp.pos _) this) (by omega)

theorem abelian_models_distinct {p : ℕ} (hp : p.Prime) {c c' : Fin 4 → ℕ}
    (hc : c = ![4, 0, 0, 0] ∨ c = ![2, 1, 0, 0] ∨ c = ![0, 2, 0, 0] ∨ c = ![1, 0, 1, 0] ∨
      c = ![0, 0, 0, 1])
    (hc' : c' = ![4, 0, 0, 0] ∨ c' = ![2, 1, 0, 0] ∨ c' = ![0, 2, 0, 0] ∨ c' = ![1, 0, 1, 0] ∨
      c' = ![0, 0, 0, 1])
    (e : AbModel p c ≃+ AbModel p c') : c = c' := by
  have hcard := card_torsion_congr e p
  rw [card_torsion_abModel hp, card_torsion_abModel hp] at hcard
  have hs := Nat.pow_right_injective hp.two_le hcard
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
    simp [Fin.sum_univ_four] at hs ⊢
  · exact abModel_1010_not_exp hp (exp_p2_of_congr e.symm _ abModel_0200_exp)
  · exact abModel_1010_not_exp hp (exp_p2_of_congr e _ abModel_0200_exp)

#print axioms abelian_models_distinct

end Kourovka1599
