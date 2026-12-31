import Kourovka.Analytic.LocalDensity
import Kourovka.Analytic.APDensityCRT
import Kourovka.Analytic.SingularConvergence
import Kourovka.Analytic.ReducedSupport

/-! Identify G23's exact local solution counts with the CRT/Fourier count
and apply the previously verified convergence and uniform lower bound to
the actual local factors. -/
namespace Kourovka.Analytic.LocalDensityBridge
open scoped BigOperators
open Kourovka.Analytic.LocalDensity
open Kourovka.Analytic.FiniteFourier
open Kourovka.Analytic.SingularProduct

variable {q : ℕ} [NeZero q]

noncomputable def countEquiv (N : ℤ) :
    Fiber (apAllowed q LocalDensity.m) (fun i => (LocalDensity.c i : ZMod q)) (N : ZMod q) ≃
      ↥(LocalDensity.localSolutions q N) where
  toFun r := ⟨fun i => (r.val i).val, by
    apply (LocalDensity.mem_localSolutions_iff_isUnit).mpr
    exact ⟨fun i => ((mem_apAllowed LocalDensity.m i _).mp (r.val i).property).1,
      fun i => ((mem_apAllowed LocalDensity.m i _).mp (r.val i).property).2, r.property⟩⟩
  invFun r := ⟨fun i => ⟨r.val i, (mem_apAllowed LocalDensity.m i _).mpr
    ⟨((LocalDensity.mem_localSolutions_iff_isUnit).mp r.property).1 i,
      ((LocalDensity.mem_localSolutions_iff_isUnit).mp r.property).2.1 i⟩⟩,
    ((LocalDensity.mem_localSolutions_iff_isUnit).mp r.property).2.2⟩
  left_inv r := by ext i; rfl
  right_inv r := by ext i; rfl

theorem count_eq (N : ℤ) :
    tupleCount (apAllowed q LocalDensity.m) (fun i => (LocalDensity.c i : ZMod q)) (N : ZMod q)
      = LocalDensity.C q N := by
  rw [count_eq_fiber_card, LocalDensity.C_eq_card]
  have h := Nat.card_congr (countEquiv (q:=q) N)
  simpa [Nat.card_eq_fintype_card] using h

theorem density_eq (N : ℤ) :
    density (apAllowed q LocalDensity.m) (fun i => (LocalDensity.c i : ZMod q)) (N : ZMod q)
      = LocalDensity.normalizedFactor q N := by
  unfold density LocalDensity.normalizedFactor
  rw [count_eq]
  simp

theorem actual_c_eq : LocalDensity.c = r12c := rfl
theorem actual_m_eq : LocalDensity.m = r12m := rfl

noncomputable def actualGoodFactor (N : ℤ) (p : GoodPrime) : ℝ :=
  (localFactor p.val N : ℝ)

noncomputable def actualSpecialFactor (N : ℤ) : ℝ :=
  (localFactor 2 N : ℝ) * (localFactor 3 N : ℝ) *
    (localFactor 17 N : ℝ) * (localFactor 19 N : ℝ)

theorem good_factor_deviation (N : ℤ) (p : GoodPrime) :
    |actualGoodFactor N p - 1| ≤ (loss p.val : ℝ) := by
  obtain ⟨hp,h5,h17,h19⟩ := p.property
  unfold actualGoodFactor
  rw [localFactor_prime_other_exact hp h5 h17 h19]
  have hpos : (1 : ℝ) ≤ ((p.val-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p.val-1 by omega)
  have h4 : (0:ℝ) < (((p.val-1:ℕ):ℝ)^4) := by positivity
  have hle : (((p.val-1:ℕ):ℝ)^4) ≤ (((p.val-1:ℕ):ℝ)^5) := by
    exact pow_le_pow_right₀ hpos (by decide)
  have hr : 1 / (((p.val-1:ℕ):ℝ)^5) ≤ 1 / (((p.val-1:ℕ):ℝ)^4) :=
    one_div_le_one_div_of_le h4 hle
  unfold loss
  split_ifs with hN
  · push_cast
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  · push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact hr

theorem special_factor_lower {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    (special : ℝ) ≤ actualSpecialFactor N := by
  have h17 : (255/256:ℝ) ≤ (localFactor 17 N : ℝ) := by
    have hh : ((255/256:ℚ):ℝ) ≤ (localFactor 17 N : ℝ) := Rat.cast_le.mpr (localFactor_seventeen_ge N)
    norm_num at hh ⊢; exact hh
  have h19 : (323/324:ℝ) ≤ (localFactor 19 N : ℝ) := by
    have hh : ((323/324:ℚ):ℝ) ≤ (localFactor 19 N : ℝ) := Rat.cast_le.mpr (localFactor_nineteen_ge N)
    norm_num at hh ⊢; exact hh
  unfold actualSpecialFactor special
  rw [localFactor_two hN,localFactor_three hN]
  push_cast
  have h := mul_le_mul h17 h19 (by norm_num) (le_trans (by norm_num) h17)
  nlinarith

theorem actual_local_product_limit (N : ℤ) (hN : N ≡ 1499 [ZMOD 12]) :
    Multipliable (actualGoodFactor N) ∧
      (9264/100000 : ℝ) < actualSpecialFactor N * ∏' p, actualGoodFactor N p :=
  actual_factor_limit_lower _ _ (special_factor_lower hN) (good_factor_deviation N)

#print axioms density_eq
#print axioms good_factor_deviation
#print axioms actual_local_product_limit
end Kourovka.Analytic.LocalDensityBridge
