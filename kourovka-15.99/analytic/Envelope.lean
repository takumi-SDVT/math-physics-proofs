import Ratio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
open Real
namespace A17
theorem envelope {u : ℝ} (hu : 0 < u) :
    2*u*log u ≤ u^2 - 1 + exp (-4*u) := by
  rcases le_or_gt 1 u with h|h
  · have l := self_le_sinh_iff.mpr (log_nonneg h)
    rw [sinh_eq, exp_neg, exp_log hu] at l
    nlinarith [mul_le_mul_of_nonneg_left l hu.le, mul_inv_cancel₀ hu.ne', exp_pos (-4*u)]
  have h1 : 0 < 1-u := by linarith
  have hp : 0 < 1+u := by positivity
  have r := ratio (div_pos h1 hp) ((div_le_one hp).mpr (by linarith))
  field_simp at r
  have e : (1-u)^2 * ((1-u)/(1+u)) ≤ exp (-4*u) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity), log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos h1]
  rw [← mul_div_assoc, div_le_iff₀ hp] at e
  apply le_of_mul_le_mul_left _ hp
  linarith only [e, mul_le_mul_of_nonneg_left (ratio hu h.le) hu.le]
#print axioms envelope
end A17
