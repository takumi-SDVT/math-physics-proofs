import Gaussian
import Mathlib.Analysis.Real.Pi.Bounds
open Real
noncomputable section
namespace A17
def U (X : ℝ) := max 1 ((log X + 0.347)/54)
theorem growth {X : ℝ} (hx : 4*10^22 ≤ X) :
    1 ≤ U X ∧ log X + 0.347 ≤ 54 * U X ∧ 2*10^11 * U X^4 ≤ √X := by
  have xp := (onset hx).1
  have b : 2*10^11 ≤ √X := by rw [le_sqrt (by norm_num) xp.le]; linarith
  refine ⟨le_max_left _ _, by unfold U; linarith [le_max_right (1:ℝ) ((log X+0.347)/54)], ?_⟩
  rcases le_total ((log X+0.347)/54) 1 with h|h
  · simpa [U,max_eq_left h] using b
  rw [U, max_eq_right h]
  let u := (log X+0.347)/54
  have l : log (2*10^11) ≤ 26.5 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show 2.718 ≤ exp 1 by linarith [exp_one_gt_d9]) 26
    rw [← exp_nat_mul] at e
    norm_num at e
    rw [show (26.5:ℝ) = 26 + 0.5 by norm_num, exp_add]
    nlinarith [add_one_le_exp 0.5]
  have up : 0 < u := lt_of_lt_of_le zero_lt_one h
  change 2*10^11*u^4 ≤ √X
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_sqrt xp.le]
  push_cast
  have t := log_le_sub_one_of_pos up
  unfold u at *
  linarith
#print axioms growth
end A17
