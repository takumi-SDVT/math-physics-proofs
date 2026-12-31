import Polynomial
open Real A17.Raw
namespace A17
theorem windows {u : ℝ} (hu : 1 ≤ u) {B : ℝ → ℝ} (hb : Small B u)
    {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 300*u+3.48) (hr : 10/3 ≤ r) :
    log (B t / 0.355) / log r ≤ 120*u := by
  obtain ⟨bp,b⟩ := hb t ht ht'
  have up : 0 < u := by linarith
  have lr : 1 ≤ log r := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_three])
  rw [div_le_iff₀ (by linarith)]
  calc
    _ ≤ log (10^48*u^11) := log_le_log (by positivity) (by norm_num at b ⊢; linarith [pow_pos up 11])
    _ ≤ 120*u := by
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
      push_cast
      have g : log 10 ≤ 2.5 := by
        rw [log_le_iff_le_exp (by norm_num), show (2.5:ℝ) = 1+1+0.5 by norm_num, exp_add, exp_add]
        have h : (7:ℝ) ≤ exp 1 * exp 1 := by nlinarith [exp_one_gt_d9]
        nlinarith [add_one_le_exp 0.5]
      linarith [log_le_sub_one_of_pos up]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) lr
#print axioms windows
end A17
