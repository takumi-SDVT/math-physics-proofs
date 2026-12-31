import Errors
open Real A17.Raw
namespace A17
theorem exponential {X u : ℝ} (xp : 0 < X) (hu : 1 ≤ u) (hl : log X + 0.347 ≤ 54*u) :
    EB (300*u) * √X ≤ 0.001*u := by
  have up : 0 < u := by linarith
  have e : exp (-0.1598*(300*u))*√X ≤ 1/1000000 := by
    rw [← exp_log (show 0 < √X by positivity), ← exp_add, log_sqrt xp.le]
    refine (exp_monotone (show -0.1598*(300*u)+log X/2 ≤ -20 by linarith)).trans ?_
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have p := pow_le_pow_left₀ zero_le_two exp_one_gt_two.le 20
    rw [← exp_nat_mul] at p
    norm_num at p
    linarith
  unfold EB
  linarith only [mul_le_mul_of_nonneg_left e up.le,up]
#print axioms exponential
end A17
