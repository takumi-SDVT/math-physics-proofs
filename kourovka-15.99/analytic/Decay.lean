import Twist
open Real
namespace A17
theorem decay {X a n : ℝ} (hx : 0 < X) (ha : 1/2 ≤ a) (hn : 0 < n) :
    K a ((n/X)^2) ≤ 8 * √X / √n := by
  let t := n/X
  have ht : 0 < t := div_pos hn hx
  have rt : √t ≤ 1+t^2 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg (t-1),sq_nonneg (t^2)]⟩
  have e := (quadratic_le_exp_of_nonneg (show 0 ≤ 1/2*t^2 by positivity)).trans
    (exp_monotone (mul_le_mul_of_nonneg_right ha (sq_nonneg t)))
  have k : K a (t^2) * √t ≤ 8 := by
    rw [K, neg_mul, exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
        div_le_iff₀ (exp_pos _)]
    linarith only [e, mul_le_mul_of_nonneg_left rt (sq_nonneg t), sq_nonneg t]
  unfold t at k
  rw [sqrt_div hn.le, ← mul_div_assoc, div_le_iff₀ (by positivity)] at k
  exact (le_div_iff₀ (by positivity)).mpr k
#print axioms decay
end A17
