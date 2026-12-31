import Envelope
import Mathlib.Analysis.Complex.ExponentialBounds
open Real
namespace A17
theorem scale {t : ℝ} (ht : 0 < t) :
    t^2 * log t ≤ 0.347*t^2 + (t^2)^2/8 - 1/2 + exp (-2*t^2)/2 := by
  have e := envelope (show 0 < t^2/2 by positivity)
  rw [log_div (by positivity) (by norm_num), log_pow,
      show -4*(t^2/2) = -2*t^2 by ring] at e
  push_cast at e
  linarith only [e, sq_nonneg t, mul_le_mul_of_nonneg_left log_two_lt_d9.le (sq_nonneg t)]
#print axioms scale
end A17
