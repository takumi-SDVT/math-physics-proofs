import Rescale
open Real
namespace A17
theorem mainScale {a : ℝ} (ha : 0 < a) (X : ℝ) :
    √π / √2 * Y X a = 2*a * (4 * (C X * shape a)) := by
  have s : √(a^3) = a * √a := by
    rw [show a^3=a^2*a by ring,sqrt_mul (sq_nonneg a),sqrt_sq ha.le]
  rw [Y, sqrt_mul (by norm_num), shape, s, C, B2]
  field_simp
  <;> ring_nf
  <;> norm_num
  <;> ring
#print axioms mainScale
end A17
