import Decay
open Real
open ArithmeticFunction (vonMangoldt_apply_pow vonMangoldt_apply_prime)
open scoped ArithmeticFunction.vonMangoldt
namespace A17
theorem powers {X a : ℝ} (hx : 0 < X) (ha : 1/2 ≤ a)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≤ 3) (k : ℕ) :
    W X a (p^k) ≤ 24*√X*(3/4)^k := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p := by linarith
  have l : Λ (p^k) ≤ 3 := by
    by_cases hk : k = 0
    · simp [hk]
    rw [vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp]
    exact (log_le_self pp.le).trans (by exact_mod_cast hp3)
  have b : (√(p:ℝ))⁻¹ ≤ 3/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [sq_sqrt pp.le, sqrt_nonneg (p:ℝ)]
  unfold W
  refine (mul_le_mul l (decay hx ha (show 0 < ((p^k:ℕ):ℝ) by push_cast; positivity))
    (by unfold K; positivity) (by norm_num)).trans ?_
  have e : √((p:ℝ)^k) = (√(p:ℝ))^k := by
    rw [← sqrt_sq (show 0 ≤ (√(p:ℝ))^k by positivity), pow_right_comm, sq_sqrt pp.le]
  rw [Nat.cast_pow, e]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b k)
    (show 0 ≤ 24*√X by positivity) using 1
  ring
#print axioms powers
end A17
