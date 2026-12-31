import Base
open Real
open ArithmeticFunction (vonMangoldt_le_log)
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace A17
def K (a y : ℝ) := y * exp (-a*y)
def F (X a : ℝ) (n : ℕ) : ℝ :=
  if n % 12 = 1 then Λ n * K a (((n:ℝ)/X)^2) else 0
def G (X a : ℝ) := ∑' n, F X a n
theorem sumF {X a : ℝ} (hx : 0 < X) (ha : 0 < a) : Summable (F X a) := by
  refine Summable.of_nonneg_of_le (fun n => by unfold F K; split <;> positivity)
    (fun n => ?_) ((summable_pow_mul_exp_neg_nat_mul 3
      (show 0 < a/X^2 by positivity)).mul_left (1/X^2))
  unfold F K
  split
  · have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    have he : -a * ((n:ℝ)/X)^2 ≤ -(a/X^2)*n := by
      convert mul_le_mul_of_nonpos_left hn (show -(a/X^2) ≤ 0 by simp [show 0 ≤ a/X^2 by positivity]) using 1
      ring
    calc
      _ ≤ (n:ℝ) * (((n:ℝ)/X)^2 * exp (-(a/X^2)*n)) := by
        exact mul_le_mul (vonMangoldt_le_log.trans (log_le_self (Nat.cast_nonneg n)))
          (mul_le_mul_of_nonneg_left (exp_monotone he) (sq_nonneg _)) (by positivity) (by positivity)
      _ = _ := by ring
  · positivity
#print axioms sumF
end A17
