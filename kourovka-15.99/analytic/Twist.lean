import Kernel
import Mathlib.NumberTheory.DirichletCharacter.Bounds
open Real
open ArithmeticFunction (vonMangoldt_le_log)
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace A17
def W (X a : ℝ) (n : ℕ) := Λ n * K a (((n:ℝ)/X)^2)
def twist {q : ℕ} (X a : ℝ) (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  (W X a n : ℂ) * χ (n : ZMod q)
def T {q : ℕ} (X a : ℝ) (χ : DirichletCharacter ℂ q) := ∑' n, twist X a χ n
theorem sumW {X a : ℝ} (hx : 0 < X) (ha : 0 < a) : Summable (W X a) := by
  refine Summable.of_nonneg_of_le (fun n => by unfold W K; positivity)
    (fun n => ?_) ((summable_pow_mul_exp_neg_nat_mul 3
      (show 0 < a/X^2 by positivity)).mul_left (1/X^2))
  unfold W K
  have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have he : -a * ((n:ℝ)/X)^2 ≤ -(a/X^2)*n := by
    convert mul_le_mul_of_nonpos_left hn (show -(a/X^2) ≤ 0 by simp [show 0 ≤ a/X^2 by positivity]) using 1
    ring
  calc
    _ ≤ (n:ℝ) * (((n:ℝ)/X)^2 * exp (-(a/X^2)*n)) := by
      exact mul_le_mul (vonMangoldt_le_log.trans (log_le_self (Nat.cast_nonneg n)))
        (mul_le_mul_of_nonneg_left (exp_monotone he) (sq_nonneg _)) (by positivity) (by positivity)
    _ = _ := by ring
#print axioms sumW
theorem tw_le {q : ℕ} (X a : ℝ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twist X a χ n‖ ≤ W X a n := by
  have w : 0 ≤ W X a n := by unfold W K; positivity
  rw [twist, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w]
  exact mul_le_of_le_one_right w (χ.norm_le_one _)
theorem sumTw {q : ℕ} {X a : ℝ} (hx : 0 < X) (ha : 0 < a)
    (χ : DirichletCharacter ℂ q) : Summable (twist X a χ) :=
  (sumW hx ha).of_norm_bounded (tw_le X a χ)
#print axioms tw_le
#print axioms sumTw
end A17
