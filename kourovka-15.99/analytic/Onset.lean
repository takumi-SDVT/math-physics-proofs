import Scale
open Real
noncomputable section
namespace A17
def H (X : ℝ) := 1/(4*(log X + 0.347))
theorem onset {X : ℝ} (hx : 4*10^22 ≤ X) :
    0 < X ∧ 0 < H X ∧ H X ≤ 1/160 ∧ 4*H X*(log X+0.347) = 1 := by
  have xp : 0 < X := by linarith
  have lx : 40 ≤ log X := by
    rw [le_log_iff_exp_le xp, show (40:ℝ) = (40:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 40).trans (by linarith)
  have l : 0 < log X + 0.347 := by linarith
  unfold H
  refine ⟨xp, by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  field_simp
#print axioms onset
end A17
