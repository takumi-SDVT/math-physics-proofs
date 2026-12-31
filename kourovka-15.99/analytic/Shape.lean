import Base
open Real
noncomputable section
namespace A17
def shape (a : ℝ) := 1 / √(a^3)
def P (h : ℝ) := 1 + 3*h/2 + 15*h^2/8 + 3*h^3
theorem shape_le {h : ℝ} (hp : 0 < h) (hh : h ≤ 1/160) : shape (1-h) ≤ P h := by
  have h1 : h ≤ 1 := by linarith
  have d : 0 < 1-h := by linarith
  have e : 0 ≤ 104 - 471*h + 165*h^2 + 75*h^3 - 369*h^4 + 1008*h^5 - 576*h^6 := by
    linarith [pow_le_pow_of_le_one hp.le h1 (by decide : 1 ≤ 4),
      pow_le_pow_of_le_one hp.le h1 (by decide : 1 ≤ 6), sq_nonneg h,
      pow_pos hp 3, pow_pos hp 5]
  unfold shape
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by unfold P; positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  unfold P
  linarith only [mul_nonneg (pow_pos hp 3).le e]
#print axioms shape_le
end A17
