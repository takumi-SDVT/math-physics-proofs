import Errors
open Real
namespace A17
theorem combine {x u a b c d : ℝ} (hx : 10^22 ≤ x) (hu : 1 ≤ u)
    (ha : a*√x ≤ u^2) (hb : b ≤ 5100*u^2) (hc : c ≤ 13440*u) (hd : d ≤ 10^7) :
    (a + b/√x + c/x + d/(2*π*(x*√x))) * x ≤ 5103*u^2 * √x := by
  have xp : 0 < x := by linarith
  have sp : 10^11 ≤ √x := by rw [le_sqrt (by norm_num) xp.le]; linarith
  have sq : 0 < √x := by positivity
  have sc : c/√x ≤ u^2 := by
    rw [div_le_iff₀ sq]
    nlinarith [mul_le_mul_of_nonneg_left sp (sq_nonneg u)]
  have sd : d/(2*π*x) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_three]
  have y : a*√x+b+c/√x+d/(2*π*x) ≤ 5103*u^2 := by nlinarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right y sq.le)
  have p := pi_pos
  field_simp
  ring_nf
  simp only [sq_sqrt xp.le]
  ring_nf
  rw [show (√x)^3 = x * √x by rw [pow_succ, sq_sqrt xp.le]]
  ring
#print axioms combine
end A17
