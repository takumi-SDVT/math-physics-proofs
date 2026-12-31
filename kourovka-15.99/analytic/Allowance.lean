import Growth
open Real
namespace A17
theorem allowance {X : ℝ} (hx : 4*10^22 ≤ X) :
    4000 * U X^2 * √X ≤ C X * (H X^2/100) := by
  obtain ⟨xp,hp,_,he⟩ := onset hx
  obtain ⟨u,l,g⟩ := growth hx
  have s : (1:ℝ) ≤ 216*U X*H X := by
    linarith only [he,mul_le_mul_of_nonneg_right l hp.le]
  have z := pow_le_pow_left₀ zero_le_one s 2
  have c : X/10 ≤ C X := by
    have p : 1.6 ≤ √π := by rw [le_sqrt (by norm_num) pi_pos.le]; linarith [pi_gt_three]
    unfold C B2
    nlinarith
  have r : 2*10^11*U X^4*√X ≤ X := by
    simpa only [mul_self_sqrt xp.le] using mul_le_mul_of_nonneg_right g (sqrt_nonneg X)
  have y := mul_le_mul_of_nonneg_right z (show 0 ≤ U X^2*√X by positivity)
  linarith only [y, mul_le_mul_of_nonneg_right (show 2*10^11*U X^4*√X ≤ 10*C X by linarith)
    (sq_nonneg (H X)), show 0 ≤ U X^2*√X by positivity]
#print axioms allowance
end A17
