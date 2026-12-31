import Exponential
import Windows
open Real A17.Raw
namespace A17
theorem tail {X u κ : ℝ} (xp : 0 < X) (hu : 1 ≤ u) (hl : log X + 0.347 ≤ 54*u)
    {B : ℝ → ℝ} (hb : Small B u) (hk : κ ≤ 11) :
    E2g B κ (300*u) (EB (300*u)) (EA (300*u) 0) rhoB (rhoA 0) * √X ≤ u^2 := by
  have up : 0 < u := by linarith
  have z : Z3g B (300*u) ≤ 120*u := windows hu hb (by positivity) (by linarith) le_rfl
  have c : c3g κ (300*u) ≤ 1 := by
    have r : 1 ≤ log (10/3) := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_three])
    unfold c3g
    rw [div_le_iff₀ (by linarith), div_le_iff₀ (by positivity)]
    nlinarith
  have p : 1/3 ≤ 1-rhoB := by
    unfold rhoB
    rw [exp_neg, ← one_div]
    linarith [one_div_le_one_div_of_le (show (0:ℝ) < 1.5 by norm_num)
      (show 1.5 ≤ exp (0.1398*4.4) by linarith [add_one_le_exp (0.1398*4.4)])]
  have f : 2*Z3g B (300*u)/(1-rhoB) ≤ 720*u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have g : 2*c3g κ (300*u)/(1-rhoB)^2 ≤ 18 := by
    rw [div_le_iff₀ (by have : 0 < 1-rhoB := by linarith
                        positivity)]
    nlinarith
  simp only [E2g,EA,ite_true,zero_mul,add_zero]
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_left (show _ ≤ 800*u from (add_le_add f g).trans (by linarith))
    (show 0 ≤ EB (300*u)*√X by unfold EB; positivity)).trans ?_
  nlinarith [exponential xp hu hl]
#print axioms tail
end A17
