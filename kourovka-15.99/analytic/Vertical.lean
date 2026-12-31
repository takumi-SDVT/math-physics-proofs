import Errors
open Real A17.Raw
namespace A17
theorem vertical {q : ℕ} (h1 : 1 ≤ q) (hq : q ≤ 12) : Vb q 0 ≤ 10^7 ∧ Vz 0 ≤ 10^7 := by
  have l : (1:ℝ) ≤ q := by exact_mod_cast h1
  have h : (q:ℝ) ≤ 12 := by exact_mod_cast hq
  have qu : (0:ℝ) < q := by linarith
  have d : DN q ≤ 100 := by
    unfold DN
    rw [log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 512*(12:ℝ)^9*(12+1)/0.355 := by gcongr
      _ ≤ (2:ℝ)^100 := by norm_num
      _ ≤ _ := by
        convert pow_le_pow_left₀ zero_le_two exp_one_gt_two.le 100 using 1
        rw [← exp_nat_mul]; norm_num
  have r : 2/log 2 ≤ 4 := by
    rw [div_le_iff₀ (by linarith [log_two_gt_d9])]
    linarith [log_two_gt_d9]
  unfold Vb Vz thetaD
  rw [abs_zero]
  constructor
  · calc
      _ ≤ 112*(2/log 2+4.8)*((100+37)*(2/(0.28/(1+0)))+2.6*(2/(0.28/(1+0))^2)) := by
        have : 0 < log 2 := by linarith [log_two_gt_d9]
        gcongr
      _ ≤ _ := by linarith
  · linarith
#print axioms vertical
end A17
