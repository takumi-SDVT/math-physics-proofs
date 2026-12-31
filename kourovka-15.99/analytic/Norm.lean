import Base
open Real MeasureTheory Set
namespace A17
theorem normalization : (∫ t in Ioi (0:ℝ), b t ^ 2) = B2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 4) (by norm_num) (by norm_num)
  norm_num at h
  rw [show (5:ℝ)/2 = 1/2+1+1 by norm_num, Gamma_add_one (by norm_num), Gamma_add_one (by norm_num), Gamma_one_half_eq] at h
  refine (setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ => t^4 * exp (-(t^2)))
    (fun t ht => b_sq ht)).trans ?_
  unfold B2
  convert h using 1 <;> norm_num [Gamma_add_one, Gamma_one_half_eq] <;> ring
#print axioms normalization
end A17
