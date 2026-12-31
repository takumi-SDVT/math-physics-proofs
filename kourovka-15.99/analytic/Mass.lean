import Base
import Mathlib.Analysis.Fourier.FourierTransform
open Real MeasureTheory Set FourierTransform
namespace A17
theorem mass : 𝓕 (fun t => (b t : ℂ)) (0:ℝ) = ((√π / √2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
  rw [integral_complex_ofReal]
  congr 1
  have e : b = (Ioi (0:ℝ)).indicator (fun t => t^2*exp (-(1/2)*t^2)) := by
    ext t
    simp only [b,indicator,mem_Ioi]
    split <;> ring_nf
  rw [e, integral_indicator measurableSet_Ioi]
  have g := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=2) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at g
  simp only [neg_mul]
  rw [g,show (3:ℝ)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num),Gamma_one_half_eq]
  rw [rpow_neg (by norm_num), rpow_add (by norm_num),
      rpow_one, ← sqrt_eq_rpow, sqrt_div (by norm_num),sqrt_one]
  field_simp
  <;> ring_nf
  <;> norm_num
#print axioms mass
end A17
