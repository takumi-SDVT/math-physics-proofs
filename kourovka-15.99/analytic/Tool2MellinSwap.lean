import EtaBoxExact
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

-- Adapted from TernaryGoldbach/MinorArcs/EtaStar.lean at 2301f04178cba29cd64c60633b0798bb71319612,
-- Apache-2.0; namespace and statement adapted to the local unscaled weights.
noncomputable section
namespace Kourovka.Analytic
open Real MeasureTheory Set

theorem mellin_swap_pos (f g : ℝ→ℝ) {t : ℝ} (ht : 0<t) :
    (∫ r in Ioi (0:ℝ), f r*g (t/r)/r) = ∫ v in Ioi (0:ℝ),f (t/v)*g v/v := by
  have h1 := integral_comp_rpow_Ioi (fun w => f (t / w) * g w / w) (p := -1) (by norm_num)
  have h2 := integral_comp_mul_left_Ioi (fun r => f r * g (t / r) / r) 0 ht
  rw [mul_zero] at h2
  rw [← h1]
  have h3 : ∫ r in Ioi (0:ℝ), f r * g (t / r) / r =
      ∫ x in Ioi (0:ℝ), t * (f (t * x) * g (t / (t * x)) / (t * x)) := by
    rw [integral_const_mul, h2, smul_eq_mul, mul_inv_cancel_left₀ ht.ne']
  rw [h3]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have e1 : x ^ (-1 - 1 : ℝ) = (x ^ 2)⁻¹ := by
    rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
  simp only [smul_eq_mul, e1, Real.rpow_neg_one, abs_neg, abs_one, one_mul]
  rw [div_inv_eq_mul, show t / (t * x) = x⁻¹ by field_simp]
  field_simp

theorem actual_s_swap (t : ℝ) :
    A18.s t = ∫ v in Ioi (0:ℝ),eta2Local (t/v)*A17.b v/v := by
  have he : (∫ r in Ioi (0:ℝ),A18.eta r*A17.b (t/r)/r)=A18.s t := by
    unfold A18.s A18.mellin
    calc
      _ = ∫ r in Ioi (0:ℝ),A18.eta r/r*A17.b (t/r) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        ring
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr=>by
        rw [A18.eta_support (fun h=>hr (A18.ip h)),zero_div,zero_mul]
  rw [←he,eta_box_exact]
  by_cases ht : 0<t
  · exact mellin_swap_pos _ _ ht
  · have ht0 : t≤0 := le_of_not_gt ht
    have h1 : (∫ r in Ioi (0:ℝ),eta2Local r*A17.b (t/r)/r)=0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr
      have hn : ¬0<t/r := not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg ht0 hr.le)
      simp [A17.b,hn]
    have h2 : (∫ v in Ioi (0:ℝ),eta2Local (t/v)*A17.b v/v)=0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro v hv
      have hn : ¬0<t/v := not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg ht0 hv.le)
      simp [eta2Local,hn]
    rw [h1,h2]

#print axioms mellin_swap_pos
#print axioms actual_s_swap
end Kourovka.Analytic
