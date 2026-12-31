import Kourovka.Analytic.PlancherelB

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set FourierTransform

theorem B2_lower : (0.6646:ℝ)<A17.B2 := by
  have hs := Real.sq_sqrt Real.pi_pos.le
  have hn := Real.sqrt_nonneg Real.pi
  have hh : 1.7723 < Real.sqrt Real.pi := by
    nlinarith [Real.pi_gt_d4]
  unfold A17.B2
  linarith

theorem L1sq_upper : L1^2 ≤ (1.571:ℝ) := by
  unfold L1
  rw [Real.sq_sqrt (by positivity)]
  linarith [Real.pi_lt_d4]

theorem normHatB_sq_int : Integrable (fun y => normHatB y^2) := by
  refine normHatB_int.mono' (normHatB_cont.pow 2).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [normHatB_nonneg y,normHatB_le_one y]

theorem normHatB_sq_total : (∫ y : ℝ, normHatB y^2) = A17.B2/L1^2 := by
  have h : (fun y => normHatB y^2) = fun y => ‖A18.hat y‖^2/L1^2 := by
    funext y
    unfold normHatB A18.hat
    rw [div_pow]
  rw [h,integral_div,B_plancherel]

theorem B_square_middle :
    (1-3e-8)*A17.B2/L1^2 < ∫ y in Icc (-7.5:ℝ) 7.5, normHatB y^2 := by
  let s := {y : ℝ | 7.5 < |y|}
  have hc : Icc (-7.5:ℝ) 7.5 = sᶜ := by
    ext y
    simp [s,abs_le]
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have he := integral_add_compl hs normHatB_sq_int
  rw [normHatB_sq_total] at he
  have ht := (div_lt_iff₀ (by linarith [B2_lower] : 0 < A17.B2)).mp B_square_tail_relative
  change (∫ y in s,normHatB y^2)*L1^2 < (3e-8:ℝ)*A17.B2 at ht
  rw [hc]
  apply (div_lt_iff₀ (sq_pos_of_pos L1_pos)).2
  have hEt := congrArg (fun x : ℝ => x*L1^2) he
  field_simp [L1_pos.ne'] at hEt
  nlinarith

theorem B_square_scaled :
    (∫ y in Icc (-30:ℝ) 30,normHatB (0.25*y)^2) =
      4 * (∫ x in Icc (-7.5:ℝ) 7.5,normHatB x^2) := by
  rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc]
  have he : (Icc (-30:ℝ) 30).indicator (fun y => normHatB (0.25*y)^2) =
      fun y => ((Icc (-7.5:ℝ) 7.5).indicator (fun x => normHatB x^2)) (y/4) := by
    funext y
    have hmem : y ∈ Icc (-30:ℝ) 30 ↔ y/4 ∈ Icc (-7.5:ℝ) 7.5 := by
      simp only [mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    by_cases h : y∈Icc (-30:ℝ) 30
    · rw [indicator_of_mem h,indicator_of_mem (hmem.mp h)]
      rw [show 0.25*y=y/4 by ring]
    · rw [indicator_of_notMem h,indicator_of_notMem (fun hh=>h (hmem.mpr hh))]
  rw [he,Measure.integral_comp_div]
  norm_num [smul_eq_mul]

theorem B_square_scaled_lower :
    4*(1-3e-8)*A17.B2/L1^2 < ∫ y in Icc (-30:ℝ) 30,normHatB (0.25*y)^2 := by
  rw [B_square_scaled]
  convert mul_lt_mul_of_pos_left B_square_middle (by norm_num : (0:ℝ)<4) using 1 <;> ring

#print axioms B_square_scaled_lower
end Kourovka.Analytic
