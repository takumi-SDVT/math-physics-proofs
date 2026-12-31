import Base
import Kourovka.Analytic.GaussianVariation
import Mathlib.Analysis.Fourier.FourierTransform

namespace Kourovka.Analytic
open MeasureTheory Set FourierTransform

noncomputable def L1 : ℝ := Real.sqrt (Real.pi/2)
noncomputable def normHatB (y : ℝ) : ℝ :=
  ‖𝓕 (fun t => (A17.b t : ℂ)) (-y)‖ / L1

theorem L1_pos : 0<L1 := by unfold L1; positivity

theorem actual_b_indicator : (fun t => (A17.b t : ℂ)) =
    (Ioi (0:ℝ)).indicator (fun t => (gb0 t : ℂ)) := by
  funext t
  by_cases h : 0<t <;> simp [A17.b,indicator,h,gb0,gterm,gauss]

theorem actual_fourierB_half (y : ℝ) :
    𝓕 (fun t => (A17.b t : ℂ)) (-y) =
      halfFt (fun t => (gb0 t : ℂ)) (2*Real.pi*y) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold halfFt
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  have hb := congrFun actual_b_indicator x
  change (A17.b x : ℂ) = _ at hb
  rw [hb]
  by_cases h : x ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul,mul_comm]
    unfold wave
    congr 2
    push_cast
    ring
  · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]

theorem normHatB_nonneg (y : ℝ) : 0≤normHatB y := by
  unfold normHatB
  exact div_nonneg (norm_nonneg _) L1_pos.le

theorem normHatB_le_one (y : ℝ) : normHatB y ≤ 1 := by
  unfold normHatB
  rw [actual_fourierB_half]
  apply (div_le_iff₀ L1_pos).mpr
  rw [one_mul]
  have hh := halfFt_norm_le (f:=fun t => (gb0 t : ℂ)) (2*Real.pi*y)
  have hnorm : (∫ x in Ioi (0:ℝ), ‖(gb0 x : ℂ)‖) = ∫ x in Ioi (0:ℝ), gb0 x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change ‖(gb0 x:ℂ)‖ = gb0 x
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (by unfold gb0 gterm gauss; positivity)
  rw [hnorm,gaussian_mass_half] at hh
  exact hh

theorem normHatB_le_cubic (y : ℝ) (hy : y≠0) :
    normHatB y ≤ 0.026 / |y|^3 := by
  unfold normHatB
  rw [actual_fourierB_half]
  apply (div_le_iff₀ L1_pos).mpr
  have h := gaussian_halfFt_cubic y hy
  unfold L1
  convert h using 1 <;> ring

theorem actual_b_integrable : Integrable (fun t => (A17.b t:ℂ)) := by
  rw [actual_b_indicator,integrable_indicator_iff measurableSet_Ioi]
  exact gb0_integrable.ofReal

theorem normHatB_cont : Continuous normHatB := by
  have h : Continuous (𝓕 (fun t => (A17.b t:ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ actual_b_integrable
  unfold normHatB
  exact (h.comp continuous_neg).norm.div_const _

#print axioms actual_fourierB_half
#print axioms normHatB_le_cubic
#print axioms normHatB_le_one
end Kourovka.Analytic
