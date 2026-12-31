import Kourovka.Analytic.MellinMoments

namespace Kourovka.Analytic
open MeasureTheory Set Filter Topology FourierTransform
open A18

noncomputable def normHatS (y : ℝ) : ℝ :=
    ‖𝓕 (fun t => (A18.s t:ℂ)) (-y)‖ / L1

theorem eta_moment_integrable (k : ℕ) : IntegrableOn (fun u => eta u/u^k) I := by
  apply (momentKernel_integrable k).integral_prod_left.congr
  filter_upwards with u
  change (∫ v in J, momentKernel k u v) = eta u/u^k
  rw [A18.eta_eq,← integral_div]
  rfl

theorem normHatS_nonneg (y : ℝ) : 0≤normHatS y :=
  div_nonneg (norm_nonneg _) L1_pos.le

theorem normHatS_le_one (y : ℝ) : normHatS y≤1 := by
  unfold normHatS
  rw [A18.fourierS]
  apply (div_le_iff₀ L1_pos).mpr
  rw [one_mul]
  have hi : IntegrableOn (fun u => eta u) I := by
    simpa using eta_moment_integrable 0
  have hnorm : (∫ u in I, ‖(eta u:ℂ)*hat (y*u)‖) ≤ ∫ u in I, L1*eta u := by
    apply integral_mono_ae (A18.main_int y).norm (hi.const_mul L1)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (eta_bounds u).1]
    have hb := normHatB_le_one (y*u)
    unfold normHatB at hb
    have hb' := (div_le_iff₀ L1_pos).mp hb
    change ‖hat (y*u)‖ ≤ 1*L1 at hb'
    rw [one_mul] at hb'
    calc
      _ ≤ eta u*L1 := mul_le_mul_of_nonneg_left hb' (eta_bounds u).1
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∫ u in I, ‖(eta u:ℂ)*hat (y*u)‖ := norm_integral_le_integral_norm _
    _ ≤ _ := hnorm
    _ = L1 := by rw [integral_const_mul,eta_mass,mul_one]

theorem normHatS_le_cubic (y : ℝ) (hy : y≠0) : normHatS y ≤ 0.234/|y|^3 := by
  unfold normHatS
  rw [A18.fourierS]
  apply (div_le_iff₀ L1_pos).mpr
  let C : ℝ := 0.026*L1/|y|^3
  have hnorm : (∫ u in I, ‖(eta u:ℂ)*hat (y*u)‖) ≤ ∫ u in I, C*(eta u/u^3) := by
    apply integral_mono_ae (A18.main_int y).norm ((eta_moment_integrable 3).const_mul C)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
    have up := ip hu
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (eta_bounds u).1]
    have hb := normHatB_le_cubic (y*u) (mul_ne_zero hy up.ne')
    unfold normHatB at hb
    have hb' := (div_le_iff₀ L1_pos).mp hb
    change ‖hat (y*u)‖ ≤ 0.026/|y*u|^3*L1 at hb'
    rw [abs_mul,abs_of_pos up,mul_pow] at hb'
    calc
      _ ≤ eta u*(0.026/(|y|^3*u^3)*L1) := mul_le_mul_of_nonneg_left hb' (eta_bounds u).1
      _ = _ := by
        unfold C
        have hn := abs_ne_zero.mpr hy
        field_simp
  calc
    _ ≤ ∫ u in I, ‖(eta u:ℂ)*hat (y*u)‖ := norm_integral_le_integral_norm _
    _ ≤ _ := hnorm
    _ = _ := by
      rw [integral_const_mul,eta_inverse_cube_moment]
      unfold C
      ring

#print axioms normHatS_le_one
#print axioms normHatS_le_cubic
end Kourovka.Analytic
