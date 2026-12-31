import Kourovka.Analytic.GaussianCritical
import Kourovka.Analytic.HalfLineFourier

namespace Kourovka.Analytic
open MeasureTheory Set Filter Topology

theorem gb3_variation :
    (∫ t in Ioi (0:ℝ), |gb3 t|) = 2+2*(gb2 gp-gb2 gm) := by
  have h1 : (∫ t in Ioc 0 gm, gb3 t) = gb2 gm - gb2 0 := by
    rw [← intervalIntegral.integral_of_le gm_pos.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => gb23 x)
      (gb3_cont.intervalIntegrable _ _)
  have h2 : (∫ t in Ioc gm gp, gb3 t) = gb2 gp-gb2 gm := by
    rw [← intervalIntegral.integral_of_le gm_lt_gp.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => gb23 x)
      (gb3_cont.intervalIntegrable _ _)
  have h3 : (∫ t in Ioi gp, gb3 t) = 0-gb2 gp :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => gb23 x)
      (gb3_integrable.mono_set (Ioi_subset_Ioi gp_pos.le)) gb2_decay
  have ha : (∫ t in Ioc 0 gm, |gb3 t|) = -(∫ t in Ioc 0 gm, gb3 t) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => abs_of_nonpos (gb3_neg_left hx.1.le hx.2))
  have hb : (∫ t in Ioc gm gp, |gb3 t|) = ∫ t in Ioc gm gp, gb3 t :=
    setIntegral_congr_fun measurableSet_Ioc (fun x hx => abs_of_nonneg (gb3_pos_middle hx.1.le hx.2))
  have hc : (∫ t in Ioi gp, |gb3 t|) = -(∫ t in Ioi gp, gb3 t) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => abs_of_nonpos (gb3_neg_right hx.le))
  have hi : IntegrableOn (fun t => |gb3 t|) (Ioi 0) := gb3_integrable.abs
  rw [← Ioc_union_Ioi_eq_Ioi gm_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
        (hi.mono_set (Ioi_subset_Ioi gm_pos.le))]
  rw [← Ioc_union_Ioi_eq_Ioi gm_lt_gp.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi gm_pos.le)))
        (hi.mono_set (Ioi_subset_Ioi gp_pos.le))]
  rw [ha,hb,hc,h1,h2,h3,gb2_zero]
  ring

theorem gb3_variation_bound : (∫ t in Ioi (0:ℝ), |gb3 t|) < 6.07 := by
  rw [gb3_variation]
  linarith [gb2_critical_gap]

theorem gaussian_mass_half : (∫ t in Ioi (0:ℝ), gb0 t) = Real.sqrt (Real.pi/2) := by
  have hi : IntegrableOn (fun x => 1*gterm 0 x-gterm 2 x) (Ioi 0) :=
    ((gterm_integrable 0).const_mul 1).sub (gterm_integrable 2)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f:=gterm 1) (f':=fun t => 1*gterm 0 t-gterm 2 t) (a:=0) (m:=0)
    (fun x _ => by simpa using gterm_deriv 1 x) hi (gterm_decay 1)
  simp only [one_mul,gterm,gauss,pow_zero,pow_one,zero_mul,Real.exp_zero,mul_one,sub_zero] at hh
  have hiG : IntegrableOn (fun t : ℝ => Real.exp (-t^2/2)) (Ioi 0) := by
    have he : gterm 0 = (fun t => Real.exp (-t^2/2)) := by funext t; simp [gterm,gauss]
    rw [← he]
    exact gterm_integrable 0
  have hiB : IntegrableOn (fun t : ℝ => t^2 * Real.exp (-t^2/2)) (Ioi 0) := gb0_integrable
  rw [integral_sub hiG hiB,sub_eq_zero] at hh
  have hG := integral_gaussian_Ioi (1/2)
  have hGG : (∫ t in Ioi (0:ℝ), Real.exp (-t^2/2)) = Real.sqrt (Real.pi / (1/2))/2 := by
    convert hG using 1
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    ring
  rw [hGG] at hh
  change (∫ t in Ioi (0:ℝ), t^2 * Real.exp (-t^2/2)) = _
  rw [← hh]
  have hπ := Real.pi_pos
  have hL := Real.sq_sqrt (by positivity : 0≤Real.pi/2)
  have hR := Real.sq_sqrt (by positivity : 0≤Real.pi/(1/2))
  nlinarith [Real.sqrt_nonneg (Real.pi/2),Real.sqrt_nonneg (Real.pi/(1/2))]

theorem gaussian_halfFt_cubic (y : ℝ) (hy : y≠0) :
    ‖halfFt (fun t => (gb0 t : ℂ)) (2*Real.pi*y)‖ ≤
      0.026 * Real.sqrt (Real.pi/2) / |y|^3 := by
  have hw : 2*Real.pi*y ≠ 0 := mul_ne_zero (by positivity) hy
  have hc (f : ℝ→ℝ) (h : IntegrableOn f (Ioi 0)) :
      IntegrableOn (fun t => (f t : ℂ)) (Ioi 0) := h.ofReal
  have ht (f : ℝ→ℝ) (h : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun t => (f t : ℂ)) atTop (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ f) atTop (𝓝 0)
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp h
  have hh := cubic_halfFt
    (fun t => (gb01 t).ofReal_comp) (fun t => (gb12 t).ofReal_comp) (fun t => (gb23 t).ofReal_comp)
    (hc gb0 gb0_integrable) (hc gb1 gb1_integrable) (hc gb2 gb2_integrable) (hc gb3 gb3_integrable)
    (ht gb0 gb0_decay) (ht gb1 gb1_decay) (ht gb2 gb2_decay)
    (by simp [gb0_zero]) (by simp [gb1_zero]) (2*Real.pi*y) hw
  simp only [Complex.norm_real,Real.norm_eq_abs,gb2_zero,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hh
  have hπ := Real.pi_gt_d4
  have hL : (1.253:ℝ) ≤ Real.sqrt (Real.pi/2) := by
    have hs := Real.sq_sqrt (by positivity : 0≤Real.pi/2)
    have hn := Real.sqrt_nonneg (Real.pi/2)
    nlinarith
  have hconst : (8.07:ℝ) ≤ 0.026 * Real.sqrt (Real.pi/2) * (2*Real.pi)^3 := by
    have hpow : (2*3.1415:ℝ)^3 ≤ (2*Real.pi)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    calc
      _ ≤ (0.026:ℝ)*1.253*(2*3.1415)^3 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) hpow (by norm_num) (by positivity)
  have hypos := abs_pos.mpr hy
  calc
    _ ≤ (2+(∫ t in Ioi (0:ℝ), |gb3 t|)) / |2*Real.pi*y|^3 := hh
    _ ≤ (8.07:ℝ) / |2*Real.pi*y|^3 := div_le_div_of_nonneg_right (by linarith [gb3_variation_bound]) (by positivity)
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi),mul_pow]
      apply (div_le_div_iff₀ (mul_pos (by positivity) (pow_pos hypos _)) (pow_pos hypos _)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hconst (pow_nonneg (abs_nonneg y) 3)]

#print axioms gb3_variation_bound
#print axioms gaussian_mass_half
#print axioms gaussian_halfFt_cubic
end Kourovka.Analytic
