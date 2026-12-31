import A18Fourier
import Kourovka.Analytic.FourierBJoin

namespace Kourovka.Analytic
open MeasureTheory Set Filter Topology
open A18

noncomputable def boxMoment (k : ℕ) : ℝ := ∫ v in J, 2/v^k
noncomputable def momentKernel (k : ℕ) (u v : ℝ) : ℝ :=
  (2/v * box (u/v))/u^k

theorem box_bounds (x : ℝ) : 0≤box x ∧ box x≤2 := by
  unfold box
  by_cases h : x∈J <;> simp [h]

theorem momentKernel_integrable (k : ℕ) :
    Integrable (Function.uncurry (momentKernel k)) ((volume.restrict I).prod (volume.restrict J)) := by
  have hmeas : Measurable (Function.uncurry (momentKernel k)) := by
    unfold Function.uncurry momentKernel
    fun_prop
  haveI : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hmem : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict J)), z∈I×ˢ J :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with v hv
      exact ⟨hu,hv⟩)
  apply (integrable_const (μ:=(volume.restrict I).prod (volume.restrict J))
    (8/(1/4:ℝ)^k)).mono' hmeas.aestronglyMeasurable
  filter_upwards [hmem] with z hz
  rcases hz with ⟨hu,hv⟩
  have up : 0<z.1 := ip hu
  have vp : 0<z.2 := by linarith [hv.1]
  have hbox := box_bounds (z.1/z.2)
  have h2 : 2/z.2 ≤ 4 := (div_le_iff₀ vp).mpr (by linarith [hv.1])
  have hp : (1/4:ℝ)^k ≤ z.1^k := pow_le_pow_left₀ (by norm_num) hu.1 k
  have hnum : 2/z.2 * box (z.1/z.2) ≤ 8 :=
    (mul_le_mul h2 hbox.2 hbox.1 (by norm_num)).trans_eq (by norm_num)
  change |2/z.2 * box (z.1/z.2)/z.1^k| ≤ 8/(1/4:ℝ)^k
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hbox.1) (by positivity))]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hp)

theorem scaled_box_support {v u : ℝ} (hv : v∈J) (hu : u∉I) : box (u/v) = 0 := by
  have vp : 0<v := by linarith [hv.1]
  unfold box
  apply indicator_of_notMem
  intro h
  apply hu
  refine ⟨?_,?_⟩
  · have hh := (le_div_iff₀ vp).mp h.1
    nlinarith [hv.1]
  · have hh := (div_le_iff₀ vp).mp h.2
    linarith [hv.2]

theorem boxMoment_integral (k : ℕ) : (∫ x : ℝ, box x/x^k) = boxMoment k := by
  unfold boxMoment
  have hzero : ∀ x∉J, box x/x^k=0 := by intro x hx; simp [box,hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  change box x/x^k = 2/x^k
  simp [box,hx]

theorem moment_inner (k : ℕ) {v : ℝ} (hv : v∈J) :
    (∫ u in I, momentKernel k u v) = 2/v^k*boxMoment k := by
  have vp : 0<v := by linarith [hv.1]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => by simp [momentKernel,scaled_box_support hv hu])]
  have he (u : ℝ) : momentKernel k u v = (2/v^(k+1))*(box (u/v)/(u/v)^k) := by
    by_cases hu : u=0
    · subst u; simp [momentKernel,box,J]
    · unfold momentKernel
      rw [div_pow,pow_succ]
      field_simp
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_div (fun x => box x/x^k) v,
    abs_of_pos vp,smul_eq_mul,boxMoment_integral,pow_succ]
  field_simp
  <;> ring

theorem etaMoment_square (k : ℕ) :
    (∫ u in I, eta u/u^k) = boxMoment k ^ 2 := by
  simp_rw [eta_eq,← integral_div]
  change (∫ u in I, ∫ v in J, momentKernel k u v) = _
  rw [integral_integral_swap (momentKernel_integrable k)]
  calc
    _ = ∫ v in J, 2/v^k*boxMoment k := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      exact moment_inner k hv
    _ = _ := by rw [integral_mul_const,← boxMoment,pow_two]

theorem boxMoment_zero : boxMoment 0=1 := by norm_num [boxMoment,J,Real.volume_real_Icc]

theorem boxMoment_three : boxMoment 3=3 := by
  unfold boxMoment J
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ)≤1)]
  have hd : ∀ t ∈ uIcc (1/2:ℝ) 1, HasDerivAt (fun v : ℝ => -(v^2)⁻¹) (2/t^3) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1/2:ℝ)≤1)] at ht
    have hn : t≠0 := by linarith [ht.1]
    convert (((hasDerivAt_id t).pow 2).inv (by simp [hn])).neg using 1
    · funext x; simp [Pi.neg_apply,Pi.inv_apply,Pi.pow_apply,id_eq,one_div]
    · simp [id_eq,Pi.pow_apply]
      field_simp
  have hcont : ContinuousOn (fun t : ℝ => 2/t^3) (uIcc (1/2:ℝ) 1) := by
    apply continuousOn_const.div (continuous_pow 3).continuousOn
    intro t ht
    rw [uIcc_of_le (by norm_num : (1/2:ℝ)≤1)] at ht
    have hn : t≠0 := by linarith [ht.1]
    exact pow_ne_zero _ hn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  norm_num

theorem eta_mass : (∫ u in I, eta u) = 1 := by
  simpa [boxMoment_zero] using etaMoment_square 0

theorem eta_inverse_cube_moment : (∫ u in I, eta u/u^3) = 9 := by
  rw [etaMoment_square 3,boxMoment_three]
  norm_num

#print axioms eta_mass
#print axioms eta_inverse_cube_moment
end Kourovka.Analytic
