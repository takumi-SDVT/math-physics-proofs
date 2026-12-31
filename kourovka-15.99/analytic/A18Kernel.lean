import A18Major
open MeasureTheory Set A17 Real FourierTransform
noncomputable section
namespace A18
abbrev J := Icc (1/2 : ℝ) 1
abbrev I := Icc (1/4 : ℝ) 1
def box := J.indicator (fun _ => (2:ℝ))
def mellin (f g : ℝ → ℝ) (x : ℝ) := ∫ u : ℝ, g u / u * f (x/u)
def eta := mellin box box
def r (u : ℝ) := eta u / u
def s := mellin b eta
lemma ip {u : ℝ} (hu : u ∈ I) : 0 < u := by linarith [hu.1]
lemma eta_eq (x : ℝ) : eta x = ∫ v in J, 2 / v * box (x/v) := by
  unfold eta mellin
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with v
  by_cases h : v ∈ J
  · rw [indicator_of_mem h, box, indicator_of_mem h]
  · rw [indicator_of_notMem h, box, indicator_of_notMem h, zero_div, zero_mul]
theorem eta_support {x : ℝ} (hx : x ∉ I) : eta x = 0 := by
  rw [eta_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro v hv
  have vp : 0 < v := by linarith [hv.1]
  have hn : x/v ∉ J := by
    intro h
    apply hx
    constructor
    · linarith [(le_div_iff₀ vp).mp h.1,hv.1]
    · linarith [(div_le_iff₀ vp).mp h.2,hv.2]
  rw [box, indicator_of_notMem hn, mul_zero]
theorem s_eq (x : ℝ) : s x = ∫ u in I, r u * b (x/u) := by
  unfold s mellin r
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => by rw [eta_support hu, zero_div, zero_mul])).symm
@[fun_prop] theorem box_meas : Measurable box := measurable_const.indicator measurableSet_Icc
@[fun_prop] theorem eta_meas : Measurable eta := by
  have h : Measurable (fun z : ℝ × ℝ => 2 / z.2 * box (z.1/z.2)) := by fun_prop
  simp_rw [funext eta_eq]
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict J)).measurable
@[fun_prop] theorem rm : Measurable r := eta_meas.div measurable_id
lemma eta_bounds (u : ℝ) : 0 ≤ eta u ∧ eta u ≤ 4 := by
  rw [eta_eq]
  constructor
  · apply setIntegral_nonneg measurableSet_Icc
    intro v hv
    have vp : 0 < v := by linarith [hv.1]
    unfold box indicator
    split <;> positivity
  · refine (integral_mono_of_nonneg (g:=fun _ => (8:ℝ)) ?_ (integrableOn_const (s:=J) isCompact_Icc.measure_lt_top.ne) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=J) measurableSet_Icc] with v hv
      change 0 ≤ 2 / v * box (u/v)
      have vp : 0 < v := by linarith [hv.1]
      unfold box indicator
      split <;> positivity
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=J) measurableSet_Icc] with v hv
      change 2 / v * box (u/v) ≤ 8
      have vp : 0 < v := by linarith [hv.1]
      unfold box indicator
      split
      · rw [div_mul_eq_mul_div, div_le_iff₀ vp]
        linarith [hv.1]
      · simp
    · norm_num [J,Real.volume_real_Icc]
lemma rb {u : ℝ} (hu : u ∈ I) : 0 ≤ r u ∧ r u ≤ 16 := by
  exact ⟨div_nonneg (eta_bounds u).1 (ip hu).le, (div_le_iff₀ (ip hu)).mpr
    (by linarith [(eta_bounds u).2,hu.1])⟩
theorem int_r : IntegrableOn r I := by
  apply (integrableOn_const (C:=(16:ℝ)) (s:=I) (μ:=volume) isCompact_Icc.measure_lt_top.ne).mono' rm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  simpa [abs_of_nonneg (rb hu).1] using (rb hu).2
@[fun_prop] theorem bm : Measurable b := by
  unfold b
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
lemma bi : Integrable (fun t => (b t : ℂ)) := by
  by_contra hn
  have g := mass
  rw [Real.fourier_real_eq_integral_exp_smul] at g
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,integral_undef hn] at g
  exact (show ((√π / √2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast (show (√π / √2 : ℝ) ≠ 0 by positivity)) g.symm
@[fun_prop] theorem hat_cont : Continuous hat := by
  have H : Continuous (𝓕 (fun t => (b t : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ bi
  exact H.comp continuous_neg
#print axioms eta_support
#print axioms int_r
#print axioms s_eq
#print axioms hat_cont
end A18
