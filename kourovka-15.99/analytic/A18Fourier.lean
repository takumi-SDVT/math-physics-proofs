import A18Kernel
open MeasureTheory A17 A17Local FourierTransform
noncomputable section
namespace A18
def L (δ u x : ℝ) := (r u : ℂ) * ((b (x/u) : ℂ) * e (x*δ))
lemma ft (f : ℝ → ℝ) (δ : ℝ) : 𝓕 (fun x => (f x : ℂ)) (-δ) =
    ∫ x : ℝ, (f x : ℂ) * e (x*δ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, mul_comm, e]
  push_cast
  ring_nf
lemma lnorm (δ u x : ℝ) : ‖L δ u x‖ = |r u| * ‖(b (x/u) : ℂ)‖ := by
  rw [L,norm_mul,norm_mul_e,Complex.norm_real,Real.norm_eq_abs]
lemma li (δ : ℝ) : Integrable (Function.uncurry (L δ)) ((volume.restrict I).prod volume) := by
  have lm : Measurable (Function.uncurry (L δ)) := by
    have em := continuous_e.measurable
    unfold Function.uncurry L
    fun_prop
  apply (integrable_prod_iff lm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    refine ((bi.comp_div (ip hu).ne').norm.const_mul |r u|).mono'
      (lm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards with x
    exact (lnorm δ u x).le
  · simp only [Function.uncurry_apply_pair, lnorm, integral_const_mul]
    have a : IntegrableOn (fun u => |r u| * (|u| * ∫ x : ℝ, ‖(b x : ℂ)‖)) I := by
      have g : IntegrableOn (fun u : ℝ => |u| * ∫ x : ℝ, ‖(b x : ℂ)‖) I :=
        ContinuousOn.integrableOn_Icc (by fun_prop)
      refine g.bdd_mul (c:=(16:ℝ)) (f:=fun u => |r u|) (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      simpa [abs_of_nonneg (rb hu).1] using (rb hu).2
    simpa only [IntegrableOn, Measure.integral_comp_div (fun x => ‖(b x : ℂ)‖), smul_eq_mul] using a
lemma lin (δ : ℝ) {u : ℝ} (hu : u ∈ I) :
    (∫ x, L δ u x) = (eta u : ℂ) * hat (δ*u) := by
  have up := ip hu
  have eq (x : ℝ) : x*δ = x/u*(δ*u) := by field_simp
  unfold L
  rw [integral_const_mul]
  simp_rw [eq]
  rw [Measure.integral_comp_div (fun x => (b x : ℂ) * e (x*(δ*u))) u, abs_of_pos up,
    Complex.real_smul, hat, ft, r, Complex.ofReal_div]
  have un : (u:ℂ) ≠ 0 := by exact_mod_cast up.ne'
  field_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]
lemma lout (δ x : ℝ) : (∫ u in I, L δ u x) = (s x : ℂ) * e (x*δ) := by
  rw [s_eq, ← integral_complex_ofReal, ← integral_mul_const]
  simp only [L,Complex.ofReal_mul,mul_assoc]
theorem fourierS (δ : ℝ) : 𝓕 (fun x => (s x : ℂ)) (-δ) =
    ∫ u in I, (eta u : ℂ) * hat (δ*u) := by
  rw [ft]
  simp_rw [← lout]
  rw [← integral_integral_swap (li δ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact lin δ hu
theorem main_int (δ : ℝ) : IntegrableOn (fun u => (eta u : ℂ) * hat (δ*u)) I := by
  apply (li δ).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact lin δ hu
#print axioms fourierS
#print axioms main_int
end A18
