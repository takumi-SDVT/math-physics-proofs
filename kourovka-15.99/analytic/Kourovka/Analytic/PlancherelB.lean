import Kourovka.Analytic.FourierTailBounds
import Mathlib.Analysis.Fourier.Inversion
import Norm

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set FourierTransform

theorem normHatB_int : Integrable normHatB := by
  have ht := (symmetric_tail_le normHatB 1 0.026 3 (by norm_num) (by norm_num)
    normHatB_cont.aestronglyMeasurable normHatB_nonneg
    (fun x hx => normHatB_le_cubic x (by intro h; subst x; norm_num at hx))).1
  have hm : IntegrableOn normHatB (Icc (-1:ℝ) 1) := normHatB_cont.integrableOn_Icc
  have hc : Icc (-1:ℝ) 1 = {x : ℝ | 1 < |x|}ᶜ := by
    ext x
    simp [abs_le]
  rw [hc] at hm
  have hi := ht.union hm
  rw [union_compl_self,integrableOn_univ] at hi
  exact hi

theorem B_ft_int : Integrable (𝓕 (fun t => (A17.b t:ℂ))) := by
  let F := 𝓕 (fun t => (A17.b t:ℂ))
  have hc : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ A18.bi
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  have h := (normHatB_int.const_mul L1).comp_neg
  apply h.congr
  filter_upwards with x
  unfold normHatB
  simp only [neg_neg]
  field_simp [L1_pos.ne']
  rfl

theorem fourier_plancherel_real_integrable {f : ℝ → ℂ} (hf : Integrable f)
    (hF : Integrable (𝓕 f)) (hc : Continuous f) :
    (∫ x : ℝ, ‖𝓕 f x‖^2) = ∫ x : ℝ, ‖f x‖^2 := by
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (L := (innerSL ℝ (E := ℝ)).toLinearMap₁₂)
    (innerSL ℂ (E := ℂ)) Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf hF
  have hflip : ((innerSL ℝ (E := ℝ)).toLinearMap₁₂).flip =
      (innerSL ℝ (E := ℝ)).toLinearMap₁₂ := by
    ext x y
    simp [innerSL_apply_apply, real_inner_comm]
  rw [hflip] at h
  change (∫ x : ℝ, inner ℂ (𝓕 f x) (𝓕 f x)) =
    ∫ x : ℝ, inner ℂ (f x) (𝓕⁻ (𝓕 f) x) at h
  rw [hc.fourierInv_fourier_eq hf hF] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  have cast_pow_int (g : ℝ → ℂ) : (∫ x : ℝ, ((‖g x‖:ℝ):ℂ)^2) =
      (((∫ x : ℝ, ‖g x‖^2):ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    exact (Complex.ofReal_pow _ _).symm
  change (∫ x : ℝ, ((‖𝓕 f x‖:ℝ):ℂ)^2) =
    ∫ x : ℝ, ((‖f x‖:ℝ):ℂ)^2 at h
  rw [cast_pow_int,cast_pow_int] at h
  exact Complex.ofReal_inj.mp h

theorem B_plancherel : (∫ x : ℝ, ‖A18.hat x‖^2) = A17.B2 := by
  have hC : Continuous (fun x => (A17.b x:ℂ)) := by
    have h : (fun x => (A17.b x:ℂ)) =
        fun x => (((max 0 x)^2 * Real.exp (-(x^2)/2):ℝ):ℂ) := by
      funext x
      by_cases hx : 0<x
      · simp [A17.b,hx,max_eq_right hx.le]
      · simp [A17.b,hx,max_eq_left (le_of_not_gt hx)]
    rw [h]
    fun_prop
  have h := fourier_plancherel_real_integrable A18.bi B_ft_int hC
  unfold A18.hat
  rw [integral_neg_eq_self (fun x : ℝ => ‖𝓕 (fun t => (A17.b t:ℂ)) x‖ ^ 2) volume,h]
  simp_rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi (0:ℝ))
    (f:=fun t => A17.b t^2) (fun t ht => by simp [A17.b,show ¬0<t from ht])]
  exact A17.normalization

#print axioms fourier_plancherel_real_integrable
#print axioms B_plancherel
end Kourovka.Analytic
