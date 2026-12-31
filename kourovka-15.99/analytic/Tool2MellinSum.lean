import Tool2MellinSwap
import A18Mellin

-- Adapted from TG MinorArcs/EtaStar.lean, fixed 2301f041 (Apache-2.0).
-- We use eta_box_exact and the actual local unscaled A18.s, and existing A18.absS for summability.
noncomputable section
namespace Kourovka.Analytic
open Real MeasureTheory Set A17Local
open scoped ArithmeticFunction.vonMangoldt

lemma term_one (f : ℝ→ℝ) (X α : ℝ) (n : ℕ) :
    A18.term 1 f X α n=((Λ n*f (n/X):ℝ):ℂ)*e (n*α) := by
  have h : (n : ZMod 1)=1 := Subsingleton.elim _ _
  simp [A18.term,h]

theorem actual_s_mellin_sum {X : ℝ} (hX : 0<X) (α : ℝ) :
    A18.S 1 A18.s X α =
      ∫ v in Ioi (0:ℝ),A18.S 1 eta2Local (X*v) α * ((A17.b v/v:ℝ):ℂ) := by
  have en (v : ℝ) : 0≤eta2Local v := by
    rw [←eta_box_exact]
    exact (A18.eta_bounds v).1
  have eu (v : ℝ) : eta2Local v≤4 := by
    rw [←eta_box_exact]
    exact (A18.eta_bounds v).2
  let F : ℕ→ℝ→ℂ := fun n v =>
    ((Λ n * eta2Local (n/(X*v)) * (A17.b v/v):ℝ):ℂ)*e (n*α)
  have hphiw (v : ℝ) (hv : 0<v) : A17.b v/v=v*exp (-(1/2)*v^2) := by
    rw [A17.b,if_pos hv]
    field_simp
  have hstar (n : ℕ) : A18.s (n/X)=∫ v in Ioi (0:ℝ),eta2Local (n/(X*v))*(A17.b v/v) := by
    rw [actual_s_swap]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    change eta2Local (n/X/v)*A17.b v/v=eta2Local (n/(X*v))*(A17.b v/v)
    rw [div_div,mul_div_assoc]
  have hstar0 (n : ℕ) : 0≤A18.s (n/X) := by
    rw [hstar]
    exact setIntegral_nonneg measurableSet_Ioi (fun v hv=>mul_nonneg (en _) (div_nonneg (grid_b_nonneg _) hv.le))
  have hmeas (n : ℕ) : Measurable (fun v : ℝ=>eta2Local (n/(X*v))*(A17.b v/v)) := by
    rw [←eta_box_exact]
    exact (A18.eta_meas.comp (measurable_const.div (measurable_const.mul measurable_id))).mul
      (A18.bm.div measurable_id)
  have hgauss : IntegrableOn (fun v : ℝ=>v*exp (-(1/2)*v^2)) (Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq (b:=1/2) (by norm_num)).integrableOn
  have hint_real (n : ℕ) : IntegrableOn (fun v : ℝ=>eta2Local (n/(X*v))*(A17.b v/v)) (Ioi 0) := by
    refine Integrable.mono' (hgauss.const_mul 4) (hmeas n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hvp : 0<v := hv
    have hg : 0≤v*exp (-(1/2)*v^2) := by positivity
    rw [hphiw v hv,Real.norm_eq_abs,abs_mul,abs_of_nonneg (en _),abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_right (eu _) hg
  have hFint (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 0)) := by
    have hh : Integrable (fun v : ℝ=>((Λ n*(eta2Local (n/(X*v))*(A17.b v/v)):ℝ):ℂ))
        (volume.restrict (Ioi 0)) := ((hint_real n).const_mul (Λ n)).ofReal
    refine (hh.mul_const (e (n*α))).congr (Filter.Eventually.of_forall fun v=>?_ )
    simp only [F,mul_assoc]
  have hFn (n : ℕ) : (∫ v in Ioi (0:ℝ), F n v)=A18.term 1 A18.s X α n := by
    rw [term_one]
    simp only [F]
    rw [integral_mul_const,integral_complex_ofReal,hstar n,←integral_const_mul]
    congr 3
    funext v
    ring
  have hFnorm (n : ℕ) : (∫ v in Ioi (0:ℝ),‖F n v‖)=‖A18.term 1 A18.s X 0 n‖ := by
    rw [term_one,mul_zero,e_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hstar0 n)),hstar n,←integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv=>?_
    simp only [F,norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,abs_of_nonneg (en _),
      abs_of_nonneg (div_nonneg (grid_b_nonneg _) hv.le)]
    ring
  have hsum : Summable fun n=>∫ v in Ioi (0:ℝ),‖F n v‖ := by
    simp_rw [hFnorm]
    apply Summable.of_nonneg_of_le (fun n=>norm_nonneg _) _ (A18.absolute 1 0 hX)
    intro n
    rw [A18.one_term]
    exact norm_integral_le_integral_norm _
  have key := integral_tsum_of_summable_integral_norm hFint hsum
  unfold A18.S
  rw [tsum_congr fun n=>(hFn n).symm,key]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv=>?_ )
  rw [←tsum_mul_right]
  apply tsum_congr
  intro n
  rw [term_one]
  unfold F
  push_cast
  ring

theorem actual_s_mellin_norm {X : ℝ} (hX : 0<X) (α : ℝ) :
    ‖A18.S 1 A18.s X α‖≤
      ∫ v in Ioi (0:ℝ), ‖A18.S 1 eta2Local (X*v) α‖*(A17.b v/v) := by
  rw [actual_s_mellin_sum hX]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  change ‖A18.S 1 eta2Local (X*v) α * ((A17.b v/v:ℝ):ℂ)‖=‖A18.S 1 eta2Local (X*v) α‖*(A17.b v/v)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (grid_b_nonneg _) hv.le)]

#print axioms actual_s_mellin_sum
#print axioms actual_s_mellin_norm
end Kourovka.Analytic
