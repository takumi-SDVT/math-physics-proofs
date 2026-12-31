import MajorNumericGlue
import SumTailGeneric
import Kourovka.Analytic.JActualLower

noncomputable section
namespace Kourovka.Analytic
open scoped BigOperators
open Real Set MeasureTheory FourierTransform ReducedDenominator MajorDenominators SingularSupportCofinal
open A17Local
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
attribute [local irreducible] MajorDenominators.denoms

def Jcut : ℂ := ∫ y in Icc (-30:ℝ) 30, e (-y)*Jproduct y
def Jfull : ℂ := ∫ y : ℝ,e (-y)*Jproduct y
def singularCut (N : ℕ) : ℂ := ∑ Q∈denoms,singularTerm Q N
def singularFull (N : ℕ) : ℂ := ∑' Q,singularTerm Q N

lemma r12Hat_product (y : ℝ) : (∏ i : Fin 5,r12Hat i y)=Jproduct y := by
  unfold Jproduct JhatB JhatS r12Hat
  simp [Fin.prod_univ_succ,r12Eta,r12Weights]
  ring

lemma arc_main_factor (N : ℕ) (hN : 0<N) (A Q : ℕ) (y : ℝ) :
    arcTwist N A Q y*(∏ i,r12LocalMain A Q y i) =
      (Complex.exp (-(2*↑Real.pi*Complex.I*(N:ℂ)*(A:ℂ)/(Q:ℂ)))*(∏ i,localCoeff (r12bModuli i) (r12bCoeffs i) A Q)) *
        (e (-y)*Jproduct y) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  unfold arcTwist r12LocalMain
  rw [Finset.prod_mul_distrib,r12Hat_product]
  have hphase : -(N:ℝ)*((A:ℝ)/Q+y/N)=(-(N:ℝ)*A/Q)+(-y) := by
    field_simp
    ring
  rw [hphase,e_add]
  have he : e (-(N:ℝ)*A/Q)=Complex.exp (-(2*↑Real.pi*Complex.I*(N:ℂ)*(A:ℂ)/(Q:ℂ))) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [he]
  ring

theorem majorMain_factor (N : ℕ) (hN : 0<N) : majorMain N=singularCut N*Jcut := by
  unfold majorMain singularCut Jcut
  simp_rw [arc_main_factor N hN,integral_const_mul]
  simp_rw [←Finset.sum_mul]
  apply congrArg (fun z : ℂ=>z*(∫ y in Icc (-30:ℝ) 30,e (-y)*Jproduct y))
  apply Finset.sum_congr rfl
  intro Q _
  unfold singularTerm
  push_cast
  rfl

lemma integrable_Jweighted : Integrable (fun y : ℝ=>e (-y)*Jproduct y) := by
  apply Jproduct_int.norm.mono' ((continuous_e.comp continuous_neg).mul
    (by rw [show Jproduct=(fun y=>𝓕 (fun t => (Jfunc t:ℂ)) (-y)) by funext y; exact (Jfunc_ft y).symm]
        exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ Jfunc_int).comp continuous_neg)).aestronglyMeasurable
  filter_upwards with y
  change ‖e (-y)*Jproduct y‖ ≤ ‖Jproduct y‖
  rw [norm_mul,norm_e,one_mul]

lemma Jcut_le_four : ‖Jcut‖≤4 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm : (fun y : ℝ=>‖e (-y)*Jproduct y‖)=productHat := by
    funext y; rw [norm_mul,norm_e,one_mul,Jproduct_norm]
  rw [hnorm]
  exact (setIntegral_le_integral productHat_integrable_and_bound.1 (Filter.Eventually.of_forall productHat_nonneg)).trans
    productHat_integrable_and_bound.2.le

lemma Jcut_tail : ‖Jcut-Jfull‖<5.3e-14 := by
  let f := fun y : ℝ=>e (-y)*Jproduct y
  let s : Set ℝ := Icc (-30) 30
  have hs : MeasurableSet s := measurableSet_Icc
  have htail : sᶜ = {y : ℝ | 30 < |y|} := by
    ext y
    change (¬ (-30≤y ∧ y≤30)) ↔ 30 < |y|
    rw [←abs_le,not_le]
  have he : Jfull=Jcut+∫ y in sᶜ,f y := by
    exact (integral_add_compl hs integrable_Jweighted).symm
  rw [he,sub_add_cancel_left,norm_neg]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  rw [htail,show (fun y : ℝ=>‖f y‖)=productHat by funext y; unfold f; rw [norm_mul,norm_e,one_mul,Jproduct_norm]]
  exact productHat_tail_bound

lemma singularTerm_mass (N : ℕ) (Q : ℕ) : ‖singularTerm Q N‖≤(absoluteMass Q:ℝ) := by
  by_cases hQ : 0<Q
  · rw [absoluteMass_eq_actual Q hQ]
    unfold singularTerm
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _=>?_ )
    rw [norm_mul,Complex.norm_exp,norm_prod]
    have he : (-(2 * ↑Real.pi * Complex.I * ↑(N:ℤ) * ↑A / ↑Q) : ℂ).re=0 := by
      simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.normSq]
    rw [he,exp_zero,one_mul]
  · have : Q=0 := by omega
    subst Q
    rw [term_zero_zero,norm_zero]
    exact_mod_cast mass_nonneg 0

lemma mass_summable : Summable (fun Q=>(absoluteMass Q:ℝ)) := by
  apply summable_of_sum_le (c:=(absoluteUpper 1000:ℝ))
  · intro Q
    change (0:ℝ)≤(absoluteMass Q:ℝ)
    exact_mod_cast mass_nonneg Q
  · intro t
    exact_mod_cast absoluteMass_sum_le t 1000 (by norm_num)

lemma singularFull_le_one (N : ℕ) : ‖singularFull N‖≤1 := by
  unfold singularFull
  exact (norm_tsum_le_tsum_norm (actual_absolute_summable (N:ℤ))).trans
    (((actual_absolute_summable (N:ℤ)).tsum_le_tsum (singularTerm_mass N) mass_summable).trans absMass_total_le_one)

lemma singular_cut_tail (N : ℕ) :
    ‖singularCut N-singularFull N‖*4/mainLower<6e-7 := by
  have h := norm_finite_tsum_tail (f:=fun Q=>singularTerm Q (N:ℤ))
    (m:=fun Q=>(absoluteMass Q:ℝ)) denoms (actual_absolute_summable N)
    mass_summable (singularTerm_mass N)
  change ‖singularCut N-singularFull N‖≤_ at h
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by norm_num)) mainLower_pos.le).trans_lt absMass_tail_norm

#print axioms majorMain_factor
#print axioms Jcut_tail
#print axioms singular_cut_tail
end Kourovka.Analytic
