import Kourovka.Analytic.ActualWeightedCount
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Real Set A18
open scoped ArithmeticFunction.vonMangoldt BigOperators

theorem gaussian_b_le_sup (t : ℝ) : A17.b t≤0.736 := by
  unfold A17.b
  split
  · have hh : t^2/2≤exp (t^2/2-1) := by linarith [add_one_le_exp (t^2/2-1)]
    have h := mul_le_mul_of_nonneg_right hh (exp_pos (-(t^2)/2)).le
    rw [← exp_add,show t^2/2-1+ -(t^2)/2 = -1 by ring] at h
    have hE : 2*exp (-1)≤0.736 := by
      rw [exp_neg,← div_eq_mul_inv]
      apply (div_le_iff₀ (exp_pos _)).2
      linarith [exp_one_gt_d9]
    linarith
  · norm_num

theorem gaussian_b_le_sq (t : ℝ) : A17.b t≤t^2 := by
  unfold A17.b
  split
  · exact mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr (by nlinarith))
  · positivity

theorem boxMoment_one : boxMoment 1=2*log 2 := by
  unfold boxMoment J
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ)≤1)]
  simp only [pow_one,div_eq_mul_inv,intervalIntegral.integral_const_mul]
  rw [integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

theorem r_mass : (∫ u in A18.I, A18.r u) = (2*log 2)^2 := by
  unfold A18.r
  simpa only [pow_one,boxMoment_one] using etaMoment_square 1

theorem smoothed_b_integrable_kernel (t : ℝ) :
    IntegrableOn (fun u => A18.r u * A17.b (t/u)) A18.I := by
  apply (A18.int_r.mul_const (0.736:ℝ)).mono'
  · exact (A18.rm.mul (A18.bm.comp (measurable_const.div measurable_id))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hp := (A18.rb hu).1
  have hb : 0≤A17.b (t/u) := by unfold A17.b; split <;> positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp hb)]
  exact mul_le_mul_of_nonneg_left (gaussian_b_le_sup _) hp

theorem smoothed_b_le_sup (t : ℝ) : A18.s t≤1.42 := by
  rw [A18.s_eq]
  calc
    _ ≤ ∫ u in A18.I, A18.r u*0.736 := by
      apply integral_mono_ae (smoothed_b_integrable_kernel t) (A18.int_r.mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact mul_le_mul_of_nonneg_left (gaussian_b_le_sup _) (A18.rb hu).1
    _ = (2*log 2)^2*0.736 := by rw [integral_mul_const,r_mass]
    _ ≤ 1.42 := by
      have hlog : 0≤log 2 := log_nonneg (by norm_num)
      have hh : (2*log 2)^2≤(2*0.694:ℝ)^2 := by
        apply pow_le_pow_left₀ (by positivity) (by linarith [log_two_lt_d9])
      nlinarith

theorem smoothed_b_le_sq (t : ℝ) : A18.s t≤9*t^2 := by
  rw [A18.s_eq]
  calc
    _ ≤ ∫ u in A18.I, t^2*(A18.eta u/u^3) := by
      apply integral_mono_ae (smoothed_b_integrable_kernel t) ((eta_moment_integrable 3).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      calc
        _ ≤ A18.r u*(t/u)^2 := mul_le_mul_of_nonneg_left (gaussian_b_le_sq _) (A18.rb hu).1
        _ = _ := by unfold A18.r; field_simp [(A18.ip hu).ne']
    _ = _ := by rw [integral_const_mul,eta_inverse_cube_moment,mul_comm]

def etaSup (i : Fin 5) : ℝ := if i=2 ∨ i=3 then 0.736 else 1.42

theorem r12Eta_sup (i : Fin 5) (x : ℝ) : r12Eta i x≤etaSup i := by
  by_cases hi : i=2 ∨ i=3
  · simpa only [r12Eta,etaSup,hi,if_true] using gaussian_b_le_sup x
  · simpa only [r12Eta,etaSup,hi,if_false] using smoothed_b_le_sup x

theorem r12Eta_small (i : Fin 5) (x : ℝ) : r12Eta i x≤16*x^2 := by
  by_cases hi : i=2 ∨ i=3
  · simpa only [r12Eta,hi,if_true] using (gaussian_b_le_sq x).trans (by nlinarith [sq_nonneg x])
  · simpa only [r12Eta,hi,if_false] using (smoothed_b_le_sq x).trans (by nlinarith [sq_nonneg x])

lemma r12Weight_zero_nonprimepow (N : ℝ) (i : Fin 5) {n : ℕ}
    (hn : ¬IsPrimePow n) : r12Weight N i n=0 := by
  unfold r12Weight
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  split <;> simp

lemma r12Weight_zero_wrongAP (N : ℝ) (i : Fin 5) {n : ℕ}
    (hn : n%ReducedDenominator.r12bModuli i≠1) : r12Weight N i n=0 := by
  simp [r12Weight,hn]

theorem r12Weight_upper {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ)) (i : Fin 5)
    {n : ℕ} (hn : n≤N) :
    r12Weight N i n≤etaSup i*log N/(L1*r12X N i) := by
  have hX : 0<r12X N i := by linarith [r12X_lower hN i]
  have hL := L1_pos
  have hNp : 0<(N:ℝ) := by
    have hm : 0<MajorRaw.Nmin := by norm_num [MajorRaw.Nmin]
    exact hm.trans_le hN
  have hNl : 1≤(N:ℝ) := by
    have hm : 1≤MajorRaw.Nmin := by norm_num [MajorRaw.Nmin]
    exact hm.trans hN
  have hsup : 0≤etaSup i := by fin_cases i <;> norm_num [etaSup]
  by_cases hn0 : n=0
  · subst n
    simp only [r12Weight,Nat.zero_mod,zero_ne_one,if_false]
    positivity
  · unfold r12Weight
    split
    · apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_comm (etaSup i)]
      exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans
        (log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hn)))
        (r12Eta_sup i _) (r12Eta_nonneg i _) (log_nonneg hNl)
    · exact div_nonneg (mul_nonneg hsup (log_nonneg hNl)) (by positivity)

theorem r12Weight_small_le {N : ℝ} (hN : MajorRaw.Nmin≤N) (i : Fin 5)
    {n : ℕ} (hn : 1≤n) (hn19 : n≤19) :
    r12Weight N i n≤log 19*16*(19/r12X N i)^2/(L1*r12X N i) := by
  have hX : 0<r12X N i := by linarith [r12X_lower hN i]
  have hL := L1_pos
  unfold r12Weight
  split
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans
      (log_le_log (by exact_mod_cast hn) (by exact_mod_cast hn19)))
      ((r12Eta_small i _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast hn19) hX.le) 2) (by norm_num)))
      (r12Eta_nonneg i _) (log_nonneg (by norm_num))
  · positivity

theorem r12Weight_small_sum {N : ℝ} (hN : MajorRaw.Nmin≤N) (i : Fin 5) :
    (∑ n∈Finset.Icc 1 19,r12Weight N i n) ≤
      19*log 19*16*(19/r12X N i)^2/(L1*r12X N i) := by
  calc
    _ ≤ ∑ _n∈Finset.Icc (1:ℕ) 19,log 19*16*(19/r12X N i)^2/(L1*r12X N i) :=
      Finset.sum_le_sum fun n hn => r12Weight_small_le hN i (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    _ = _ := by simp; ring

#print axioms r12Weight_small_sum
#print axioms r12Weight_upper
#print axioms r12Eta_sup
#print axioms r12Eta_small
end Kourovka.Analytic
