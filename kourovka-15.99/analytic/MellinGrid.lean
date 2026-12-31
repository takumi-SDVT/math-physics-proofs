import GaussianGrid
import Kourovka.Analytic.MellinMoments

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Real Set Finset A18

lemma grid_boxMoment_one : boxMoment 1=2*log 2 := by
  unfold boxMoment J
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ)≤1)]
  simp only [pow_one,div_eq_mul_inv,intervalIntegral.integral_const_mul]
  rw [integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

lemma grid_r_mass : (∫ u in A18.I,A18.r u)=(2*log 2)^2 := by
  unfold A18.r
  simpa only [pow_one,grid_boxMoment_one] using etaMoment_square 1

lemma grid_s_kernel_int (t : ℝ) :
    IntegrableOn (fun u=>A18.r u*A17.b (t/u)) A18.I := by
  apply (A18.int_r.mul_const (0.736:ℝ)).mono'
  · exact (A18.rm.mul (A18.bm.comp (measurable_const.div measurable_id))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (A18.rb hu).1 (grid_b_nonneg _))]
  exact mul_le_mul_of_nonneg_left (grid_b_sup _) (A18.rb hu).1

theorem actual_s_grid (X p : ℝ) (hX : 0<X) (hp : 0<p) (N : ℕ) :
    (∑ j∈range (N+1),A18.s ((1+p*j)/X))≤(X/p)*√(π/2)+2*1.42 := by
  let f := fun (j : ℕ) (u : ℝ)=>A18.r u*A17.b ((1+p*j)/X/u)
  have fi (j : ℕ) (_ : j∈range (N+1)) : IntegrableOn (f j) A18.I :=
    grid_s_kernel_int _
  have heta : IntegrableOn A18.eta A18.I := by
    have h : IntegrableOn (fun u=>A18.eta u/u^0) A18.I := by
      apply (momentKernel_integrable 0).integral_prod_left.congr
      filter_upwards with u
      change (∫ v in J,momentKernel 0 u v)=eta u/u^0
      rw [A18.eta_eq,←integral_div]
      rfl
    simpa using h
  have hsum := integrable_finsetSum (s:=range (N+1)) fi
  have hdom := (heta.const_mul ((X/p)*√(π/2))).add (A18.int_r.mul_const (2*0.736))
  simp_rw [A18.s_eq]
  change (∑ j∈range (N+1),∫ u in A18.I,f j u)≤_
  rw [←integral_finsetSum _ fi]
  calc
    _ ≤ ∫ u in A18.I,((X/p)*√(π/2))*A18.eta u+A18.r u*(2*0.736) := by
      apply integral_mono_ae hsum hdom
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hp' := A18.ip hu
      have h := actual_b_grid (X*u) p (mul_pos hX hp') hp N
      have h2 : (∑ j∈range (N+1),f j u)=
          A18.r u*(∑ j∈range (N+1),A17.b ((1+p*j)/(X*u))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        unfold f
        rw [div_div]
      rw [h2]
      apply (mul_le_mul_of_nonneg_left h (A18.rb hu).1).trans_eq
      change A18.r u*(X*u/p*√(π/2)+2*0.736)=X/p*√(π/2)*A18.eta u+A18.r u*(2*0.736)
      unfold A18.r
      field_simp [hp'.ne',hp.ne'] <;> ring
    _ = (X/p)*√(π/2)+(2*0.736)*((2*log 2)^2) := by
      rw [integral_add (heta.const_mul _) (A18.int_r.mul_const _),integral_const_mul,
        integral_mul_const,eta_mass,grid_r_mass,mul_one,mul_comm ((2*log 2)^2)]
    _ ≤ _ := by
      have hlog : 0≤log 2 := log_nonneg (by norm_num)
      have hh : (2*log 2)^2≤(2*0.694:ℝ)^2 := by
        apply pow_le_pow_left₀ (by positivity) (by linarith [log_two_lt_d9])
      nlinarith

#print axioms actual_s_grid
end Kourovka.Analytic
