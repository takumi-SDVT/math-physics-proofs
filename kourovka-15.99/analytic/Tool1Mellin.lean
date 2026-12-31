import Tool1Actual
import A18Fourier
import A18Mellin
import MellinGrid

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory A17 Real FourierTransform A18

theorem actual_s_tool1_error (major : A17.R12Major)
    {q : ℕ} [NeZero q] (hq : q≤300000) (a : ℕ) (ha : a.Coprime q)
    {X δ : ℝ} (hx : 4*Tool1Raw.Xmin≤X) (hδ : |δ|≤1.2e6/(q:ℝ)) :
    ‖A18.S 1 A18.s X ((a:ℝ)/q+δ/X)-X*A18.C (one_dvd q) ((a:ℝ)/q)*
      𝓕 (fun x => (A18.s x : ℂ)) (-δ)‖ ≤0.000099*√(π/2)*X := by
  let h : 1∣q := one_dvd q
  let β : ℝ := (a:ℝ)/q
  have hp : 0<Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
  have xp : 0<X := by linarith
  have heta : IntegrableOn A18.eta A18.I := by
    have hh : IntegrableOn (fun u=>A18.eta u/u^0) A18.I := by
      apply (momentKernel_integrable 0).integral_prod_left.congr
      filter_upwards with u
      change (∫ v in J,momentKernel 0 u v)=eta u/u^0
      rw [A18.eta_eq,←integral_div]
      rfl
    simpa using hh
  change ‖S 1 s X (β+δ/X)-X*C h β*𝓕 (fun x => (s x:ℂ)) (-δ)‖≤_
  rw [exchange 1 _ xp, fourierS, ←integral_const_mul,
    ←integral_sub (mix_int 1 _ xp) ((main_int δ).const_mul _)]
  calc
    _ ≤ ∫ u in I, (0.000099*√(π/2)*X)*eta u := by
      apply norm_integral_le_of_norm_le (heta.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have up := ip hu
      have xx : Tool1Raw.Xmin≤X*u := by
        have h1 := mul_le_mul_of_nonneg_left (show (1/4:ℝ)≤u from hu.1) xp.le
        linarith
      have tt : |δ*u|≤1.2e6/(q:ℝ) := by
        rw [abs_mul,abs_of_pos up]
        exact (mul_le_of_le_one_right (abs_nonneg δ) hu.2).trans hδ
      have aa := actual_b_tool1_error major hq a ha xx tt
      rw [mul_div_mul_right _ _ up.ne'] at aa
      have main : X*C h β*((eta u:ℂ)*hat (δ*u))=
          (r u:ℂ)*(↑(X*u)*C h β*hat (δ*u)) := by
        have un : (u:ℂ)≠0 := by exact_mod_cast up.ne'
        rw [r,Complex.ofReal_div,Complex.ofReal_mul]
        field_simp
      rw [mix,main,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rb hu).1]
      apply (mul_le_mul_of_nonneg_left aa (rb hu).1).trans_eq
      unfold r
      field_simp [up.ne'] <;> ring
    _ = _ := by rw [integral_const_mul,eta_mass,mul_one]

#print axioms actual_s_tool1_error
end Kourovka.Analytic
