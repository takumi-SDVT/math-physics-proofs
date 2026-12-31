import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Kourovka.Analytic
open MeasureTheory Set Filter Topology

noncomputable def gauss (t : ℝ) := Real.exp (-t^2/2)
noncomputable def gterm (n : ℕ) (t : ℝ) := t^n * gauss t
noncomputable def gb0 := gterm 2
noncomputable def gb1 (t : ℝ) := 2*gterm 1 t-gterm 3 t
noncomputable def gb2 (t : ℝ) := gterm 4 t-5*gterm 2 t+2*gterm 0 t
noncomputable def gb3 (t : ℝ) := -gterm 5 t+9*gterm 3 t-12*gterm 1 t

theorem gauss_deriv (t : ℝ) : HasDerivAt gauss (-t*gauss t) t := by
  unfold gauss
  convert (((hasDerivAt_id t).pow 2).neg.div_const 2).exp using 1 <;> simp <;> ring

theorem gterm_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (gterm n) ((n:ℝ)*gterm (n-1) t-gterm (n+1) t) t := by
  unfold gterm
  convert ((hasDerivAt_id t).pow n).mul (gauss_deriv t) using 1
  · rfl
  · simp only [Pi.pow_apply,id_eq,mul_one,pow_succ]
    ring

theorem gb01 (t : ℝ) : HasDerivAt gb0 (gb1 t) t := by
  convert gterm_deriv 2 t using 1 <;> norm_num [gb0,gb1]
theorem gb12 (t : ℝ) : HasDerivAt gb1 (gb2 t) t := by
  convert ((gterm_deriv 1 t).const_mul 2).sub (gterm_deriv 3 t) using 1
  · funext x; simp [gb1,Pi.sub_apply]
  · norm_num [gb2]; ring
theorem gb23 (t : ℝ) : HasDerivAt gb2 (gb3 t) t := by
  convert ((gterm_deriv 4 t).sub ((gterm_deriv 2 t).const_mul 5)).add ((gterm_deriv 0 t).const_mul 2) using 1
  · funext x; simp [gb2,Pi.add_apply,Pi.sub_apply]
  · norm_num [gb3]; ring

theorem gterm_integrable (n : ℕ) : IntegrableOn (gterm n) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b:=1/2)
    (by norm_num : (0:ℝ)<1/2) (s:=(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  change IntegrableOn (fun x : ℝ => x^n*Real.exp (-x^2/2)) (Ioi 0)
  convert h using 1
  funext x
  rw [Real.rpow_natCast]
  congr 2
  ring

theorem gb0_integrable : IntegrableOn gb0 (Ioi 0) := gterm_integrable 2
theorem gb1_integrable : IntegrableOn gb1 (Ioi 0) :=
  ((gterm_integrable 1).const_mul 2).sub (gterm_integrable 3)
theorem gb2_integrable : IntegrableOn gb2 (Ioi 0) :=
  ((gterm_integrable 4).sub ((gterm_integrable 2).const_mul 5)).add ((gterm_integrable 0).const_mul 2)
theorem gb3_integrable : IntegrableOn gb3 (Ioi 0) :=
  (((gterm_integrable 5).neg).add ((gterm_integrable 3).const_mul 9)).sub ((gterm_integrable 1).const_mul 12)

theorem gterm_decay (n : ℕ) : Tendsto (gterm n) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (1/2) (by norm_num)
  simp only [Real.rpow_natCast] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    unfold gterm gauss
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    unfold gterm gauss
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    nlinarith

theorem gb0_decay : Tendsto gb0 atTop (𝓝 0) := gterm_decay 2
theorem gb1_decay : Tendsto gb1 atTop (𝓝 0) := by
  change Tendsto (fun x => 2*gterm 1 x-gterm 3 x) atTop (𝓝 0)
  simpa only [mul_zero,sub_zero] using ((gterm_decay 1).const_mul 2).sub (gterm_decay 3)
theorem gb2_decay : Tendsto gb2 atTop (𝓝 0) := by
  change Tendsto (fun x => gterm 4 x-5*gterm 2 x+2*gterm 0 x) atTop (𝓝 0)
  simpa only [mul_zero,sub_zero,add_zero] using
    (((gterm_decay 4).sub ((gterm_decay 2).const_mul 5)).add ((gterm_decay 0).const_mul 2))

theorem gb0_zero : gb0 0 = 0 := by norm_num [gb0,gterm,gauss]
theorem gb1_zero : gb1 0 = 0 := by norm_num [gb1,gterm,gauss]
theorem gb2_zero : gb2 0 = 2 := by norm_num [gb2,gterm,gauss]

theorem gb2_cont : Continuous gb2 := continuous_iff_continuousAt.mpr (fun x => (gb23 x).continuousAt)
theorem gb3_cont : Continuous gb3 := by unfold gb3 gterm gauss; fun_prop

#print axioms gb23
#print axioms gb3_integrable
#print axioms gb2_decay
end Kourovka.Analytic
