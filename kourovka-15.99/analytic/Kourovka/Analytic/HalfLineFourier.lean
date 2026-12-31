import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Kourovka.Analytic
open MeasureTheory Set Filter Topology

noncomputable def wave (w x : ℝ) : ℂ := Complex.exp ((w:ℂ)*Complex.I*(x:ℂ))

theorem wave_norm (w x : ℝ) : ‖wave w x‖ = 1 := by
  simp [wave,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem wave_deriv (w x : ℝ) :
    HasDerivAt (wave w) ((w:ℂ)*Complex.I*wave w x) x := by
  unfold wave
  have h := (((hasDerivAt_id (x:ℂ)).const_mul ((w:ℂ)*Complex.I)).cexp).comp_ofReal
  simpa [mul_comm] using h

theorem wave_cont (w : ℝ) : Continuous (wave w) :=
  continuous_iff_continuousAt.mpr (fun x => (wave_deriv w x).continuousAt)

theorem wave_int {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) (w : ℝ) :
    IntegrableOn (fun x => f x * wave w x) (Ioi 0) := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (wave_cont w).aestronglyMeasurable)
  filter_upwards with x
  simp [norm_mul,wave_norm]

theorem wave_tendsto_zero {f : ℝ → ℂ} (hf : Tendsto f atTop (𝓝 0)) (w : ℝ) :
    Tendsto (fun x => f x * wave w x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [norm_mul,wave_norm] using hf.norm

noncomputable def halfFt (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ x in Ioi (0:ℝ), f x * wave w x

theorem halfFt_ibp {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hi : IntegrableOn f (Ioi 0)) (hi' : IntegrableOn f' (Ioi 0))
    (ht : Tendsto f atTop (𝓝 0)) (w : ℝ) :
    (w:ℂ)*Complex.I*halfFt f w = - f 0 - halfFt f' w := by
  have hzero : Tendsto (f * wave w) (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
    have hh := (hf 0).continuousAt.mul (wave_cont w).continuousAt
    have ht := hh.continuousWithinAt (s:=Ioi 0)
    simpa [ContinuousWithinAt,wave] using ht
  have hinfty : Tendsto (f * wave w) atTop (𝓝 0) := wave_tendsto_zero ht w
  have h1 : IntegrableOn (f * fun x => (w:ℂ)*Complex.I*wave w x) (Ioi 0) := by
    have hh := (wave_int hi w).const_mul ((w:ℂ)*Complex.I)
    simpa [IntegrableOn,Pi.mul_def,mul_assoc,mul_left_comm,mul_comm] using hh
  have h2 : IntegrableOn (f' * wave w) (Ioi 0) := wave_int hi' w
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x _ => hf x) (fun x _ => wave_deriv w x) h1 h2 hzero hinfty
  change (∫ x in Ioi (0:ℝ), f x*((w:ℂ)*Complex.I*wave w x)) =
    0-f 0 - ∫ x in Ioi (0:ℝ), f' x*wave w x at h
  simp only [zero_sub] at h
  unfold halfFt
  rw [← integral_const_mul]
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem halfFt_norm_le {f : ℝ → ℂ} (w : ℝ) :
    ‖halfFt f w‖ ≤ ∫ x in Ioi (0:ℝ), ‖f x‖ := by
  unfold halfFt
  simpa [norm_mul,wave_norm] using (norm_integral_le_integral_norm (f:=fun x => f x * wave w x)
    (μ:=volume.restrict (Ioi (0:ℝ))))

theorem cubic_halfFt {f0 f1 f2 f3 : ℝ → ℂ}
    (h01 : ∀ x, HasDerivAt f0 (f1 x) x)
    (h12 : ∀ x, HasDerivAt f1 (f2 x) x)
    (h23 : ∀ x, HasDerivAt f2 (f3 x) x)
    (hi0 : IntegrableOn f0 (Ioi 0)) (hi1 : IntegrableOn f1 (Ioi 0))
    (hi2 : IntegrableOn f2 (Ioi 0)) (hi3 : IntegrableOn f3 (Ioi 0))
    (ht0 : Tendsto f0 atTop (𝓝 0)) (ht1 : Tendsto f1 atTop (𝓝 0))
    (ht2 : Tendsto f2 atTop (𝓝 0)) (hz0 : f0 0=0) (hz1 : f1 0=0)
    (w : ℝ) (hw : w≠0) :
    ‖halfFt f0 w‖ ≤ (‖f2 0‖ + ∫ x in Ioi (0:ℝ), ‖f3 x‖) / |w|^3 := by
  have h0 := halfFt_ibp h01 hi0 hi1 ht0 w
  have h1 := halfFt_ibp h12 hi1 hi2 ht1 w
  have h2 := halfFt_ibp h23 hi2 hi3 ht2 w
  rw [hz0,neg_zero,zero_sub] at h0
  rw [hz1,neg_zero,zero_sub] at h1
  have hh : ((w:ℂ)*Complex.I)^3 * halfFt f0 w = -f2 0-halfFt f3 w := by
    calc
      _ = ((w:ℂ)*Complex.I)^2 * (((w:ℂ)*Complex.I)*halfFt f0 w) := by ring
      _ = -(((w:ℂ)*Complex.I) * (((w:ℂ)*Complex.I) * halfFt f1 w)) := by rw [h0]; ring
      _ = ((w:ℂ)*Complex.I)*halfFt f2 w := by rw [h1]; ring
      _ = _ := h2
  have hn := congrArg norm hh
  simp only [norm_mul,norm_pow,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs] at hn
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr hw) _)).mpr
  rw [mul_comm,hn]
  calc
    _ ≤ ‖-f2 0‖+‖-halfFt f3 w‖ := by simpa [sub_eq_add_neg] using norm_add_le (-f2 0) (-halfFt f3 w)
    _ ≤ _ := by simp only [norm_neg]; exact add_le_add_right (halfFt_norm_le (f:=f3) w) _

#print axioms cubic_halfFt
end Kourovka.Analytic
