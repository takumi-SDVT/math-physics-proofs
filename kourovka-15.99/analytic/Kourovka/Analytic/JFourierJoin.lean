import Kourovka.Analytic.JWeightJoin
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set FourierTransform
open scoped Convolution
open Cert

theorem Jconv_cast (f g : ℝ → ℝ) :
    (fun t => (conv f g t : ℂ)) =
      (fun t => (f t:ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t => (g t:ℂ)) := by
  funext x
  unfold Cert.conv MeasureTheory.convolution
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  rfl

theorem Jconv_int {f g : ℝ → ℝ} (hf : Integrable (fun t => (f t:ℂ)))
    (hg : Integrable (fun t => (g t:ℂ))) : Integrable (fun t => (conv f g t:ℂ)) := by
  rw [Jconv_cast]
  exact hf.integrable_convolution _ hg

theorem Jconv_ft {f g : ℝ → ℝ} (hf : Integrable (fun t => (f t:ℂ)))
    (hg : Integrable (fun t => (g t:ℂ))) (y : ℝ) :
    𝓕 (fun t => (conv f g t:ℂ)) (-y) =
      𝓕 (fun t => (f t:ℂ)) (-y) * 𝓕 (fun t => (g t:ℂ)) (-y) := by
  rw [Jconv_cast]
  exact Real.fourier_mul_convolution_eq hf hg _

theorem Jdensity_int {f : ℝ → ℝ} (hf : Integrable (fun t => (f t:ℂ)))
    {w : ℝ} (hw : 0<w) : Integrable (fun t => (density f w t:ℂ)) := by
  simpa only [density, Complex.ofReal_div,Complex.ofReal_mul] using
    ((hf.comp_div hw.ne').div_const ((w:ℂ)*(L:ℂ)))

theorem Jdensity_ft (f : ℝ → ℝ) {w : ℝ} (hw : 0<w) (y : ℝ) :
    𝓕 (fun t => (density f w t:ℂ)) (-y) =
      𝓕 (fun t => (f t:ℂ)) (-(w*y))/(L:ℂ) := by
  rw [A18.ft,A18.ft]
  simp only [density,Complex.ofReal_div,Complex.ofReal_mul]
  have he : (fun x : ℝ => (f (x/w):ℂ)/((w:ℂ)*(L:ℂ)) * A17Local.e (x*y)) =
      fun x => ((f (x/w):ℂ)* A17Local.e ((x/w)*(w*y)))/((w:ℂ)*(L:ℂ)) := by
    funext x
    rw [show x/w*(w*y)=x*y by field_simp]
    ring
  rw [he,integral_div,Measure.integral_comp_div (fun x : ℝ => (f x:ℂ) * A17Local.e (x*(w*y))) w,abs_of_pos hw,Complex.real_smul]
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast Lpos.ne'
  have hW : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  ring

def Jfunc : ℝ → ℝ :=
    conv (density s (12/100)) (conv (density s (7/100))
      (conv (density b (25/100)) (conv (density b (25/100)) (density s (7/100)))))

theorem Jfunc_eq : Jfunc 1 = Cert.J := rfl

theorem Jfunc_cont : Continuous Jfunc := by
  unfold Jfunc
  exact ((sn.dens (by norm_num)).convN ((sn.dens (by norm_num)).convN
    ((bn.dens (by norm_num)).convN ((bn.dens (by norm_num)).convN
    (sn.dens (by norm_num)))))).cont

theorem Jb_int : Integrable (fun t => (Cert.b t:ℂ)) := by
  simp_rw [J_b_eq]
  exact A18.bi

theorem Js_int : Integrable (fun t => (Cert.s t:ℂ)) := by
  simp_rw [J_s_eq]
  exact actual_s_integrable

theorem Jfunc_int : Integrable (fun t => (Jfunc t:ℂ)) := by
  unfold Jfunc
  exact Jconv_int (Jdensity_int Js_int (by norm_num))
    (Jconv_int (Jdensity_int Js_int (by norm_num))
      (Jconv_int (Jdensity_int Jb_int (by norm_num))
        (Jconv_int (Jdensity_int Jb_int (by norm_num))
          (Jdensity_int Js_int (by norm_num)))))

def JhatB (y : ℝ) : ℂ := 𝓕 (fun t => (A17.b t:ℂ)) (-y)/(L1:ℂ)
def JhatS (y : ℝ) : ℂ := 𝓕 (fun t => (A18.s t:ℂ)) (-y)/(L1:ℂ)
def Jproduct (y : ℝ) : ℂ :=
    JhatS (0.12*y)*JhatS (0.07*y)*JhatB (0.25*y)*JhatB (0.25*y)*JhatS (0.07*y)

theorem Jfunc_ft (y : ℝ) : 𝓕 (fun t => (Jfunc t:ℂ)) (-y) = Jproduct y := by
  have hs12 := Jdensity_int Js_int (by norm_num : 0 < (12/100:ℝ))
  have hs7 := Jdensity_int Js_int (by norm_num : 0 < (7/100:ℝ))
  have hb25 := Jdensity_int Jb_int (by norm_num : 0 < (25/100:ℝ))
  unfold Jfunc
  rw [Jconv_ft hs12 (Jconv_int hs7 (Jconv_int hb25 (Jconv_int hb25 hs7))),
      Jconv_ft hs7 (Jconv_int hb25 (Jconv_int hb25 hs7)),
      Jconv_ft hb25 (Jconv_int hb25 hs7), Jconv_ft hb25 hs7]
  simp_rw [Jdensity_ft _ (by norm_num : 0<(12/100:ℝ)),
      Jdensity_ft _ (by norm_num : 0<(7/100:ℝ)),
      Jdensity_ft _ (by norm_num : 0<(25/100:ℝ)),J_b_eq,J_s_eq,J_L_eq]
  unfold Jproduct JhatS JhatB
  norm_num
  ring

theorem Jproduct_norm (y : ℝ) : ‖Jproduct y‖ = productHat y := by
  unfold Jproduct JhatB JhatS productHat normHatB normHatS
  simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos L1_pos]

theorem Jproduct_int : Integrable Jproduct := by
  have hfc : Continuous (𝓕 (fun t => (Jfunc t:ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ Jfunc_int
  have hc : Continuous Jproduct := by
    rw [show Jproduct = (fun y => 𝓕 (fun t => (Jfunc t:ℂ)) (-y)) by
      funext y; exact (Jfunc_ft y).symm]
    exact hfc.comp continuous_neg
  apply Integrable.mono' productHat_integrable_and_bound.1 hc.aestronglyMeasurable
  filter_upwards with y
  rw [Jproduct_norm]

theorem J_inversion :
    (Cert.J:ℂ) = ∫ y : ℝ, A17Local.e (-y) * Jproduct y := by
  have he : 𝓕⁻ (fun t => (Jfunc t:ℂ)) = Jproduct := by
    funext y
    rw [Real.fourierInv_eq_fourier_neg,Jfunc_ft]
  have hc : Continuous (fun t => (Jfunc t:ℂ)) := Complex.continuous_ofReal.comp Jfunc_cont
  have hfi : Integrable (𝓕 (fun t => (Jfunc t:ℂ))) := by
    apply (Jproduct_int.comp_neg).congr
    filter_upwards with y
    rw [← Jfunc_ft,neg_neg]
  have h := congrFun (hc.fourier_fourierInv_eq Jfunc_int hfi) (1:ℝ)
  rw [he,Jfunc_eq] at h
  rw [← h,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,A17Local.e]
  congr 2
  push_cast
  ring

#print axioms J_inversion
end Kourovka.Analytic
