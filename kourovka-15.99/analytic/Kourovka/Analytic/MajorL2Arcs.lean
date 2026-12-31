import Kourovka.Analytic.MajorL2TailJoin
import Kourovka.Analytic.MajorCertJoin
import Kourovka.Analytic.MajorCertBounds

noncomputable section
namespace Kourovka.Analytic
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open MeasureTheory Set ReducedDenominator MajorDenominators MajorCert

def arcL2 (F : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ Q∈denoms, ∑ A∈reducedNumerators Q, ∫ y in Icc (-30:ℝ) 30, ‖F A Q y‖^2

def arcBMain (c : ℕ) (A Q : ℕ) (y : ℝ) : ℂ :=
  localCoeff 12 c A Q * A18.hat (0.25*y)/(L1:ℂ)

theorem arcBMain_cont (c A Q : ℕ) : Continuous (arcBMain c A Q) := by
  unfold arcBMain
  exact (continuous_const.mul (A18.hat_cont.comp (continuous_const.mul continuous_id))).div_const _

theorem arcBMain_sq (c A Q : ℕ) (y : ℝ) :
    ‖arcBMain c A Q y‖^2 = ‖localCoeff 12 c A Q‖^2 * normHatB (0.25*y)^2 := by
  unfold arcBMain normHatB A18.hat
  simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos L1_pos]
  ring

theorem arcBMain_integral (c A Q : ℕ) :
    (∫ y in Icc (-30:ℝ) 30, ‖arcBMain c A Q y‖^2) =
      ‖localCoeff 12 c A Q‖^2 * (∫ y in Icc (-30:ℝ) 30, normHatB (0.25*y)^2) := by
  simp_rw [arcBMain_sq]
  rw [integral_const_mul]

theorem arcBMain_norm_sum (c : ℕ) :
    arcL2 (arcBMain c) =
      (∑ Q∈denoms, (Q.totient:ℝ) * (cj Q c 12:ℝ)^2) *
        (∫ y in Icc (-30:ℝ) 30,normHatB (0.25*y)^2) := by
  unfold arcL2
  simp_rw [arcBMain_integral]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro Q hQ
  have hq := (mem_denoms.mp hQ).1
  rw [← reducedNumerators_card Q]
  have he : ∀ A∈reducedNumerators Q, ‖localCoeff 12 c A Q‖^2 =
      (cj Q c 12:ℝ)^2 := by
    intro A hA
    rw [actual_coeff_norm_cj (by decide) hq (mem_reducedNumerators.mp hA).2]
  rw [← Finset.sum_mul]
  congr 1
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl he

theorem arcBMain_lower (c : ℕ) (hc : 0<c) :
    (4/(c:ℝ))*(∑ Q∈denoms,(Q.totient:ℝ)*(cj Q c 12:ℝ)^2)*(1-3e-8)
      ≤ (L1^2/((c:ℝ)*A17.B2))*arcL2 (arcBMain c) := by
  have hp : 0<(c:ℝ) := by exact_mod_cast hc
  have hb : 0<A17.B2 := by linarith [B2_lower]
  have hs : 0 ≤ ∑ Q∈denoms,(Q.totient:ℝ)*(cj Q c 12:ℝ)^2 :=
    Finset.sum_nonneg fun Q hQ => by positivity
  rw [arcBMain_norm_sum]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B_square_scaled_lower.le hs)
      (show 0≤L1^2/((c:ℝ)*A17.B2) from by positivity)
  convert hh using 1
  field_simp [L1_pos.ne',hp.ne',hb.ne']
  <;> ring

theorem arc_count_actual : (∑ Q∈denoms,((reducedNumerators Q).card:ℝ))=11566560 := by
  simp_rw [reducedNumerators_card]
  exact_mod_cast denoms_totient_sum

theorem arcL2_error_le {F : ℕ → ℕ → ℝ → ℂ} {e : ℝ} (he : 0≤e)
    (hc : ∀ Q∈denoms,∀ A∈reducedNumerators Q, Continuous (F A Q))
    (hb : ∀ Q∈denoms,∀ A∈reducedNumerators Q,∀ y∈Icc (-30:ℝ) 30, ‖F A Q y‖≤e) :
    arcL2 F ≤ 60*11566560*e^2 := by
  unfold arcL2
  have h : ∀ Q∈denoms,∀ A∈reducedNumerators Q,
      (∫ y in Icc (-30:ℝ) 30, ‖F A Q y‖^2) ≤ 60*e^2 := by
    intro Q hQ A hA
    have hi := ((hc Q hQ A hA).norm.pow 2).integrableOn_Icc (μ:=volume) (a:=(-30:ℝ)) (b:=30)
    have h' := setIntegral_mono_on hi
      (integrableOn_const (μ:=volume) isCompact_Icc.measure_lt_top.ne)
      measurableSet_Icc (fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hb Q hQ A hA y hy) 2)
    norm_num [Real.volume_real_Icc] at h' ⊢
    exact h'
  calc
    _ ≤ ∑ Q∈denoms,∑ _A∈reducedNumerators Q, 60*e^2 :=
      Finset.sum_le_sum fun Q hQ => Finset.sum_le_sum fun A hA => h Q hQ A hA
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [← Finset.sum_mul,arc_count_actual]
      ring

theorem arc_pointwise_young (z u : ℂ) {t : ℝ} (ht : 0<t) :
    ‖z+u‖^2 ≤ (1+t)*‖z‖^2 + (1+1/t)*‖u‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (z+u)) (norm_add_le z u) 2
  apply h.trans
  apply (mul_le_mul_iff_right₀ ht).mp
  have hpos := sq_nonneg (t*‖z‖-‖u‖)
  field_simp
  nlinarith

theorem arc_young {F M : ℕ→ℕ→ℝ→ℂ} {t : ℝ} (ht : 0<t)
    (hF : ∀ Q∈denoms,∀ A∈reducedNumerators Q, Continuous (F A Q))
    (hM : ∀ Q∈denoms,∀ A∈reducedNumerators Q, Continuous (M A Q)) :
    arcL2 M ≤ (1+t)*arcL2 F +(1+1/t)*arcL2 (fun A Q y => F A Q y-M A Q y) := by
  unfold arcL2
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Q hQ
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A hA
  rw [← integral_const_mul,← integral_const_mul]
  have hiF := (((hF Q hQ A hA).norm.pow 2).const_mul (1+t)).integrableOn_Icc (μ:=volume) (a:=(-30:ℝ)) (b:=30)
  have hiD := ((((hF Q hQ A hA).sub (hM Q hQ A hA)).norm.pow 2).const_mul (1+1/t)).integrableOn_Icc (μ:=volume) (a:=(-30:ℝ)) (b:=30)
  change IntegrableOn (fun x : ℝ => (1+t)*‖F A Q x‖^2) (Icc (-30:ℝ) 30) at hiF
  change IntegrableOn (fun x : ℝ => (1+1/t)*‖F A Q x-M A Q x‖^2) (Icc (-30:ℝ) 30) at hiD
  rw [← integral_add hiF hiD]
  apply setIntegral_mono_on ((hM Q hQ A hA).norm.pow 2).integrableOn_Icc (hiF.add hiD) measurableSet_Icc
  intro y hy
  have h := arc_pointwise_young (F A Q y) (M A Q y-F A Q y) ht
  rw [show F A Q y + (M A Q y-F A Q y) = M A Q y by ring,norm_sub_rev] at h
  exact h

theorem arc_error_scaled {c : ℕ} (hc : 0<c) {e : ℝ} (he : 0≤e)
    {F : ℕ→ℕ→ℝ→ℂ}
    (hf : ∀ Q∈denoms,∀ A∈reducedNumerators Q, Continuous (F A Q))
    (hb : ∀ Q∈denoms,∀ A∈reducedNumerators Q,∀ y∈Icc (-30:ℝ) 30,‖F A Q y-arcBMain c A Q y‖≤e) :
    (L1^2/((c:ℝ)*A17.B2))*arcL2 (fun A Q y=>F A Q y-arcBMain c A Q y) ≤
      e^2*1.571*(60/(c:ℝ))*11566560/0.6646 := by
  have hp : 0<(c:ℝ) := by exact_mod_cast hc
  have hb2 : 0<A17.B2 := by linarith [B2_lower]
  have h := arcL2_error_le he (fun Q hQ A hA => (hf Q hQ A hA).sub (arcBMain_cont c A Q)) hb
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0≤L1^2/((c:ℝ)*A17.B2))).trans
  have hh : L1^2/A17.B2 ≤ 1.571/0.6646 :=
    (div_le_div_of_nonneg_right L1sq_upper hb2.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) B2_lower.le)
  convert mul_le_mul_of_nonneg_left hh (show 0≤e^2*(60/(c:ℝ))*11566560 by positivity) using 1 <;> ring

-- Use rational Young parameters instead of invoking an abstract L² norm theorem.
theorem arc_major_delta3 (F : ℕ→ℕ→ℝ→ℂ)
    (hf : ∀ Q∈denoms,∀ A∈reducedNumerators Q,Continuous (F A Q))
    (hb : ∀ Q∈denoms,∀ A∈reducedNumerators Q,∀ y∈Icc (-30:ℝ) 30,‖F A Q y-arcBMain 38 A Q y‖≤0.00000250) :
    6.6 < (L1^2/(38*A17.B2))*arcL2 F := by
  let s := L1^2/(38*A17.B2)
  have hs : 0≤s := by unfold s; exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (by linarith [B2_lower]))
  have hm := arcBMain_lower 38 (by decide)
  have hD := MajorCert.delta3_main_gt
  have hDr : (6.6916:ℝ)<(4/38)*(∑ Q∈denoms,(Q.totient:ℝ)*(cj Q 38 12:ℝ)^2) := by
    have hDr' : ((66916/10000:ℚ):ℝ)<(delta3Main:ℝ) := Rat.cast_lt.mpr hD
    unfold delta3Main delta3Term C2 M2 at hDr'
    push_cast at hDr'
    norm_num at hDr' ⊢
    exact hDr' 
  have hm' := (mul_lt_mul_of_pos_right hDr (by norm_num : (0:ℝ)<1-3e-8)).trans_le hm
  have he := arc_error_scaled (c:=38) (by decide) (e:=0.00000250) (by norm_num) hf hb
  have hh := mul_le_mul_of_nonneg_left (arc_young (F:=F) (M:=arcBMain 38)
    (t:=0.0064) (by norm_num) hf (fun Q _ A _ => arcBMain_cont 38 A Q)) hs
  change (6.6916:ℝ)*(1-3e-8) < s*arcL2 (arcBMain 38) at hm'
  change s*arcL2 (fun A Q y=>F A Q y-arcBMain 38 A Q y) ≤ _ at he
  change 6.6 < s*arcL2 F
  linarith only [hm', he, show s*arcL2 (arcBMain 38) ≤ (1+0.0064)*(s*arcL2 F) +
      (1+1/0.0064)*(s*arcL2 (fun A Q y=>F A Q y-arcBMain 38 A Q y)) by
      convert hh using 1 <;> ring]

theorem arc_major_delta4 (F : ℕ→ℕ→ℝ→ℂ)
    (hf : ∀ Q∈denoms,∀ A∈reducedNumerators Q,Continuous (F A Q))
    (hb : ∀ Q∈denoms,∀ A∈reducedNumerators Q,∀ y∈Icc (-30:ℝ) 30,‖F A Q y-arcBMain 136 A Q y‖≤0.00000340) :
    6.2 < (L1^2/(136*A17.B2))*arcL2 F := by
  let s := L1^2/(136*A17.B2)
  have hs : 0≤s := by unfold s; exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (by linarith [B2_lower]))
  have hm := arcBMain_lower 136 (by decide)
  have hD := MajorCert.delta4_main_gt
  have hDr : (6.3155:ℝ)<(4/136)*(∑ Q∈denoms,(Q.totient:ℝ)*(cj Q 136 12:ℝ)^2) := by
    have hDr' : ((63155/10000:ℚ):ℝ)<(delta4Main:ℝ) := Rat.cast_lt.mpr hD
    unfold delta4Main delta4Term C3 M3 at hDr'
    push_cast at hDr'
    norm_num at hDr' ⊢
    exact hDr' 
  have hm' := (mul_lt_mul_of_pos_right hDr (by norm_num : (0:ℝ)<1-3e-8)).trans_le hm
  have he := arc_error_scaled (c:=136) (by decide) (e:=0.00000340) (by norm_num) hf hb
  have hh := mul_le_mul_of_nonneg_left (arc_young (F:=F) (M:=arcBMain 136)
    (t:=0.00475) (by norm_num) hf (fun Q _ A _ => arcBMain_cont 136 A Q)) hs
  change (6.3155:ℝ)*(1-3e-8) < s*arcL2 (arcBMain 136) at hm'
  change s*arcL2 (fun A Q y=>F A Q y-arcBMain 136 A Q y) ≤ _ at he
  change 6.2 < s*arcL2 F
  linarith only [hm', he, show s*arcL2 (arcBMain 136) ≤ (1+0.00475)*(s*arcL2 F) +
      (1+1/0.00475)*(s*arcL2 (fun A Q y=>F A Q y-arcBMain 136 A Q y)) by
      convert hh using 1 <;> ring]

#print axioms arc_major_delta3
#print axioms arc_major_delta4
end Kourovka.Analytic
