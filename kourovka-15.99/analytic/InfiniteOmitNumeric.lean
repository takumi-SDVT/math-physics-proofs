import InfiniteOmission
import InfiniteSieveConstants
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Kourovka.Analytic
open Real Set
set_option maxHeartbeats 700000

lemma log_e33_le : log 1e33≤80 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<1e33)).2
  rw [show (80:ℝ)=(80:ℕ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (1e33:ℝ)≤2.718^80).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 80)

lemma omitRatio_antitone : AntitoneOn (fun x : ℝ => (log x+2)*x^(-1/2:ℝ)) (Ici 1) := by
  have hd (x : ℝ) (hx : 1≤x) :
      HasDerivAt (fun x : ℝ => (log x+2)*x^(-1/2:ℝ))
        ((x⁻¹)*x^(-1/2:ℝ)+(log x+2)*((-1/2:ℝ)*x^((-1/2:ℝ)-1))) x := by
    have hp : 0<x := by linarith
    convert ((hasDerivAt_log hp.ne').add_const 2).mul
      ((hasDerivAt_id' x).rpow_const (p:=(-1/2:ℝ)) (Or.inl hp.ne')) using 1 <;> simp
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have h1 : 1≤x := interior_subset hx
    have hp : 0<x := by linarith
    rw [(hd x h1).deriv, rpow_sub_one hp.ne']
    have he : x⁻¹*x^(-1/2:ℝ)+(log x+2)*((-1/2:ℝ)*(x^(-1/2:ℝ)/x)) =
        -(log x)*(x^(-1/2:ℝ)/x)/2 := by ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg h1)) (by positivity)) (by norm_num)

lemma omitRatio_small {X : ℝ} (hx : 1e33≤X) :
    (log X+2)/sqrt X≤3e-15 := by
  have hX : 0<X := by linarith
  have hh := omitRatio_antitone (by norm_num : (1e33:ℝ)∈Ici 1)
    (by change (1:ℝ)≤X; linarith : X∈Ici 1) hx
  have he (x : ℝ) (hp : 0<x) : (log x+2)*x^(-1/2:ℝ)=(log x+2)/sqrt x := by
    rw [show (-1/2:ℝ)=-(1/2:ℝ) by ring, rpow_neg hp.le, ←sqrt_eq_rpow, div_eq_mul_inv]
  change (log X+2)*X^(-1/2:ℝ)≤(log (1e33:ℝ)+2)*(1e33:ℝ)^(-1/2:ℝ) at hh
  rw [he X hX,he 1e33 (by norm_num)] at hh
  have hs : 3e16≤sqrt (1e33:ℝ) := le_sqrt_of_sq_le (by norm_num)
  apply hh.trans
  apply (div_le_iff₀ (sqrt_pos.2 (by norm_num : (0:ℝ)<1e33))).2
  linarith [log_e33_le]

lemma bScale_infinite {N : ℝ} (hN : Ninf≤N) (j : Fin 2) : 1e33≤r12X N (bRow j) := by
  exact (by norm_num [Ninf] : (1e33:ℝ)≤Ninf/1000).trans
    ((div_le_div_of_nonneg_right hN (by norm_num)).trans (bScale_lower (Ninf_pos.trans_le hN) j))

theorem omitted_square_small (hnp : A22.NonprimeCumulative) {X : ℝ} (hx : 1e33≤X) :
    (∑' n,‖omittedCoeff X n‖^2)≤1e-13*X := by
  have hp : 0<X := by linarith
  have h1 : 1≤X := by linarith
  have hl : 0≤log X := log_nonneg h1
  have hs := omitted_square_sum hnp h1
  have hxlog : log X≤X := by linarith [log_le_sub_one_of_pos hp]
  have hsq : log X^2/X^2≤1 := (div_le_iff₀ (sq_pos_of_pos hp)).2 (by nlinarith)
  have hbound : (log X+2)*(1.4262*10*sqrt X)+sqrt X*(log X^2/X^2)≤
      15*(log X+2)*sqrt X := by
    have hh := mul_le_mul_of_nonneg_left hsq (sqrt_nonneg X)
    nlinarith only [hh,mul_nonneg hl (sqrt_nonneg X),sqrt_nonneg X]
  have hratio := (div_le_iff₀ (sqrt_pos.2 hp)).mp (omitRatio_small hx)
  have hh := mul_le_mul_of_nonneg_right hratio (sqrt_nonneg X)
  rw [mul_assoc,←sq,sq_sqrt hp.le] at hh
  exact hs.trans (hbound.trans (by nlinarith only [hh,hp.le]))

#print axioms omitted_square_small
end Kourovka.Analytic
