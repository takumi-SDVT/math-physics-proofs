import InfiniteSieveConstants
import Tool2PointMonotone
import MinorDecayUniform

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MinorEnvelope ReducedDenominator Kourovka.Analytic
set_option maxHeartbeats 700000

def cMin : ℝ := 0.01*0.12/969
def cS : ℝ := 0.12/969
def XinfS : ℝ := cS*Ninf
def Rinf0 : ℝ := R1inf Ninf

lemma cMin_pos : 0<cMin := by norm_num [cMin]
lemma cMin_log_lower : -14≤log cMin := by
  have h := log_small_const.2.2.2
  unfold cMin
  rw [show (0.01*0.12/969:ℝ)=(969/(0.01*0.12))⁻¹ by norm_num,log_inv]
  linarith

lemma small_row_scale {N : ℝ} (hN : 0<N) (i : Fin 3) : cS*N≤r12X N (sRow i) := by
  fin_cases i <;> norm_num [cS,r12X,sRow,r12Weights,r12bCoeffs] <;> linarith

lemma scaled_rpow_uniform {c a b N X : ℝ} (hc : cMin≤c)
    (ha : 1/6≤a) (hb : 0≤b) (hb' : b≤1.5)
    (hN : Ninf≤N) (hX : c*N≤X) :
    R1inf N*(X^(-a)*log X^b) ≤ Rinf0*((c*Ninf)^(-a)*log (c*Ninf)^b) := by
  have hNp : 0<N := Ninf_pos.trans_le hN
  have hc0 := cMin_pos.trans_le hc
  have hC := cMin_log_lower.trans (log_le_log cMin_pos hc)
  have hL := log_Ninf_ge.trans (log_le_log Ninf_pos hN)
  apply le_trans (mul_le_mul_of_nonneg_left
    (xPower_decay (mul_pos hc0 hNp) (by rw [log_mul hc0.ne' hNp.ne']; linarith) hX ha hb hb') (by unfold R1inf; positivity))
  have hh := R1_power_log_antitone hC ha hb hb' log_Ninf_ge hL (log_le_log Ninf_pos hN)
  unfold R1inf Rinf0
  have he (y : ℝ) (hy : 0<y) :
      (log y)^(3.5:ℝ)*((c*y)^(-a)*log (c*y)^b) =
      (log y)^(3.5:ℝ)*exp (-a*(log y+log c))*(log y+log c)^b := by
    rw [rpow_def_of_pos (mul_pos hc0 hy),log_mul hc0.ne' hy.ne']
    ring_nf
  change (log N)^(3.5:ℝ)*((c*N)^(-a)*log (c*N)^b)≤(log Ninf)^(3.5:ℝ)*((c*Ninf)^(-a)*log (c*Ninf)^b)
  rw [he N hNp, he Ninf Ninf_pos]
  exact hh

lemma Rinf0_pos : 0<Rinf0 := by unfold Rinf0 R1inf; exact rpow_pos_of_pos (by linarith [log_Ninf_ge]) _
lemma R1inf_mono {N : ℝ} (hN : Ninf≤N) : Rinf0≤R1inf N :=
  rpow_le_rpow (by linarith [log_Ninf_ge]) (log_le_log Ninf_pos hN) (by norm_num)

/-- All additive x terms on v≥.01: use max(r,R0) rather than r alone. -/
lemma uniform_additive_component {c a b N X r : ℝ} (hc : cMin≤c)
    (ha : 1/6≤a) (hb : 0≤b) (hb' : b≤1.5)
    (hN : Ninf≤N) (hX : c*N≤X) (hr : 300000≤r) (hr1 : r≤R1inf N) :
    X^(-a)*log X^b≤
      (Rinf0*((c*Ninf)^(-a)*log (c*Ninf)^b))/max r Rinf0 := by
  have hn := Ninf_pos.trans_le hN
  have hc0 := cMin_pos.trans_le hc
  have hX0 := (mul_pos hc0 hn).trans_le hX
  have hC := cMin_log_lower.trans (log_le_log cMin_pos hc)
  have hL := log_Ninf_ge.trans (log_le_log Ninf_pos hN)
  have hlog : 0≤log X := by
    have h := log_le_log (mul_pos hc0 hn) hX
    rw [log_mul hc0.ne' hn.ne'] at h
    linarith
  have hmax : max r Rinf0≤R1inf N := max_le hr1 (R1inf_mono hN)
  have h := scaled_rpow_uniform hc ha hb hb' hN hX
  apply (le_div_iff₀ (lt_of_lt_of_le Rinf0_pos (le_max_right _ _))).2
  exact (mul_le_mul_of_nonneg_left hmax (by positivity : 0≤X^(-a)*log X^b)).trans_eq (by rw [mul_comm]) |>.trans h

#print axioms scaled_rpow_uniform
#print axioms uniform_additive_component
end Kourovka.Analytic.Tool2
