import Tool2PointMonotone
import MinorEnvelopeCalculus
import MinorEnvelopeDecay
import MinorCapJoin

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MinorEnvelope
set_option maxHeartbeats 700000

/-- Standard Rosser--Schoenfeld totient bound, available in the pinned
TG Prelim.div_totient_lt plus its MertProd.exp_gamma_le. Explicit input
until the joint build is run. -/
def TotientInput : Prop :=
  ∀ (q : ℕ) (t : ℝ), 0<q → 300≤t → 2*(q:ℝ)≤t →
    zRat q≤MinorEnvelope.Z t

lemma R_uncapped_le {x t : ℝ} (hx : 0<x) (ht : 300≤t) (htx : t≤x^(1/3:ℝ)/3) :
    R x t≤MinorEnvelope.Ru t := by
  have htp : 0<t := by linarith
  have hbase : (27/2.004:ℝ)≤9*x^(1/3:ℝ)/(2.004*t) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [htx]
  have hlog := log_le_log (by norm_num : (0:ℝ)<27/2.004) hbase
  have hlog0 : 0<log (27/2.004:ℝ) := log_pos (by norm_num)
  have hlu : 0≤log (4*t) := log_nonneg (by linarith)
  have h := div_le_div_of_nonneg_left hlu (by positivity : 0<2*log (27/2.004:ℝ))
    (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ)≤2))
  unfold R MinorEnvelope.Ru
  have hp : 0<1+log (4*t)/(2*log (9*x^(1/3:ℝ)/(2.004*t))) := by
    have hd : 0<2*log (9*x^(1/3:ℝ)/(2.004*t)) := by linarith
    linarith [div_nonneg hlu hd.le]
  linarith [log_le_log hp (by linarith : 1+log (4*t)/(2*log (9*x^(1/3:ℝ)/(2.004*t)))≤1+log (4*t)/(2*log (27/2.004:ℝ)))]

lemma pointLow_Rz_le {x t z z' U : ℝ} (hx : 0<x) (ht : 300≤t)
    (htx : t≤x^(1/3:ℝ)/3) (hz : 0≤z) (hzz : z≤z') (hR : R x t≤U) :
    pointLow x t z≤((U*log t+0.8764)*√z'+2.526)/√t+
      2*Lz t z'/t+3.8*x^(-(1/6):ℝ) := by
  have ht2 : 2≤t := by linarith
  have hlog : 0≤log t := log_nonneg (by linarith)
  have hh := pointLow_z_mono hx ht2 htx hzz
  have h1 : (R x t*log t+0.8764)*√z'≤(U*log t+0.8764)*√z' :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hR hlog]) (sqrt_nonneg _)
  apply hh.trans
  unfold pointLow
  gcongr

/-- Actual uncapped pointwise estimate from the fixed theorem and totient
bound, for t≥300. No assumptions about approximation frozen across v. -/
theorem actual_uncapped_pointwise (pp : PointwiseInput) (tz : TotientInput)
    {θ x : ℝ} (hx : x0≤x) {r : ℚ} (hr : close θ x r) (hq : (r.den:ℝ)≤x^(1/3:ℝ)/6)
    (ht : 300≤t θ x r) :
    ‖A18.S 1 eta2Local x θ‖/x≤
      MinorEnvelope.A (t θ x r)/√(t θ x r)+MinorEnvelope.B (t θ x r)/(t θ x r)+3.8*x^(-(1/6):ℝ) := by
  have hxp : 0<x := by unfold x0 at hx; linarith
  have htx := small_t_bound hx hr hq
  have hZ := tz r.den (t θ x r) r.den_pos ht (le_max_left _ _)
  have hz : 0≤zRat r.den := by unfold zRat; positivity
  have hR := R_uncapped_le hxp ht htx
  exact (actual_pointwise_low pp hx hr hq).trans (pointLow_Rz_le hxp ht htx hz hZ hR)

theorem actual_uncapped_at_lower (pp : PointwiseInput) (tz : TotientInput)
    {θ x u : ℝ} (hx : x0≤x) {r : ℚ} (hr : close θ x r) (hq : (r.den:ℝ)≤x^(1/3:ℝ)/6)
    (hu : 300≤u) (hut : u≤t θ x r) :
    ‖A18.S 1 eta2Local x θ‖/x≤
      MinorEnvelope.A u/√u+MinorEnvelope.B u/u+3.8*x^(-(1/6):ℝ) := by
  have hh := actual_uncapped_pointwise pp tz hx hr hq (hu.trans hut)
  have ha := MinorEnvelope.uncapped_A_sqrt_decay hu hut
  have hb := MinorEnvelope.uncapped_B_linear_decay hu hut
  have hp : 0<u := by linarith
  have ht : 0<t θ x r := hp.trans_le hut
  have hpow : (u/t θ x r)^(0.2:ℝ)≤1 :=
    rpow_le_one (by positivity) ((div_le_one ht).2 hut) (by norm_num)
  have hA : 0≤MinorEnvelope.A u/√u := div_nonneg (((MinorEnvelope.minorEnvelopeCalculus.1 u hu).2.2.1).le) (sqrt_nonneg _)
  have hB : 0≤MinorEnvelope.B u/u := div_nonneg (((MinorEnvelope.minorEnvelopeCalculus.1 u hu).2.2.2).le) hp.le
  linarith [ha.trans (mul_le_of_le_one_right hA hpow),hb.trans (mul_le_of_le_one_right hB hpow)]

#print axioms actual_uncapped_pointwise
#print axioms actual_uncapped_at_lower
end Kourovka.Analytic.Tool2
