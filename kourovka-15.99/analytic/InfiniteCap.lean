import InfinitePointwise
import InfiniteSieveConstants

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MinorEnvelope ReducedDenominator Kourovka.Analytic
set_option maxHeartbeats 700000

def capInf (r : ℝ) : ℝ :=
  capCore (baseC (log Ninf)) (min r (R1inf Ninf))
def ACapInf (r : ℝ) : ℝ := (capInf r*log r+0.8764)*√(Z r)+2.526

lemma capC_mono {C D r : ℝ} (hr : 300000≤r) (hd : 6≤C-log r) (hCD : C≤D) :
    capCore D r≤capCore C r := by
  have hlog : 0≤log (40*r) := log_nonneg (by linarith)
  have h1 : 0<2*(C-log r) := by linarith
  have hq := div_le_div_of_nonneg_left hlog h1 (show 2*(C-log r)≤2*(D-log r) by linarith)
  have hp : 0<1+log (40*r)/(2*(D-log r)) := by
    have hh : 0≤log (40*r)/(2*(D-log r)) := div_nonneg hlog (by linarith)
    linarith
  unfold capCore
  linarith [log_le_log hp (show 1+log (40*r)/(2*(D-log r))≤1+log (40*r)/(2*(C-log r)) by linarith)]

lemma capr_mono {C s t : ℝ} (hs : 300000≤s) (hst : s≤t) (hd : 6≤C-log t) :
    capCore C s≤capCore C t := by
  have hsp : 0<s := by linarith
  have htp := hsp.trans_le hst
  have hl := log_le_log hsp hst
  have hu := log_le_log (show 0<40*s by positivity) (mul_le_mul_of_nonneg_left hst (by norm_num : (0:ℝ)≤40))
  have hslog : 0≤log (40*s) := log_nonneg (by linarith)
  have hden : 0<2*(C-log t) := by linarith
  have hq : log (40*s)/(2*(C-log s))≤log (40*t)/(2*(C-log t)) :=
    (div_le_div_of_nonneg_left hslog hden (by linarith)).trans (div_le_div_of_nonneg_right hu hden.le)
  have hp : 0<1+log (40*s)/(2*(C-log s)) := by
    have hh : 0≤log (40*s)/(2*(C-log s)) := div_nonneg hslog (by linarith)
    linarith
  unfold capCore
  linarith [log_le_log hp (show 1+log (40*s)/(2*(C-log s))≤1+log (40*t)/(2*(C-log t)) by linarith)]

lemma cap_atN_le_inf {N r : ℝ} (hN : Ninf≤N) (hr : 300000≤r) (hr1 : r≤R1inf N) :
    capCore (baseC (log N)) r≤capInf r := by
  have hn := Ninf_pos.trans_le hN
  have hL := log_Ninf_ge.trans (log_le_log Ninf_pos hN)
  have hLL := log_le_log Ninf_pos hN
  have hrpos : 0<r := by linarith
  have he (N : ℝ) : R1inf N=R1L (log N) := rfl
  have hR0 : 300000≤R1inf Ninf := R1L_large log_Ninf_ge
  have hr1pos : 0<R1inf N := hrpos.trans_le hr1
  have hdenN : 6≤baseC (log N)-log r := by
    have hD := nD_lower hL
    rw [←actual_cap_denominator hL] at hD
    have hl := log_le_log hrpos hr1
    change log r≤log (R1L (log N)) at hl
    exact hD.trans (by linarith)
  unfold capInf
  by_cases h : r≤R1inf Ninf
  · rw [min_eq_left h]
    have hD := nD_lower log_Ninf_ge
    rw [←actual_cap_denominator log_Ninf_ge] at hD
    have hl := log_le_log hrpos h
    change log r≤log (R1L (log Ninf)) at hl
    have hd : 6≤baseC (log Ninf)-log r := hD.trans (by linarith)
    exact capC_mono hr hd (by unfold baseC; linarith)
  · rw [min_eq_right (le_of_not_ge h)]
    have hD := nD_lower hL
    rw [←actual_cap_denominator hL] at hD
    have h := capr_mono hr hr1 hD
    exact h.trans (actual_cap_along_L_antitone log_Ninf_ge hL hLL)

lemma R_cap_le {N x r t : ℝ} (hN : Ninf≤N)
    (hx : 0.01*(0.12*N/969)≤x) (hr : 300000≤r) (hr1 : r≤R1inf N)
    (ht : 300≤t) (htcap : t≤10*r) :
    R x t≤capInf r := by
  have hn := Ninf_pos.trans_le hN
  have hX0 : 0<0.01*(0.12*N/969) := by positivity
  have hxp := hX0.trans_le hx
  have hL := log_Ninf_ge.trans (log_le_log Ninf_pos hN)
  have htp : 0<t := by linarith
  have hrp : 0<r := by linarith
  have hden : log (9*(0.01*(0.12*N/969))^(1/3:ℝ)/(2.004*10*r)) =
      baseC (log N)-log r := by
    rw [show 9*(0.01*(0.12*N/969))^(1/3:ℝ)/(2.004*10*r)=
      (9/20.04)*((0.01*0.12/969)*N)^(1/3:ℝ)/r by ring_nf]
    rw [log_div (by positivity) hrp.ne',log_mul (by norm_num) (by positivity),
      log_rpow (by positivity),log_mul (by norm_num) hn.ne']
    unfold baseC nC
    ring
  have hD := nD_lower hL
  rw [←actual_cap_denominator hL] at hD
  have hl1 := log_le_log hrp hr1
  change log r≤log (R1L (log N)) at hl1
  have hd : 6≤baseC (log N)-log r := hD.trans (by linarith)
  have hrat : 9*(0.01*(0.12*N/969))^(1/3:ℝ)/(2.004*10*r)≤
      9*x^(1/3:ℝ)/(2.004*t) := by
    have hnum := mul_le_mul_of_nonneg_left (rpow_le_rpow hX0.le hx (by norm_num : (0:ℝ)≤1/3)) (by norm_num : (0:ℝ)≤9)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<2.004*t) (by linarith : 2.004*t≤2.004*10*r)).trans
      (div_le_div_of_nonneg_right hnum (by positivity))
  have hl := log_le_log (by positivity : 0<9*(0.01*(0.12*N/969))^(1/3:ℝ)/(2.004*10*r)) hrat
  rw [hden] at hl
  have hlog : 0≤log (4*t) := log_nonneg (by linarith)
  have hu := log_le_log (show 0<4*t by positivity) (show 4*t≤40*r by linarith)
  have hq : log (4*t)/(2*log (9*x^(1/3:ℝ)/(2.004*t)))≤log (40*r)/(2*(baseC (log N)-log r)) :=
    (div_le_div_of_nonneg_left hlog (by linarith : 0<2*(baseC (log N)-log r)) (by linarith)).trans
      (div_le_div_of_nonneg_right hu (by linarith))
  have harg : 0<1+log (4*t)/(2*log (9*x^(1/3:ℝ)/(2.004*t))) := by
    have hh := div_nonneg hlog (by linarith : 0≤2*log (9*x^(1/3:ℝ)/(2.004*t)))
    linarith
  apply le_trans _ (cap_atN_le_inf hN hr hr1)
  unfold R capCore
  linarith [log_le_log harg (show 1+log (4*t)/(2*log (9*x^(1/3:ℝ)/(2.004*t)))≤1+log (40*r)/(2*(baseC (log N)-log r)) by linarith)]

def fixedA (C t : ℝ) : ℝ := (C*log t+0.8764)*√(Z t)+2.526

lemma fixedA_rate {C t : ℝ} (hC : 0<C) (ht : 300≤t) : Rate (fixedA C) t 0.3 := by
  have h := (constant t hC).mul (rateLog ht)
  have k := (h.add ((constant t (show (0:ℝ)<0.8764 by norm_num)).weaken (by norm_num))).mul (rateZ ht).root
  exact (k.add ((constant t (show (0:ℝ)<2.526 by norm_num)).weaken (by norm_num))).weaken (by norm_num)

lemma fixedA_sqrt_antitone {C : ℝ} (hC : 0<C) :
    AntitoneOn (fun t => fixedA C t/√t) (Ici 300) := by
  have hd := decreasing (fun _ ht => (fixedA_rate hC ht).weaken (show (0.3:ℝ)≤1/2 by norm_num))
  simpa only [sqrt_eq_rpow] using hd

lemma capInf_pos {r : ℝ} (hr : 300000≤r) : 0<capInf r := by
  have hR : 300000≤R1inf Ninf := R1L_large log_Ninf_ge
  have hm : 300000≤min r (R1inf Ninf) := le_min hr hR
  have hp : 0<min r (R1inf Ninf) := by linarith
  have hD := nD_lower log_Ninf_ge
  rw [←actual_cap_denominator log_Ninf_ge] at hD
  have hl := log_le_log hp (min_le_right r (R1inf Ninf))
  change log (min r (R1inf Ninf))≤log (R1L (log Ninf)) at hl
  exact (rateCap hm (by linarith)).pos

def maxAInf (r : ℝ) : ℝ := max (ACapInf r) (A (10*r)/√10)
def maxBInf (r : ℝ) : ℝ := max (B r) (B (10*r)/10)

/-- The small-q contribution on v≥.01, with u=min(1,v)r.
The chosen t may vary with v. Actual R is capped only for t≤10r. -/
theorem actual_capped_at_lower (pp : PointwiseInput) (tz : TotientInput)
    {N x θ r u : ℝ} (hN : Ninf≤N) (hx : x0≤x)
    (hV : 0.01*(0.12*N/969)≤x) (hr : 300000≤r) (hr1 : r≤R1inf N)
    (hu : 300≤u) (hur : u≤r) {a : ℚ} (ha : close θ x a) (hq : (a.den:ℝ)≤x^(1/3:ℝ)/6)
    (hut : u≤t θ x a) :
    ‖A18.S 1 eta2Local x θ‖/x≤maxAInf r/√u+maxBInf r/u+3.8*x^(-(1/6):ℝ) := by
  let T := t θ x a
  have ht : 300≤T := hu.trans hut
  have hp : 0<u := by linarith
  have hT : 0<T := hp.trans_le hut
  have hRpos : 0<r := by linarith
  have hxp : 0<x := by unfold x0 at hx; linarith
  have hZ := tz a.den T a.den_pos ht (le_max_left _ _)
  have hz : 0≤zRat a.den := by unfold zRat; positivity
  have htx := small_t_bound hx ha hq
  have hB0 : 0≤maxBInf r := (show 0≤B r from ((minorEnvelopeCalculus.1 r (by linarith)).2.2.2).le).trans (le_max_left _ _)
  have hA0 : 0≤maxAInf r := (show 0≤ACapInf r from (fixedA_rate (capInf_pos hr) (by linarith : 300≤r)).pos.le).trans (le_max_left _ _)
  by_cases hcap : T≤10*r
  · have hR := R_cap_le hN hV hr hr1 ht hcap
    have hlow := (actual_pointwise_low pp hx ha hq).trans (pointLow_Rz_le hxp ht htx hz hZ hR)
    change ‖A18.S 1 eta2Local x θ‖/x≤fixedA (capInf r) T/√T+B T/T+3.8*x^(-(1/6):ℝ) at hlow
    have hA : fixedA (capInf r) T/√T≤maxAInf r/√u := by
      by_cases hTr : T≤r
      · have hmono := increasing (fun _ ht=>fixedA_rate (capInf_pos hr) ht)
        have hm := hmono ht (by linarith : 300≤r) hTr
        exact (div_le_div_of_nonneg_right hm (sqrt_nonneg T)).trans
          ((div_le_div_of_nonneg_left (fixedA_rate (capInf_pos hr) (by linarith : 300≤r)).pos.le
             (sqrt_pos.2 hp) (sqrt_le_sqrt hut)).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sqrt_nonneg u)))
      · have hm := fixedA_sqrt_antitone (capInf_pos hr) (by linarith : 300≤r) ht (le_of_not_ge hTr)
        exact hm.trans ((div_le_div_of_nonneg_left (fixedA_rate (capInf_pos hr) (by linarith : 300≤r)).pos.le
          (sqrt_pos.2 hp) (sqrt_le_sqrt hur)).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sqrt_nonneg u)))
    have hB : B T/T≤maxBInf r/u := by
      by_cases hTr : T≤r
      · have hm := minorEnvelopeCalculus.2.2.2.2.1 ht (by linarith : 300≤r) hTr
        exact (div_le_div_of_nonneg_right hm hT.le).trans
          ((div_le_div_of_nonneg_left ((minorEnvelopeCalculus.1 r (by linarith)).2.2.2).le hp hut).trans
            (div_le_div_of_nonneg_right (le_max_left _ _) hp.le))
      · have hb := uncapped_B_linear_decay (by linarith : 300≤r) (le_of_not_ge hTr)
        have hpow : (r/T)^(0.2:ℝ)≤1 := rpow_le_one (by positivity) ((div_le_one hT).2 (le_of_not_ge hTr)) (by norm_num)
        exact (hb.trans (mul_le_of_le_one_right (div_nonneg ((minorEnvelopeCalculus.1 r (by linarith)).2.2.2).le hRpos.le) hpow)).trans
          ((div_le_div_of_nonneg_left ((minorEnvelopeCalculus.1 r (by linarith)).2.2.2).le hp hur).trans
            (div_le_div_of_nonneg_right (le_max_left _ _) hp.le))
    linarith
  · have hh := actual_uncapped_at_lower pp tz hx ha hq (by linarith : 300≤10*r) (le_of_not_ge hcap)
    have hs : √(10*r)=√10*√r := sqrt_mul (by norm_num) _
    have heA : A (10*r)/√(10*r)=(A (10*r)/√10)/√r := by rw [hs,div_div]
    have heB : B (10*r)/(10*r)=(B (10*r)/10)/r := by ring
    rw [heA,heB] at hh
    have hA := div_le_div_of_nonneg_right (le_max_right (ACapInf r) (A (10*r)/√10)) (sqrt_nonneg r)
    have hB := div_le_div_of_nonneg_right (le_max_right (B r) (B (10*r)/10)) hRpos.le
    change A (10*r)/√10/√r≤maxAInf r/√r at hA
    change B (10*r)/10/r≤maxBInf r/r at hB
    linarith [hA.trans (div_le_div_of_nonneg_left hA0 (sqrt_pos.2 hp) (sqrt_le_sqrt hur)),
      hB.trans (div_le_div_of_nonneg_left hB0 hp hur)]

#print axioms R_cap_le
#print axioms actual_capped_at_lower
end Kourovka.Analytic.Tool2
