import InfiniteCap
import InfiniteUniform

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MinorEnvelope ReducedDenominator Kourovka.Analytic
set_option maxHeartbeats 800000

def Vinf : ℝ := 0.01
def L1inf : ℝ := 1.253314
def hInf (x : ℝ) : ℝ := pointHigh x
def Hinf : ℝ := (3.8*(Vinf*XinfS)^(-(1/6):ℝ)+hInf (Vinf*XinfS))*Rinf0
def mhalfInf : ℝ := Vinf^(2.5:ℝ)/(2.5*L1inf)
def moneInf : ℝ := Vinf^2/(2*L1inf)
def smallHinf : ℝ :=
  Rinf0*((0.276*log XinfS^(1.5:ℝ)+3.8)*XinfS^(-(1/6):ℝ)*Vinf^(3-(1/6:ℝ))/((3-1/6)*L1inf)+
    1234*log XinfS*XinfS^(-(1/3):ℝ)*Vinf^(3-(1/3:ℝ))/((3-1/3)*L1inf))
def smallCubInf : ℝ := (4*log 2*1.03883)*(300^3+(x0*Rinf0/XinfS)^3)/(3*L1inf)

def epsInf (r : ℝ) : ℝ :=
    1.054*(maxAInf r/√r)+1.134*(maxBInf r/r)+Hinf/max r Rinf0+
    mhalfInf*(A r/√r)+moneInf*(B r/r)+smallHinf/r+smallCubInf/r^3+1e-12/r

def EInf (r : ℝ) : ℝ := epsInf r^3

lemma XinfS_pos : 0<XinfS := by unfold XinfS cS; exact mul_pos (by norm_num) Ninf_pos
lemma XinfS_large : 1≤XinfS := by norm_num [XinfS,cS,Ninf]
lemma Hinf_nonneg : 0≤Hinf := by
  unfold Hinf hInf pointHigh
  have hp := XinfS_pos
  have hr := Rinf0_pos
  have hv : 0<Vinf := by norm_num [Vinf]
  have hl : 1≤Vinf*XinfS := by norm_num [Vinf,XinfS,cS,Ninf]
  have hlog:=log_nonneg hl
  positivity
lemma mhalfInf_nonneg : 0≤mhalfInf := by unfold mhalfInf Vinf L1inf; positivity
lemma moneInf_nonneg : 0≤moneInf := by unfold moneInf Vinf L1inf; positivity
lemma smallHinf_nonneg : 0≤smallHinf := by
  unfold smallHinf
  have hlog := log_nonneg XinfS_large
  have hp:=XinfS_pos
  have hr:=Rinf0_pos
  have hv : 0<Vinf := by norm_num [Vinf]
  have hl : 0<L1inf := by norm_num [L1inf]
  positivity
lemma smallCubInf_nonneg : 0≤smallCubInf := by
  unfold smallCubInf
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  have hp:=XinfS_pos
  have hr:=Rinf0_pos
  have hl : 0<L1inf := by norm_num [L1inf]
  have hx : 0<x0 := by norm_num [x0]
  positivity

lemma maxAInf_nonneg {r : ℝ} (hr : 300000≤r) : 0≤maxAInf r := by
  exact (show 0≤ACapInf r from (fixedA_rate (capInf_pos hr) (by linarith : 300≤r)).pos.le).trans (le_max_left _ _)
lemma maxBInf_nonneg {r : ℝ} (hr : 300000≤r) : 0≤maxBInf r :=
  ((minorEnvelopeCalculus.1 r (by linarith)).2.2.2).le.trans (le_max_left _ _)

lemma epsInf_nonneg {r : ℝ} (hr : 300000≤r) : 0≤epsInf r := by
  have hs : 0<r := by linarith
  have ha := maxAInf_nonneg hr
  have hb := maxBInf_nonneg hr
  have h1 := ((minorEnvelopeCalculus.1 r (by linarith)).2.2.1).le
  have h2 := ((minorEnvelopeCalculus.1 r (by linarith)).2.2.2).le
  have h3 := Hinf_nonneg
  have h4 := smallHinf_nonneg
  have h5 := smallCubInf_nonneg
  have h6 := mhalfInf_nonneg
  have h7 := moneInf_nonneg
  unfold epsInf
  positivity

lemma maxA_ratio_eq {r : ℝ} (hr : 300000≤r) :
    maxAInf r/√r=max (ACapInf r/√r) (A (10*r)/√(10*r)) := by
  unfold maxAInf
  rw [←max_div_div_right (sqrt_nonneg _) _,sqrt_mul (by norm_num : (0:ℝ)≤10),div_div]
lemma maxB_ratio_eq {r : ℝ} (hr : 0≤r) :
    maxBInf r/r=max (B r/r) (B (10*r)/(10*r)) := by
  unfold maxBInf
  rw [←max_div_div_right hr _,div_div]

lemma maxA_decay {s t : ℝ} (hs : 300000≤s) (hst : s≤t) :
    maxAInf t/√t≤(maxAInf s/√s)*(s/t)^(0.2:ℝ) := by
  have hp : 0≤(s/t)^(0.2:ℝ) := rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  rw [maxA_ratio_eq hs,maxA_ratio_eq (hs.trans hst),max_mul_of_nonneg _ _ hp]
  have h1 := actual_capMin_decay log_Ninf_ge hs hst
  have h2 := uncapped_A_sqrt_decay (show 300≤10*s by linarith) (show 10*s≤10*t by linarith)
  rw [show (10*s)/(10*t)=s/t by ring] at h2
  exact max_le_max h1 h2

lemma maxB_decay {s t : ℝ} (hs : 300000≤s) (hst : s≤t) :
    maxBInf t/t≤(maxBInf s/s)*(s/t)^(0.2:ℝ) := by
  have hp : 0≤(s/t)^(0.2:ℝ) := rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  rw [maxB_ratio_eq (by linarith : 0≤s),maxB_ratio_eq (by linarith : 0≤t),max_mul_of_nonneg _ _ hp]
  have h1 := uncapped_B_linear_decay (by linarith : 300≤s) hst
  have h2 := uncapped_B_linear_decay (show 300≤10*s by linarith) (show 10*s≤10*t by linarith)
  rw [show (10*s)/(10*t)=s/t by ring] at h2
  exact max_le_max h1 h2

lemma power_denom_decay {C p s t : ℝ} (hC : 0≤C) (hp : 0.2≤p) (hs : 0<s) (hst : s≤t) :
    C/t^p≤(C/s^p)*(s/t)^(0.2:ℝ) := by
  have ht := hs.trans_le hst
  have hrat : 0<s/t := div_pos hs ht
  have hrat1 : s/t≤1 := (div_le_one ht).2 hst
  have he : C/t^p=(C/s^p)*(s/t)^p := by
    rw [div_rpow hs.le ht.le]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hrat hrat1 hp) (by positivity)

lemma epsInf_decay {s t : ℝ} (hs0 : 300000≤s) (hsR : Rinf0≤s) (hst : s≤t) :
    epsInf t≤epsInf s*(s/t)^(0.2:ℝ) := by
  have hs : 0<s := by linarith
  have ht := hs.trans_le hst
  have h1 := maxA_decay hs0 hst
  have h2 := maxB_decay hs0 hst
  have h3 := power_denom_decay Hinf_nonneg (by norm_num : (0.2:ℝ)≤1) hs hst
  have h4 := uncapped_A_sqrt_decay (by linarith : 300≤s) hst
  have h5 := uncapped_B_linear_decay (by linarith : 300≤s) hst
  have h6 := power_denom_decay smallHinf_nonneg (by norm_num : (0.2:ℝ)≤1) hs hst
  have h7 := power_denom_decay smallCubInf_nonneg (by norm_num : (0.2:ℝ)≤3) hs hst
  have h8 := power_denom_decay (by norm_num : 0≤(1e-12:ℝ)) (by norm_num : (0.2:ℝ)≤1) hs hst
  rw [rpow_one,rpow_one] at h3 h6 h8
  have h7' : smallCubInf/t^3≤(smallCubInf/s^3)*(s/t)^(0.2:ℝ) := by
    simpa only [show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast] using h7
  unfold epsInf
  rw [max_eq_left hsR,max_eq_left (hsR.trans hst)]
  linarith only [mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤1.054),
    mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤1.134),h3,
    mul_le_mul_of_nonneg_left h4 mhalfInf_nonneg,mul_le_mul_of_nonneg_left h5 moneInf_nonneg,h6,h7',h8]

lemma EInf_decay {s t : ℝ} (hs0 : 300000≤s) (hsR : Rinf0≤s) (hst : s≤t) :
    EInf t≤EInf s*(s/t)^(0.6:ℝ) := by
  have hs : 0<s := by linarith
  have ht := hs.trans_le hst
  have h := pow_le_pow_left₀ (epsInf_nonneg (hs0.trans hst)) (epsInf_decay hs0 hsR hst) 3
  unfold EInf
  rw [mul_pow] at h
  have he : ((s/t)^(0.2:ℝ))^3=(s/t)^(0.6:ℝ) := by
    rw [←rpow_natCast,←rpow_mul (div_nonneg hs.le ht.le)]
    congr 1 <;> norm_num
  rw [he] at h
  exact h

lemma epsInf_antitone : AntitoneOn epsInf (Ici 300000) := by
  intro s hs t ht hst
  have hsp : 0<s := by linarith [show 300000≤s from hs]
  have htp := hsp.trans_le hst
  have hpow : (s/t)^(0.2:ℝ)≤1 := rpow_le_one (by positivity) ((div_le_one htp).2 hst) (by norm_num)
  have h1 := (maxA_decay hs hst).trans (mul_le_of_le_one_right (div_nonneg (maxAInf_nonneg hs) (sqrt_nonneg _)) hpow)
  have h2 := (maxB_decay hs hst).trans (mul_le_of_le_one_right (div_nonneg (maxBInf_nonneg hs) hsp.le) hpow)
  have h3 := div_le_div_of_nonneg_left Hinf_nonneg (lt_of_lt_of_le Rinf0_pos (le_max_right s Rinf0)) (max_le_max_right _ hst)
  have ha0 : 0≤A s/√s := div_nonneg ((minorEnvelopeCalculus.1 s (by linarith [show 300000≤s from hs])).2.2.1).le (sqrt_nonneg _)
  have hb0 : 0≤B s/s := div_nonneg ((minorEnvelopeCalculus.1 s (by linarith [show 300000≤s from hs])).2.2.2).le hsp.le
  have h4 := (uncapped_A_sqrt_decay (by linarith [show 300000≤s from hs] : 300≤s) hst).trans (mul_le_of_le_one_right ha0 hpow)
  have h5 := (uncapped_B_linear_decay (by linarith [show 300000≤s from hs] : 300≤s) hst).trans (mul_le_of_le_one_right hb0 hpow)
  have h6 := div_le_div_of_nonneg_left smallHinf_nonneg hsp hst
  have h7 := div_le_div_of_nonneg_left smallCubInf_nonneg (pow_pos hsp 3) (pow_le_pow_left₀ hsp.le hst 3)
  have h8 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1e-12) hsp hst
  unfold epsInf
  linarith only [mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤1.054),
    mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤1.134),h3,
    mul_le_mul_of_nonneg_left h4 mhalfInf_nonneg,mul_le_mul_of_nonneg_left h5 moneInf_nonneg,h6,h7,h8]

lemma EInf_antitone : AntitoneOn EInf (Ici 300000) := by
  intro s hs t ht hst
  exact pow_le_pow_left₀ (epsInf_nonneg ht) (epsInf_antitone hs ht hst) 3

#print axioms epsInf_antitone
#print axioms EInf_antitone
#print axioms epsInf_decay
#print axioms EInf_decay
end Kourovka.Analytic.Tool2
