import InfiniteEps

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MinorEnvelope ReducedDenominator Kourovka.Analytic
set_option maxHeartbeats 700000

def CsmallA : ℝ := Rinf0*(0.276*log XinfS^(1.5:ℝ)+3.8)*XinfS^(-(1/6):ℝ)
def CsmallB : ℝ := Rinf0*1234*log XinfS*XinfS^(-(1/3):ℝ)

lemma cS_ge : cMin≤cS := by norm_num [cMin,cS]
lemma cMin_Xinf : cMin*Ninf=Vinf*XinfS := by unfold cMin Vinf XinfS cS; ring
lemma CsmallA_nonneg : 0≤CsmallA := by
  unfold CsmallA
  have hr := Rinf0_pos
  have hx := XinfS_pos
  have hl := log_nonneg XinfS_large
  positivity
lemma CsmallB_nonneg : 0≤CsmallB := by
  unfold CsmallB
  have hr := Rinf0_pos
  have hx := XinfS_pos
  have hl := log_nonneg XinfS_large
  positivity

/-- Exact uniform bound of all additive large-v terms at x≥.01X1. -/
theorem large_additive {N x r : ℝ} (hN : Ninf≤N) (hx : cMin*N≤x)
    (hr : 300000≤r) (hr1 : r≤R1inf N) :
    3.8*x^(-(1/6):ℝ)+pointHigh x≤Hinf/max r Rinf0 := by
  have h1 := uniform_additive_component (c:=cMin) (a:=1/6) (b:=0) le_rfl (by norm_num) (by norm_num) (by norm_num) hN hx hr hr1
  have h2 := uniform_additive_component (c:=cMin) (a:=1/6) (b:=1.5) le_rfl (by norm_num) (by norm_num) (by norm_num) hN hx hr hr1
  have h3 := uniform_additive_component (c:=cMin) (a:=1/3) (b:=1) le_rfl (by norm_num) (by norm_num) (by norm_num) hN hx hr hr1
  rw [cMin_Xinf,rpow_zero,rpow_zero,mul_one,mul_one] at h1
  rw [cMin_Xinf] at h2
  rw [cMin_Xinf,rpow_one,rpow_one] at h3
  have hm1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤3.8)
  have hm2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤0.276)
  have hm3 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ)≤1234)
  unfold Hinf hInf pointHigh
  linarith only [hm1,hm2,hm3,show
    (3.8*(Rinf0*(Vinf*XinfS)^(-(1/6):ℝ)/max r Rinf0) +
     0.276*(Rinf0*((Vinf*XinfS)^(-(1/6):ℝ)*log (Vinf*XinfS)^(1.5:ℝ))/max r Rinf0) +
     1234*(Rinf0*((Vinf*XinfS)^(-(1/3):ℝ)*log (Vinf*XinfS))/max r Rinf0)) =
    (3.8*(Vinf*XinfS)^(-(1/6):ℝ)+
     (0.276*(Vinf*XinfS)^(-(1/6):ℝ)*log (Vinf*XinfS)^(3/2:ℝ)+
      1234*(Vinf*XinfS)^(-(1/3):ℝ)*log (Vinf*XinfS)))*Rinf0/max r Rinf0 by
      ring_nf]

lemma scaled_small_component {a b N X v r : ℝ}
    (ha : 1/6≤a) (hb : 0≤b) (hb' : b≤1.5)
    (hN : Ninf≤N) (hX : cS*N≤X) (hv : 0<v) (hv1 : v≤1)
    (hx : x0≤X*v) (hr : 300000≤r) (hr1 : r≤R1inf N) :
    (X*v)^(-a)*log (X*v)^b≤
      (Rinf0*(XinfS^(-a)*log XinfS^b)/r)*v^(-a) := by
  have hNp := Ninf_pos.trans_le hN
  have hXp : 0<X := (by unfold cS; positivity : 0<cS*N).trans_le hX
  have hlogv : 0≤log (X*v) := log_nonneg (by unfold x0 at hx; linarith)
  have hlogX := log_le_log (mul_pos hXp hv) (mul_le_of_le_one_right hXp.le hv1)
  have hlogX0 := hlogv.trans hlogX
  have hc := uniform_additive_component cS_ge ha hb hb' hN hX hr hr1
  change X^(-a)*log X^b≤Rinf0*(XinfS^(-a)*log XinfS^b)/max r Rinf0 at hc
  have hnonneg : 0≤Rinf0*(XinfS^(-a)*log XinfS^b) := by
    have hlog := log_nonneg XinfS_large
    have hR := Rinf0_pos
    have hXS := XinfS_pos
    positivity
  rw [mul_rpow hXp.le hv.le]
  calc
    _ ≤ (X^(-a)*log X^b)*v^(-a) := by
      calc
        _ ≤ X^(-a)*v^(-a)*log X^b := mul_le_mul_of_nonneg_left (rpow_le_rpow hlogv hlogX hb) (by positivity)
        _ = _ := by ring
    _ ≤ (Rinf0*(XinfS^(-a)*log XinfS^b)/max r Rinf0)*v^(-a) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hnonneg (by linarith : 0<r) (le_max_left _ _)) (by positivity)

theorem small_additive {N X v r : ℝ} (hN : Ninf≤N) (hX : cS*N≤X)
    (hv : 0<v) (hv1 : v≤Vinf) (hx : x0≤X*v)
    (hr : 300000≤r) (hr1 : r≤R1inf N) :
    3.8*(X*v)^(-(1/6):ℝ)+pointHigh (X*v) ≤
      CsmallA/r*v^(-(1/6):ℝ)+CsmallB/r*v^(-(1/3):ℝ) := by
  have hv' : v≤1 := hv1.trans (by norm_num [Vinf])
  have h1 := scaled_small_component (a:=1/6) (b:=0) (by norm_num) (by norm_num) (by norm_num) hN hX hv hv' hx hr hr1
  have h2 := scaled_small_component (a:=1/6) (b:=1.5) (by norm_num) (by norm_num) (by norm_num) hN hX hv hv' hx hr hr1
  have h3 := scaled_small_component (a:=1/3) (b:=1) (by norm_num) (by norm_num) (by norm_num) hN hX hv hv' hx hr hr1
  simp only [rpow_zero,mul_one] at h1
  simp only [rpow_one] at h3
  unfold pointHigh CsmallA CsmallB
  have hm1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤3.8)
  have hm2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤0.276)
  have hm3 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ)≤1234)
  linarith only [hm1,hm2,hm3,show
    3.8*(Rinf0*XinfS^(-(1/6):ℝ)/r*v^(-(1/6):ℝ))+
    0.276*(Rinf0*(XinfS^(-(1/6):ℝ)*log XinfS^(1.5:ℝ))/r*v^(-(1/6):ℝ))+
    1234*(Rinf0*(XinfS^(-(1/3):ℝ)*log XinfS)/r*v^(-(1/3):ℝ)) =
    Rinf0*(0.276*log XinfS^(1.5:ℝ)+3.8)*XinfS^(-(1/6):ℝ)/r*v^(-(1/6):ℝ)+
    Rinf0*1234*log XinfS*XinfS^(-(1/3):ℝ)/r*v^(-(1/3):ℝ) by ring]

lemma logNinf_upper : log Ninf≤84 := by
  apply (log_le_iff_le_exp Ninf_pos).2
  rw [show (84:ℝ)=(84:ℕ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num [Ninf] : Ninf≤(2.718:ℝ)^84).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

lemma Rinf0_upper : Rinf0≤1e8 := by
  unfold Rinf0 R1inf
  apply le_trans (rpow_le_rpow (by linarith [log_Ninf_ge]) logNinf_upper (by norm_num : (0:ℝ)≤3.5))
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤84) (by norm_num : (3.5:ℝ)≤4)).trans
    (by rw [show (4:ℝ)=(4:ℕ) by norm_num,rpow_natCast]; norm_num)

lemma XinfS_big : 1e32≤XinfS := by norm_num [XinfS,cS,Ninf]

lemma reciprocal_X_bound {N X r : ℝ} (hN : Ninf≤N) (hX : cS*N≤X)
    (hr : 300000≤r) (hr1 : r≤R1inf N) :
    1/X≤(Rinf0/XinfS)/r := by
  have h := uniform_additive_component (a:=1) (b:=0) cS_ge (by norm_num) (by norm_num) (by norm_num) hN hX hr hr1
  have hXp : 0<X := (by unfold cS; have := Ninf_pos.trans_le hN; positivity : 0<cS*N).trans_le hX
  change X^(-1:ℝ)*log X^0≤Rinf0*(XinfS^(-1:ℝ)*log XinfS^0)/max r Rinf0 at h
  simp only [rpow_zero,mul_one,rpow_neg hXp.le,rpow_one,rpow_neg XinfS_pos.le] at h
  rw [div_eq_mul_inv 1,one_mul,div_eq_mul_inv Rinf0]
  exact h.trans (div_le_div_of_nonneg_left (mul_nonneg Rinf0_pos.le (inv_nonneg.mpr XinfS_pos.le)) (by linarith : 0<r) (le_max_left _ _))

lemma actual_AP_slack_infinite {N X r : ℝ} (hN : Ninf≤N) (hX : cS*N≤X)
    (hr : 300000≤r) (hr1 : r≤R1inf N) : 4/(L1*X)≤1e-12/r := by
  have hp : 0<X := (by unfold cS; have := Ninf_pos.trans_le hN; positivity : 0<cS*N).trans_le hX
  have h := reciprocal_X_bound hN hX hr hr1
  have hR : Rinf0/XinfS≤1e-24 := by
    apply (div_le_iff₀ XinfS_pos).2
    linarith [Rinf0_upper,XinfS_big]
  have hL : 1≤L1 := L1_ge_one
  calc
    _ ≤ 4/X := div_le_div_of_nonneg_left (by norm_num) hp (le_mul_of_one_le_left hp.le hL)
    _ = 4*(1/X) := by ring
    _ ≤ 4*((Rinf0/XinfS)/r) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ _ := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)

#print axioms large_additive
#print axioms small_additive
#print axioms actual_AP_slack_infinite
end Kourovka.Analytic.Tool2
