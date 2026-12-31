import R12AllMinor

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real MinorEnvelope Set
set_option maxHeartbeats 1000000

lemma log300k_ge : 12≤log (300000:ℝ) := by
  apply (le_log_iff_exp_le (by norm_num)).2
  calc
    exp 12 = exp 1 ^ 12 := by rw [←exp_nat_mul]; norm_num
    _ ≤ (2.72:ℝ)^12 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

lemma log150k_ge : 11≤log (150000:ℝ) := by
  apply (le_log_iff_exp_le (by norm_num)).2
  calc
    exp 11 = exp 1 ^ 11 := by rw [←exp_nat_mul]; norm_num
    _ ≤ (2.72:ℝ)^11 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

lemma log150k_le : log (150000:ℝ)≤13 := by
  apply (log_le_iff_le_exp (by norm_num)).2
  calc
    (150000:ℝ) ≤ (2.7:ℝ)^13 := by norm_num
    _ ≤ exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = exp 13 := by rw [←exp_nat_mul]; norm_num

lemma exp23tenths_le_11 : exp 2.3≤11 := by
  by_contra! h
  have hp := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (10:ℕ)≠0)
  have he : exp 2.3 ^ 10=exp 23 := by rw [←exp_nat_mul]; norm_num
  rw [he] at hp
  have hupper : exp 23≤(2.72:ℝ)^23 := by
    rw [show exp 23=exp 1 ^ 23 by rw [←exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  norm_num at hp hupper
  linarith

lemma loglog150k_bounds : 2.3≤log (log (150000:ℝ)) ∧ log (log (150000:ℝ))≤3 := by
  have hpos : 0<log (150000:ℝ) := by linarith [log150k_ge]
  constructor
  · exact (le_log_iff_exp_le hpos).2 (exp23tenths_le_11.trans log150k_ge)
  · apply (log_le_iff_le_exp hpos).2
    refine log150k_le.trans ?_
    rw [show exp 3=exp 1 ^ 3 by rw [←exp_nat_mul]; norm_num]
    exact (by norm_num : (13:ℝ)≤(2.7:ℝ)^3).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 3)

lemma Z300k_ge : 4.9≤Z 300000 := by
  unfold Z
  norm_num only [show (300000:ℝ)/2=150000 by norm_num]
  obtain ⟨h1,h2⟩:=loglog150k_bounds
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2.507) (by linarith : 0<log (log (150000:ℝ))) h2
  linarith

lemma capInf300k_ge : 0.41515≤capInf 300000 := by
  unfold capInf
  have hR := R1inf_min (N:=Ninf) le_rfl
  rw [min_eq_left hR]
  have hD := nD_lower log_Ninf_ge
  rw [←actual_cap_denominator log_Ninf_ge] at hD
  have hl := log_le_log (by norm_num : (0:ℝ)<300000) hR
  change log (300000:ℝ)≤log (R1L (log Ninf)) at hl
  have hd : 0<baseC (log Ninf)-log 300000 := by linarith
  unfold capCore
  have hnum : 0≤log (40*300000:ℝ) := log_nonneg (by norm_num)
  have hlog := log_nonneg (show 1≤1+log (40*300000:ℝ)/(2*(baseC (log Ninf)-log 300000)) by have h := div_nonneg hnum (by positivity : 0≤2*(baseC (log Ninf)-log 300000)); linarith)
  linarith

theorem epsInf_floor : 0.032≤epsInf 300000 := by
  have hZ := Z300k_ge
  have hL := log300k_ge
  have hC := capInf300k_ge
  have hsq : (2.2:ℝ)≤√(Z 300000) := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have ha : 15.4≤ACapInf 300000 := by
    unfold ACapInf
    have hprod := mul_le_mul hC hL (by norm_num : (0:ℝ)≤12) (by linarith)
    have hprod' := mul_le_mul (show (0.41515:ℝ)*12+0.8764≤capInf 300000*log 300000+0.8764 by linarith)
      hsq (by norm_num : (0:ℝ)≤2.2) (by linarith)
    linarith
  have hb : 850≤B 300000 := by
    unfold B
    have hp := mul_le_mul hZ (show (3.25:ℝ)*12+7.82≤3.25*log 300000+7.82 by linarith)
      (by norm_num) (by linarith)
    linarith
  have hA : 15.4≤maxAInf 300000 := ha.trans (le_max_left _ _)
  have hB : 850≤maxBInf 300000 := hb.trans (le_max_left _ _)
  have hs : √(300000:ℝ)≤548 := Real.sqrt_le_iff.mpr (by norm_num)
  have hsp := sqrt_pos_of_pos (by norm_num : (0:ℝ)<300000)
  have ha' : 15.4/548≤maxAInf 300000/√300000 := by
    exact (div_le_div_of_nonneg_left (by norm_num) hsp hs).trans (div_le_div_of_nonneg_right hA hsp.le)
  have hb' : 850/300000≤maxBInf 300000/300000 := div_le_div_of_nonneg_right hB (by norm_num)
  have hpos1 : 0≤Hinf/max 300000 Rinf0 := div_nonneg Hinf_nonneg (by positivity)
  have hpos2 : 0≤mhalfInf*(A 300000/√300000) := mul_nonneg mhalfInf_nonneg (div_nonneg ((minorEnvelopeCalculus.1 _ (by norm_num)).2.2.1).le hsp.le)
  have hpos3 : 0≤moneInf*(B 300000/300000) := mul_nonneg moneInf_nonneg (div_nonneg ((minorEnvelopeCalculus.1 _ (by norm_num)).2.2.2).le (by norm_num))
  have hpos4 : 0≤smallHinf/300000 := div_nonneg smallHinf_nonneg (by norm_num)
  have hpos5 : 0≤smallCubInf/300000^3 := div_nonneg smallCubInf_nonneg (by norm_num)
  unfold epsInf
  linarith only [ha',hb',hpos1,hpos2,hpos3,hpos4,hpos5]

#print axioms epsInf_floor
end Kourovka.Analytic.Tool2
