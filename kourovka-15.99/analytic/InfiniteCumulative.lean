import InfiniteSieveJoin

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory ReducedDenominator
set_option maxHeartbeats 700000

def XinfMin : ℝ := Ninf/544
def sieveRatio (X : ℝ) : ℝ := (log X+0.4)/(0.5*log (X/15)+1.33258)
def kappa : ℝ := 1.00001*sieveRatio XinfMin
def cumulativeBound (R : ℝ) : ℝ := kappa*(log (410*R)+2)

lemma log15_lower : 2.5≤log 15 := by
  apply (le_log_iff_exp_le (by norm_num : (0:ℝ)<15)).2
  have h : exp 2.5*exp 2.5=exp 5 := by rw [←exp_add]; norm_num
  have h5 : exp 5≤(2.72:ℝ)^5 := by
    rw [show (5:ℝ)=(5:ℕ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  have hp := exp_pos (2.5:ℝ)
  nlinarith only [h,h5,hp,sq_nonneg (exp 2.5-15)]

lemma XinfMin_large : 1e33≤XinfMin := by norm_num [XinfMin,Ninf]
lemma XinfMin_le {N : ℝ} (hN : Ninf≤N) (j : Fin 2) : XinfMin≤r12X N (bRow j) := by
  have hn := Ninf_pos.trans_le hN
  fin_cases j <;> norm_num [XinfMin,r12X,bRow,r12Weights,r12bCoeffs] at * <;> linarith

lemma sieveRatio_antitone {x y : ℝ} (hx : 1e33≤x) (hxy : x≤y) :
    sieveRatio y≤sieveRatio x := by
  have hxp : 0<x := by linarith
  have hyp : 0<y := hxp.trans_le hxy
  have h1 : 0<0.5*log (x/15)+1.33258 := by linarith [log_nonneg (show 1≤x/15 by linarith)]
  have h2 : 0<0.5*log (y/15)+1.33258 := by linarith [log_nonneg (show 1≤y/15 by linarith)]
  unfold sieveRatio
  apply (div_le_div_iff₀ h2 h1).2
  rw [log_div hxp.ne' (by norm_num),log_div hyp.ne' (by norm_num)]
  have hlog := log_le_log hxp hxy
  have hm : 0≤(log y-log x)*(0.5*log 15+0.2-1.33258) :=
    mul_nonneg (by linarith) (by linarith [log15_lower])
  nlinarith only [hm]

/-- Cumulative actual normalized L² bound on {alpha in minor : r(alpha)≤R}.
All omitted coefficients are included, and no shift/period multiplicity. -/
theorem actual_cumulative_l2 (major : A17.R12Major) (hnp : A22.NonprimeCumulative) (sieve : SieveInput)
    {N R : ℝ} (hN : Ninf≤N) (hR : 300000≤R) (hR1 : R≤R1inf N) (j : Fin 2) :
    (∫ α in levelRegion N R,‖r12S N (bRow j) α‖^2)≤
      minorL2Scale N (bRow j)*cumulativeBound R := by
  let X := r12X N (bRow j)
  let i := bRow j
  have hp : 0<N := Ninf_pos.trans_le hN
  have hx : 1e33≤X := bScale_infinite hN j
  have hxp : 0<X := by linarith
  have hi : i=2 ∨ i=3 := by fin_cases j <;> simp [i,bRow]
  have hm : r12bModuli i=12 := by fin_cases j <;> rfl
  have hcb : 0<(r12bCoeffs i:ℝ) := by fin_cases j <;> norm_num [i,bRow,r12bCoeffs]
  have hsc : 4*X*(r12bCoeffs i:ℝ)=N := r12_b_scale_eq i hi
  have he (α : ℝ) : ‖r12S N i α‖^2 =
      ‖A17.S X ((r12bCoeffs i:ℝ)*α)‖^2/(L1*X)^2 := by
    unfold r12S
    rw [hm,r12Eta,if_pos hi,S12_eq_A17,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos L1_pos hxp),div_pow]
  change (∫ α in levelRegion N R,‖r12S N i α‖^2)≤minorL2Scale N i*cumulativeBound R
  simp_rw [he]
  rw [integral_div]
  have hproj := level_integral_le_projected hp hR j (fun α=>‖A17.S X α‖^2)
    ((A17Local.continuous_expTsum (A17.absSum hxp)).norm.pow 2) (ordinary_L2_periodic X) (fun _=>sq_nonneg _)
  apply (div_le_div_of_nonneg_right (hproj.trans (projected_full_sieve major hnp sieve hN hR hR1 j)) (sq_nonneg _)).trans
  have hrat := sieveRatio_antitone XinfMin_large (XinfMin_le hN j)
  have hS : 0≤minorL2Scale N i := by unfold minorL2Scale; exact div_nonneg (mul_nonneg hcb.le (by linarith [B2_lower])) (by positivity)
  have hRlog : 0≤log (410*R)+2 := by linarith [log_nonneg (show 1≤410*R by linarith)]
  have heq : 1.00001*sieveUpper X R/(L1*X)^2 =
      minorL2Scale N i*(1.00001*sieveRatio X*(log (410*R)+2)) := by
    unfold sieveUpper minorL2Scale sieveRatio
    rw [sieveQuot_eq hxp]
    have hd : 0<0.5*log (X/15)+1.33258 := by
      linarith [log_nonneg (show 1≤X/15 by linarith)]
    field_simp [L1_pos.ne',hxp.ne',hp.ne',hd.ne']
    rw [←hsc]
    ring
  rw [heq]
  unfold cumulativeBound kappa
  gcongr

#print axioms actual_cumulative_l2
end Kourovka.Analytic
