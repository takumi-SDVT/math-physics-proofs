import InfiniteMellin
import Tool1Slack

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MeasureTheory MinorEnvelope ReducedDenominator Kourovka.Analytic
set_option maxHeartbeats 1000000

lemma AP_exact_slack {X α E d : ℝ} (hx : 0<X)
    (m : ℕ) (shift : Fin 3→ℝ) (coeff : Fin 3→ℂ)
    (hc : ∑ i,‖coeff i‖=1)
    (hp : ‖A18.S m A18.s X α-∑ i,coeff i*A18.S 1 A18.s X (α+shift i)‖≤4)
    (hd : 4/(L1*X)≤d)
    (hh : ∀ i, ‖A18.S 1 A18.s X (α+shift i)/(L1*X:ℝ)‖≤E-d) :
    ‖A18.S m A18.s X α/(L1*X:ℝ)‖≤E := by
  have hp' : 0<L1*X := mul_pos L1_pos hx
  have hnorm : ∀ i, ‖A18.S 1 A18.s X (α+shift i)‖≤(E-d)*(L1*X) := by
    intro i
    have h := hh i
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp'] at h
    exact (div_le_iff₀ hp').mp h
  have hsum : ‖∑ i,coeff i*A18.S 1 A18.s X (α+shift i)‖≤(E-d)*(L1*X) := by
    calc
      _ ≤ ∑ i, ‖coeff i*A18.S 1 A18.s X (α+shift i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖coeff i‖*((E-d)*(L1*X)) := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hnorm i) (norm_nonneg _)
      _ = _ := by rw [←Finset.sum_mul,hc,one_mul]
  have hw : ‖A18.S m A18.s X α‖≤4+(E-d)*(L1*X) := by
    have htri := norm_add_le (A18.S m A18.s X α-∑ i,coeff i*A18.S 1 A18.s X (α+shift i))
      (∑ i,coeff i*A18.S 1 A18.s X (α+shift i))
    rw [sub_add_cancel] at htri
    linarith
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp']
  apply (div_le_iff₀ hp').mpr
  have hd' := (div_le_iff₀ hp').mp hd
  linarith

lemma sRow_valid (i : Fin 3) : sRow i=0 ∨ sRow i=1 ∨ sRow i=4 := by fin_cases i <;> decide
lemma R1inf_min {N : ℝ} (hN : Ninf≤N) : 300000≤R1inf N := by
  refine le_trans ?_ (R1inf_mono hN)
  unfold Rinf0 R1inf
  calc
    (300000:ℝ) ≤ 83^3*√83 := by have h : 1≤√(83:ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
                                nlinarith
    _ = 83^(3.5:ℝ) := by rw [show (3.5:ℝ)=3+1/2 by norm_num,rpow_add (by norm_num : (0:ℝ)<83),←sqrt_eq_rpow]; norm_cast
    _ ≤ (log Ninf)^(3.5:ℝ) := rpow_le_rpow (by norm_num) log_Ninf_ge (by norm_num)

lemma Ninf_major {N : ℝ} (hN : Ninf≤N) : MajorRaw.Nmin≤N := by
  exact (by norm_num [Ninf,MajorRaw.Nmin] : MajorRaw.Nmin≤Ninf).trans hN

/-- Each actual AP row, all N≥Ninf, arbitrary common level r up to R1(N).
Only the scalar endpoint check from the numerical certificate remains. -/
theorem infinite_actual_row (major : A17.R12Major) (ψ : PsiInput) (pp : PointwiseInput)
    (tz : TotientInput) (hFloor : 0.032≤epsInf 300000)
    {N α r : ℝ} (hN : Ninf≤N) (hr : 300000≤r) (hr1 : r≤R1inf N)
    (hlev : r≤rLevel N α)
    (hα : OutsideMajor N α ∧ 0≤α) (i : Fin 3) :
    ‖r12S N (sRow i) α‖≤epsInf r := by
  let j := sRow i
  let X := r12X N j
  let E := epsInf r
  let d := 1e-12/r
  have hNp := Ninf_pos.trans_le hN
  have hNmaj := Ninf_major hN
  have hXmin := small_row_scale hNp i
  change cS*N≤X at hXmin
  have hXp : 0<X := (by unfold cS; positivity : 0<cS*N).trans_le hXmin
  have hXbig : 1.2e6<X := by
    have h := mul_le_mul_of_nonneg_left hN (by norm_num [cS] : 0≤cS)
    have h' : 1.2e6<cS*Ninf := by norm_num [cS,Ninf]
    exact h'.trans_le (h.trans hXmin)
  have hshift (b : Fin 3) :
      ‖A18.S 1 A18.s X ((r12bCoeffs j:ℝ)*α+r12Shift j b)/(L1*X:ℝ)‖≤E-d := by
    have hθ : 0≤(r12bCoeffs j:ℝ)*α+r12Shift j b := by
      rw [r12Shift_as_nat]
      have hα0 := hα.2
      positivity
    by_cases hout : outsideTool1 ((r12bCoeffs j:ℝ)*α+r12Shift j b) X
    · exact actual_inf_mellin ψ pp tz hN hr hr1 hlev i b hout
    · have hbase : r=300000 := by
        by_contra hne
        have hgt : 300000<rLevel N α := (lt_of_le_of_ne hr (Ne.symm hne)).trans_le hlev
        have ho := tool1_outside_of_rLevel_gt hNp hgt i b
        have ho' : outsideTool1 ((r12bCoeffs j:ℝ)*α+r12Shift j b) X := ho
        exact hout ho'
      rcases tool1_candidate_or_outside hθ hXbig with ⟨q,hq,hqmax,a,ha⟩|ho
      · rw [r12Shift_as_nat] at ha ⊢
        have hb := actual_s_tool1_slice_slack major hNmaj j (sRow_valid i) hq hqmax a (tool1ShiftNum j b) hα.1 ha
        have hp : 0<L1*X := mul_pos L1_pos hXp
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
        apply (div_le_iff₀ hp).mpr
        have h1 : 0.03135 ≤ E-d := by unfold E d; rw [hbase]; norm_num; linarith
        exact hb.le.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hp.le)
      · exact False.elim (hout ho)
  have hd := actual_AP_slack_infinite hN hXmin hr hr1
  rcases sRow_valid i with hi|hi|hi
  · have hh := AP_exact_slack (E:=E) hXp 4 shift4 coeff4 coeff4_l1
      (ap4_s_projection_bound hXp ((r12bCoeffs j:ℝ)*α)) hd
    have hfinal := hh (by simpa [j,r12Shift,hi] using hshift)
    simpa [j,X,E,r12S,r12Eta,r12bModuli,hi] using hfinal
  · have hh := AP_exact_slack (E:=E) hXp 6 shift6 coeff6 coeff6_l1
      (ap6_s_projection_bound hXp ((r12bCoeffs j:ℝ)*α)) hd
    have hfinal := hh (by simpa [j,r12Shift,hi] using hshift)
    simpa [j,X,E,r12S,r12Eta,r12bModuli,hi] using hfinal
  · have hh := AP_exact_slack (E:=E) hXp 4 shift4 coeff4 coeff4_l1
      (ap4_s_projection_bound hXp ((r12bCoeffs j:ℝ)*α)) hd
    have hfinal := hh (by simpa [j,r12Shift,hi] using hshift)
    simpa [j,X,E,r12S,r12Eta,r12bModuli,hi] using hfinal

#print axioms infinite_actual_row
end Kourovka.Analytic.Tool2
