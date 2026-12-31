import MinorThreeJoin

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory A17 A18 Real FourierTransform ReducedDenominator

-- Retain the original audited Tool1 cap, exposing the strict numerical headroom
-- needed when the AP projection has the 1e-18 correction.
theorem actual_s_tool1_cap_slack (major : A17.R12Major)
    {q : ℕ} [NeZero q] (hq : q≤300000) (a : ℕ) (ha : a.Coprime q)
    {X δ : ℝ} (hx : 4*Tool1Raw.Xmin≤X) (hδ : |δ|≤1.2e6/(q:ℝ))
    (hminor : 32≤q.totient ∨ 2 < |δ|) :
    ‖A18.S 1 A18.s X ((a:ℝ)/q+δ/X)‖ < 0.03135*L1*X := by
  let h : 1∣q := one_dvd q
  let β : ℝ := (a:ℝ)/q
  let M : ℂ := X*A18.C h β*𝓕 (fun x=>(A18.s x:ℂ)) (-δ)
  have hp : 0<Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
  have xp : 0<X := by linarith
  have hL := L1_pos
  have hph : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc := G34.norm_C_phase_le h ha
  have hh := normHatS_le_one δ
  have hF : ‖𝓕 (fun x=>(A18.s x:ℂ)) (-δ)‖ ≤ L1 := by
    unfold normHatS at hh
    simpa using (div_le_iff₀ hL).mp hh
  have hM : ‖M‖ ≤ (1/32:ℝ)*L1*X := by
    unfold M
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp]
    rcases hminor with hq32|hδ2
    · have hc32 : ‖A18.C h β‖ ≤ (1/32:ℝ) := hc.trans
        (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq32))
      calc
        _ ≤ X*(1/32:ℝ)*L1 := mul_le_mul
          (mul_le_mul_of_nonneg_left hc32 xp.le) hF (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have hn : δ≠0 := by intro e; norm_num [e] at hδ2
      have hC1 : ‖A18.C h β‖ ≤ 1 := hc.trans (by
        apply (div_le_iff₀ hph).mpr
        have h1 : 1≤(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
        linarith)
      have ht : normHatS δ≤0.234/8 := (normHatS_le_cubic δ hn).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hδ2.le 3]))
      unfold normHatS at ht
      have ht' := (div_le_iff₀ hL).mp ht
      calc
        _ ≤ X*1*(0.234/8*L1) := mul_le_mul
          (mul_le_mul_of_nonneg_left hC1 xp.le) ht' (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          have hxL : 0≤L1*X := by positivity
          nlinarith
  have herr := actual_s_tool1_error major hq a ha hx hδ
  change ‖S 1 s X (β+δ/X)-M‖≤0.000099*L1*X at herr
  calc
    _ = ‖(S 1 s X (β+δ/X)-M)+M‖ := by congr 1; ring
    _ ≤ ‖S 1 s X (β+δ/X)-M‖+‖M‖ := norm_add_le _ _
    _ ≤ 0.000099*L1*X+(1/32:ℝ)*L1*X := add_le_add herr hM
    _ < _ := by nlinarith [mul_pos hL xp]

theorem actual_s_tool1_minor_slack (major : A17.R12Major)
    {N α X : ℝ} {c s q : ℕ} (hN : 0<N) (hX : 0.07*N≤(c:ℝ)*X)
    (hx : 4*Tool1Raw.Xmin≤X) (hc : 0<c) (hs : 0<s) (hq : 0<q)
    (hqmax : q≤150000) (ht : c*s∈MajorDenominators.shifts)
    (a b : ℕ) (hminor : OutsideMajor N α)
    (happrox : |2*((c:ℝ)*α+(b:ℝ)/s)-(a:ℝ)/q|≤1.2e6/((q:ℝ)*X)) :
    ‖A18.S 1 A18.s X ((c:ℝ)*α+(b:ℝ)/s)‖ < 0.03135*L1*X := by
  have hcR : 0<(c:ℝ) := by exact_mod_cast hc
  have xp : 0<X := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hcR.le h]
  obtain ⟨d,dp,dm,k,hk,δ,hphase,hδ⟩ := tool1_reduce_half hq hqmax a xp happrox
  letI : NeZero d := ⟨dp.ne'⟩
  have hg := tool1_small_denom_excluded hN hX hc hs dp ht k b hminor hphase
  rw [hphase]
  exact actual_s_tool1_cap_slack major dm k hk hx hδ
    (hg.imp (fun h=>minor_totient_ge32 h) id)

theorem actual_s_tool1_slice_slack (major : A17.R12Major) {N α : ℝ}
    (hN : MajorRaw.Nmin≤N) (i : Fin 5) (hi : i=0 ∨ i=1 ∨ i=4)
    {q : ℕ} (hq : 0<q) (hqmax : q≤150000) (a b : ℕ) (hminor : OutsideMajor N α)
    (happrox : |2*((r12bCoeffs i:ℝ)*α+(b:ℝ)/tool1ShiftMod i)-(a:ℝ)/q|≤1.2e6/((q:ℝ)*r12X N i)) :
    ‖A18.S 1 A18.s (r12X N i) ((r12bCoeffs i:ℝ)*α+(b:ℝ)/tool1ShiftMod i)‖<0.03135*L1*r12X N i := by
  have hp : 0<N := by
    have hh : 0<MajorRaw.Nmin := by norm_num [MajorRaw.Nmin]
    exact hh.trans_le hN
  exact actual_s_tool1_minor_slack (X:=r12X N i) (c:=r12bCoeffs i) (s:=tool1ShiftMod i) (q:=q) major hp (r12X_phase_scale hp.le i) (r12X_tool1_threshold hN i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) hq hqmax (tool1_shift_valid i hi) a b hminor happrox

#print axioms actual_s_tool1_cap_slack
#print axioms actual_s_tool1_minor_slack
#print axioms actual_s_tool1_slice_slack
end Kourovka.Analytic
