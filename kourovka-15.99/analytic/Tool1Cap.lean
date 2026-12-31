import Tool1Mellin
import Kourovka.Analytic.FourierSJoin

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory A17 A18 Real FourierTransform

theorem actual_s_tool1_cap (major : A17.R12Major)
    {q : ℕ} [NeZero q] (hq : q≤300000) (a : ℕ) (ha : a.Coprime q)
    {X δ : ℝ} (hx : 4*Tool1Raw.Xmin≤X) (hδ : |δ|≤1.2e6/(q:ℝ))
    (hminor : 32≤q.totient ∨ 2 < |δ|) :
    ‖A18.S 1 A18.s X ((a:ℝ)/q+δ/X)‖ < 0.032*L1*X := by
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

theorem actual_b_tool1_cap (major : A17.R12Major)
    {q : ℕ} [NeZero q] (hq : q≤300000) (a : ℕ) (ha : a.Coprime q)
    {X δ : ℝ} (hx : Tool1Raw.Xmin≤X) (hδ : |δ|≤1.2e6/(q:ℝ))
    (hminor : 32≤q.totient ∨ 2 < |δ|) :
    ‖A18.S 1 A17.b X ((a:ℝ)/q+δ/X)‖ < 0.032*L1*X := by
  let h : 1∣q := one_dvd q
  let β : ℝ := (a:ℝ)/q
  let M : ℂ := X*A18.C h β*𝓕 (fun x=>(A17.b x:ℂ)) (-δ)
  have hp : 0<Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
  have xp : 0<X := by linarith
  have hL := L1_pos
  have hph : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc := G34.norm_C_phase_le h ha
  have hh := normHatB_le_one δ
  have hF : ‖𝓕 (fun x=>(A17.b x:ℂ)) (-δ)‖ ≤ L1 := by
    unfold normHatB at hh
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
      have ht : normHatB δ≤0.026/8 := (normHatB_le_cubic δ hn).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hδ2.le 3]))
      unfold normHatB at ht
      have ht' := (div_le_iff₀ hL).mp ht
      calc
        _ ≤ X*1*(0.026/8*L1) := mul_le_mul
          (mul_le_mul_of_nonneg_left hC1 xp.le) ht' (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          have hxL : 0≤L1*X := by positivity
          nlinarith
  have herr := actual_b_tool1_error major hq a ha hx hδ
  change ‖S 1 b X (β+δ/X)-M‖≤0.000099*L1*X at herr
  calc
    _ = ‖(S 1 b X (β+δ/X)-M)+M‖ := by congr 1; ring
    _ ≤ ‖S 1 b X (β+δ/X)-M‖+‖M‖ := norm_add_le _ _
    _ ≤ 0.000099*L1*X+(1/32:ℝ)*L1*X := add_le_add herr hM
    _ < _ := by nlinarith [mul_pos hL xp]

#print axioms actual_s_tool1_cap
#print axioms actual_b_tool1_cap
end Kourovka.Analytic
