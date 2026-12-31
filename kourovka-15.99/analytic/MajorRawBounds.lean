import Errors
import MajorRawHelpers

open Real

namespace MajorRaw

def Nmin : ℝ := 12 * (2 * 10 ^ 24 - 9410) + 1499
def dmax : Fin 5 → ℕ := ![1440, 9180, 36720, 20292, 6764]
def w : Fin 5 → ℝ := ![0.12, 0.07, 0.25, 0.25, 0.07]
def c : Fin 5 → ℕ := ![969, 152, 38, 136, 204]
def sFactor : Fin 5 → ℝ := ![4, 4, 1, 1, 4]
def eps : Fin 5 → ℝ := ![0.0000060, 0.0000088, 0.00000250, 0.00000340, 0.0000086]

private lemma E1_term_lt {Q : ℕ} (hQ1 : 1 ≤ Q) {X ε : ℝ} (hX : 0 < X)
    (k : ℕ) (r_hi logY_cap E1_cap sqQ_hi sqX_lo : ℝ)
    (hsqX_pos : 0 < sqX_lo) (hE1_pos : 0 ≤ E1_cap)
    (hr : A17.Raw.BP Q (500 + 3.48) / 0.355 / (2 : ℝ) ^ k - 1 ≤ r_hi)
    (hlog : (k : ℝ) * 0.6931471808 + r_hi ≤ logY_cap)
    (hE1c : logY_cap / 1.466294 * 51.3778 ≤ E1_cap)
    (hsqQ : (Q : ℝ) ≤ sqQ_hi ^ 2) (hsqQ0 : 0 ≤ sqQ_hi)
    (hsqX : sqX_lo ^ 2 ≤ X)
    (hfin : sqQ_hi * E1_cap / sqX_lo / 1.253314 + 5e-12 < ε) :
    Real.sqrt (Q : ℝ) * A17.Raw.E1b Q 500 / Real.sqrt X / Real.sqrt (Real.pi / 2) + 5e-12 < ε := by
  have hYpos : 0 < A17.Raw.BP Q (500 + 3.48) / 0.355 :=
    div_pos (BP_pos hQ1 _) (by norm_num)
  have hlogY : Real.log (A17.Raw.BP Q (500 + 3.48) / 0.355) ≤ logY_cap := by
    have h1 := log_le_nat_mul_log_two_add hYpos k
    have h2 := Real.log_two_lt_d9
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 0.6931471808 :=
      mul_le_mul_of_nonneg_left h2.le hk0
    linarith
  have hZL_le : A17.Raw.ZL Q 500 ≤ logY_cap / 1.466294 := by
    unfold A17.Raw.ZL
    have hden := log_ten_div_23_gt
    have hnum0 : 0 ≤ Real.log (A17.Raw.BP Q (500 + 3.48) / 0.355) :=
      Real.log_nonneg (BP_ge_one hQ1 _)
    have hcap0 : 0 ≤ logY_cap := le_trans hnum0 hlogY
    calc Real.log (A17.Raw.BP Q (500 + 3.48) / 0.355) / Real.log (10 / 2.3)
        ≤ logY_cap / Real.log (10 / 2.3) := div_le_div_of_nonneg_right hlogY (by linarith)
      _ ≤ logY_cap / 1.466294 := div_le_div_of_nonneg_left hcap0 (by norm_num) hden.le
  have hE1_le : A17.Raw.E1b Q 500 ≤ E1_cap := by
    unfold A17.Raw.E1b
    have hsf := sqrt_factor_500_le
    have hZL0 : 0 ≤ A17.Raw.ZL Q 500 := ZL_nonneg hQ1 500
    have hprod : A17.Raw.ZL Q 500 *
        ((1 / 3.48 : ℝ) * Real.sqrt (2 * Real.pi * 0.6647 * (2 * ((A17.Raw.Jl 500 : ℝ) * 3.48))) +
          Real.sqrt (2 * Real.pi * 0.1707 * (2 * ((A17.Raw.Jl 500 : ℝ) * 3.48)))) ≤
        (logY_cap / 1.466294) * 51.3778 :=
      mul_le_mul hZL_le hsf (by positivity) (le_trans hZL0 hZL_le)
    linarith
  have hsqQ_le : Real.sqrt (Q : ℝ) ≤ sqQ_hi := Real.sqrt_le_iff.mpr ⟨hsqQ0, hsqQ⟩
  have hsqX_ge : sqX_lo ≤ Real.sqrt X := (Real.le_sqrt hsqX_pos.le hX.le).mpr hsqX
  have hsqpi := sqrt_pi_div_two_gt
  have hE1_0 : 0 ≤ A17.Raw.E1b Q 500 := E1b_nonneg hQ1 500
  have hnum_le : Real.sqrt (Q : ℝ) * A17.Raw.E1b Q 500 ≤ sqQ_hi * E1_cap :=
    mul_le_mul hsqQ_le hE1_le hE1_0 hsqQ0
  have hdiv1 : Real.sqrt (Q : ℝ) * A17.Raw.E1b Q 500 / Real.sqrt X ≤ sqQ_hi * E1_cap / sqX_lo := by
    calc Real.sqrt (Q : ℝ) * A17.Raw.E1b Q 500 / Real.sqrt X
        ≤ sqQ_hi * E1_cap / Real.sqrt X := div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg X)
      _ ≤ sqQ_hi * E1_cap / sqX_lo := div_le_div_of_nonneg_left (mul_nonneg hsqQ0 hE1_pos) hsqX_pos hsqX_ge
  have hdiv2 : Real.sqrt (Q : ℝ) * A17.Raw.E1b Q 500 / Real.sqrt X / Real.sqrt (Real.pi / 2) ≤
      sqQ_hi * E1_cap / sqX_lo / 1.253314 := by
    calc Real.sqrt (Q : ℝ) * A17.Raw.E1b Q 500 / Real.sqrt X / Real.sqrt (Real.pi / 2)
        ≤ sqQ_hi * E1_cap / sqX_lo / Real.sqrt (Real.pi / 2) :=
          div_le_div_of_nonneg_right hdiv1 (Real.sqrt_nonneg _)
      _ ≤ sqQ_hi * E1_cap / sqX_lo / 1.253314 :=
          div_le_div_of_nonneg_left (div_nonneg (mul_nonneg hsqQ0 hE1_pos) hsqX_pos.le) (by norm_num) hsqpi.le
  linarith

theorem major_raw_bound_row0 {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 1440)
    {x : ℝ} (hx : Nmin * 0.12 / ((969 : ℕ) * 4) ≤ x)
    {δ : ℝ} (hδ : |δ| ≤ 30 * 0.12) :
    Real.sqrt (1440 : ℕ) * A17.Raw.err932N q 500 δ x / Real.sqrt (Real.pi / 2) + (1e-12 : ℝ) <
      0.0000060 := by
  apply row_bound_of_E1_bound hq1 hq (by omega) (by norm_num) hδ
    (by unfold Nmin; norm_num) hx
  apply E1_term_lt (by omega) (by unfold Nmin; norm_num)
    219 0.141822 151.9411 5323.898 37.9474 27258651025.45
    (by norm_num) (by norm_num)
  · rw [BP_eq_pow]; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · unfold Nmin; norm_num
  · norm_num

theorem major_raw_bound_row1 {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 9180)
    {x : ℝ} (hx : Nmin * 0.07 / ((152 : ℕ) * 4) ≤ x)
    {δ : ℝ} (hδ : |δ| ≤ 30 * 0.07) :
    Real.sqrt (9180 : ℕ) * A17.Raw.err932N q 500 δ x / Real.sqrt (Real.pi / 2) + (1e-12 : ℝ) <
      0.0000088 := by
  apply row_bound_of_E1_bound hq1 hq (by omega) (by norm_num) hδ
    (by unfold Nmin; norm_num) hx
  apply E1_term_lt (by omega) (by unfold Nmin; norm_num)
    246 (-0.057381) 170.4569 5972.678 95.8124 52565748303.78
    (by norm_num) (by norm_num)
  · rw [BP_eq_pow]; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · unfold Nmin; norm_num
  · norm_num

theorem major_raw_bound_row2 {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 36720)
    {x : ℝ} (hx : Nmin * 0.25 / ((38 : ℕ) * 1) ≤ x)
    {δ : ℝ} (hδ : |δ| ≤ 30 * 0.25) :
    Real.sqrt (36720 : ℕ) * A17.Raw.err932N q 500 δ x / Real.sqrt (Real.pi / 2) + (1e-12 : ℝ) <
      0.00000250 := by
  apply row_bound_of_E1_bound hq1 hq (by omega) (by norm_num) hδ
    (by unfold Nmin; norm_num) hx
  apply E1_term_lt (by omega) (by unfold Nmin; norm_num)
    266 (-0.057458) 184.3197 6458.419 191.6247 397359707119.51
    (by norm_num) (by norm_num)
  · rw [BP_eq_pow, show (2 : ℝ) ^ 266 = (2 : ℝ) ^ 200 * (2 : ℝ) ^ 66 by rw [← pow_add]]
    norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · unfold Nmin; norm_num
  · norm_num

theorem major_raw_bound_row3 {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 20292)
    {x : ℝ} (hx : Nmin * 0.25 / ((136 : ℕ) * 1) ≤ x)
    {δ : ℝ} (hδ : |δ| ≤ 30 * 0.25) :
    Real.sqrt (20292 : ℕ) * A17.Raw.err932N q 500 δ x / Real.sqrt (Real.pi / 2) + (1e-12 : ℝ) <
      0.00000340 := by
  apply row_bound_of_E1_bound hq1 hq (by omega) (by norm_num) hδ
    (by unfold Nmin; norm_num) hx
  apply E1_term_lt (by omega) (by unfold Nmin; norm_num)
    257 0.281747 178.4206 6251.719 142.4500 210042012604.20
    (by norm_num) (by norm_num)
  · rw [BP_eq_pow, show (2 : ℝ) ^ 257 = (2 : ℝ) ^ 200 * (2 : ℝ) ^ 57 by rw [← pow_add]]
    norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · unfold Nmin; norm_num
  · norm_num

theorem major_raw_bound_row4 {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 6764)
    {x : ℝ} (hx : Nmin * 0.07 / ((204 : ℕ) * 4) ≤ x)
    {δ : ℝ} (hδ : |δ| ≤ 30 * 0.07) :
    Real.sqrt (6764 : ℕ) * A17.Raw.err932N q 500 δ x / Real.sqrt (Real.pi / 2) + (1e-12 : ℝ) <
      0.0000086 := by
  apply row_bound_of_E1_bound hq1 hq (by omega) (by norm_num) hδ
    (by unfold Nmin; norm_num) hx
  apply E1_term_lt (by omega) (by unfold Nmin; norm_num)
    242 (-0.288651) 167.4530 5867.423 82.2436 45374260648.65
    (by norm_num) (by norm_num)
  · rw [BP_eq_pow]; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · unfold Nmin; norm_num
  · norm_num

/-- Unified Task G28 theorem certifying the actual explicit major-arc raw numerical error bounds
    for `A17.Raw.err932N` across all five rows `i : Fin 5`. -/
theorem major_raw_bounds (i : Fin 5) (q : ℕ) (hq1 : 1 ≤ q) (hq : q ≤ dmax i)
    (x : ℝ) (hx : Nmin * w i / ((c i : ℝ) * sFactor i) ≤ x)
    (δ : ℝ) (hδ : |δ| ≤ 30 * w i) :
    Real.sqrt (dmax i : ℝ) * A17.Raw.err932N q 500 δ x / Real.sqrt (Real.pi / 2) + (1e-12 : ℝ) <
      eps i := by
  fin_cases i
  · exact major_raw_bound_row0 hq1 hq hx hδ
  · exact major_raw_bound_row1 hq1 hq hx hδ
  · exact major_raw_bound_row2 hq1 hq hx hδ
  · exact major_raw_bound_row3 hq1 hq hx hδ
  · exact major_raw_bound_row4 hq1 hq hx hδ

end MajorRaw
