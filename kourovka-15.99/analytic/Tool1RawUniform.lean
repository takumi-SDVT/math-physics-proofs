import Errors
import Tool1RawHelpers

open Real

namespace Tool1Raw

/-- Exact lower threshold `Xmin` from `r12_major_lean_bound.py` (second part). -/
noncomputable def Xmin : ℝ := (12 * (2 * 10 ^ 24 - 9410) + 1499) * 0.12 / 969 / 4

/-- Exact global Tool 1 uniform raw error bound for `A17.Raw.err932N` with `T = 1e8 / q`,
    `|δ| ≤ 1.2e6 / q`, `1 ≤ q ≤ 300000`, `x ≥ Xmin`. -/
theorem tool1_raw_uniform {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    {x : ℝ} (hx : Xmin ≤ x)
    {δ : ℝ} (hδ : |δ| ≤ 1.2e6 / (q : ℝ))
    {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    Real.sqrt (q : ℝ) * A17.Raw.err932N q T δ x / Real.sqrt (Real.pi / 2) + (1e-12 : ℝ) <
      0.000099 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have hT_pos : 0 < T := by rw [hT]; positivity
  have hX7 : (7e20 : ℝ) ≤ Xmin := by unfold Xmin; norm_num
  have hx7 : (7e20 : ℝ) ≤ x := hX7.trans hx
  have hxpos : 0 < x := by linarith
  have h1 : A17.Raw.err932N q T δ x ≤ A17.Raw.errNew q T δ x :=
    err932N_le_errNew hT_pos hxpos
  have hsqpi : (1.253314 : ℝ) < Real.sqrt (Real.pi / 2) := sqrt_pi_div_two_gt
  have hsqpi_pos : 0 < Real.sqrt (Real.pi / 2) := by linarith
  have hmul : Real.sqrt (q : ℝ) * A17.Raw.err932N q T δ x / Real.sqrt (Real.pi / 2) ≤
      Real.sqrt (q : ℝ) * A17.Raw.errNew q T δ x / Real.sqrt (Real.pi / 2) := by
    gcongr
  have hsplit : Real.sqrt (q : ℝ) * A17.Raw.errNew q T δ x / Real.sqrt (Real.pi / 2) =
      (Real.sqrt (q : ℝ) * A17.Raw.E1b q T) / Real.sqrt x / Real.sqrt (Real.pi / 2) +
      Real.sqrt (q : ℝ) * (A17.Raw.E2b q T δ + A17.Raw.E0b q / x +
        A17.Raw.Vb q δ / (2 * Real.pi * (x * Real.sqrt x))) / Real.sqrt (Real.pi / 2) := by
    unfold A17.Raw.errNew
    ring
  have hE1q : Real.sqrt (q : ℝ) * A17.Raw.E1b q T ≤ 3372462 :=
    sqrt_q_mul_E1b_le hq1 hq hT
  have hsqX_lo : (27258651025.45 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hxpos.le]
    have hsq_Xmin : (27258651025.45 : ℝ) ^ 2 ≤ Xmin := by unfold Xmin; norm_num
    exact hsq_Xmin.trans hx
  have hdiv1 : (Real.sqrt (q : ℝ) * A17.Raw.E1b q T) / Real.sqrt x ≤
      3372462 / 27258651025.45 := by
    calc (Real.sqrt (q : ℝ) * A17.Raw.E1b q T) / Real.sqrt x
        ≤ 3372462 / Real.sqrt x := div_le_div_of_nonneg_right hE1q (Real.sqrt_nonneg x)
      _ ≤ 3372462 / 27258651025.45 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqX_lo
  have hdiv2 : (Real.sqrt (q : ℝ) * A17.Raw.E1b q T) / Real.sqrt x / Real.sqrt (Real.pi / 2) ≤
      3372462 / 27258651025.45 / 1.253314 := by
    calc (Real.sqrt (q : ℝ) * A17.Raw.E1b q T) / Real.sqrt x / Real.sqrt (Real.pi / 2)
        ≤ 3372462 / 27258651025.45 / Real.sqrt (Real.pi / 2) :=
          div_le_div_of_nonneg_right hdiv1 hsqpi_pos.le
      _ ≤ 3372462 / 27258651025.45 / 1.253314 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqpi.le
  have htail := tail_terms_joint_le hq1 hq hT hδ hx7
  have hfin : (3372462 : ℝ) / 27258651025.45 / 1.253314 + 4e-12 + 1e-12 < 0.000099 := by
    norm_num
  linarith

/-- Immediate corollary: `1 / 32` plus the Tool 1 raw error bound is strictly below `0.032`. -/
theorem tool1_raw_uniform_cap {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    {x : ℝ} (hx : Xmin ≤ x)
    {δ : ℝ} (hδ : |δ| ≤ 1.2e6 / (q : ℝ))
    {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    (1 / 32 : ℝ) +
      (Real.sqrt (q : ℝ) * A17.Raw.err932N q T δ x / Real.sqrt (Real.pi / 2) + (1e-12 : ℝ)) <
      0.032 := by
  have h := tool1_raw_uniform hq1 hq hx hδ hT
  linarith

end Tool1Raw
