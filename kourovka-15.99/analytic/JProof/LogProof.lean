import JProof.LogTests
import JProof.Rounding
open Real
namespace Cert
theorem batch_spec {f : ℕ → Bool} {a n : ℕ} (h : batch f a n = true)
    {i : ℕ} (lo : a ≤ i) (hi : i < a+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ a+n by omega) with eq|lt
    · rw [eq]; exact h.2
    exact ih h.1 lt
theorem dp : 0 < D := by decide
theorem tp : 0 < T := by decide
theorem sp : 0 < scale := by decide

theorem expLow (l : ℕ) :
    (sqDown D (minus l) 100 : ℝ)/D ≤ exp (-(l:ℝ)/T) := by
  apply sq_le _ _ dp
  have hd := dp
  by_cases h : (D*l+(scale-1))/scale ≤ D
  · apply le_trans _ (add_one_le_exp _)
    unfold minus
    rw [Nat.cast_sub h]
    have e := ceil_ge (D*l) scale sp
    calc
      _ ≤ ((D:ℝ)-↑(D*l)/(scale:ℝ))/D :=
        div_le_div_of_nonneg_right (sub_le_sub_left e _) (by positivity)
      _ = _ := by
        have ht := tp
        unfold scale
        push_cast
        field_simp
        ring
  rw [minus,Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div]
  exact (exp_pos _).le

theorem expHigh (u : ℕ) :
    (sqDown D (plus u) 100 : ℝ)/D ≤ exp ((u:ℝ)/T) := by
  apply sq_bound _ _ dp
  have hd := dp
  rw [plus,Nat.cast_add]
  calc
    _ ≤ ((D:ℝ)+↑(D*u)/(scale:ℝ))/D :=
      div_le_div_of_nonneg_right (add_le_add_right (floor_le _ _ sp) _) (by positivity)
    _ = _ := by
      have ht := tp
      unfold scale
      push_cast
      field_simp
      ring

noncomputable def arg (j : ℕ) := (numer j : ℝ)/denom j
theorem log_bounds (j : ℕ) (hj : j ≤ 300) :
    (digit LL j : ℝ)/T ≤ log (arg j) ∧ log (arg j) ≤ (digit UU j : ℝ)/T := by
  have e := batch_spec logsOK (Nat.zero_le j) (by omega)
  rw [logTest,decide_eq_true_eq] at e
  have hn : 0 < numer j := by unfold numer; split <;> omega
  have hd : 0 < denom j := by unfold denom; split <;> omega
  have hd' := dp
  have h : 0 < arg j := by unfold arg; positivity
  constructor
  · apply neg_le_neg_iff.mp
    rw [← Real.log_inv,← exp_le_exp,exp_log (by positivity),← neg_div]
    apply le_trans _ (expLow _)
    rw [arg,inv_div,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (D:ℝ)]
    exact_mod_cast e.2.1
  rw [← exp_le_exp,exp_log h]
  apply le_trans _ (expHigh _)
  rw [arg,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (D:ℝ)]
  exact_mod_cast e.2.2
#print axioms log_bounds
