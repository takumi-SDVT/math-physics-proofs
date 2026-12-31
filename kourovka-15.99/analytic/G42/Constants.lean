import G42.Spec
import G42.SoundArith

/-!
# G42 Global Constants and Sound `log` Tables

All numerical constants and anchor tables here are verified by kernel `decide`
against the sound enclosures in `G42.SoundArith`.
-/

namespace G42

open Real

def S : ℕ := 10 ^ 12
def S_R : ℕ := 10 ^ 10
def S_E : ℕ := 10 ^ 14
def S_TINY : ℕ := 10 ^ 18
def EXP_P : ℕ := 10 ^ 24
def K_EXP : ℕ := 42

theorem S_pos : 0 < S := by decide
theorem S_R_pos : 0 < S_R := by decide
theorem S_E_pos : 0 < S_E := by decide
theorem EXP_P_pos : 0 < EXP_P := by decide

/-- O(1) kernel lookup in a 64-bit-packed `Nat` table. -/
def get64 (tbl i : ℕ) : ℕ := (tbl >>> (i * 64)) &&& ((1 <<< 64) - 1)

/-- O(1) kernel lookup in a 128-bit-packed `Nat` table. -/
def get128 (tbl i : ℕ) : ℕ := (tbl >>> (i * 128)) &&& ((1 <<< 128) - 1)

/-- Batch checker (from G31/A20). -/
def batch (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => batch f start k && f (start + k)

theorem batch_spec {f : ℕ → Bool} {a n : ℕ} (h : batch f a n = true)
    {i : ℕ} (lo : a ≤ i) (hi : i < a + n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ a + n by omega) with eq | lt
    · rw [eq]; exact h.2
    · exact ih h.1 lt

/-- Ceiling division `⌈a / b⌉`. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem div_le_cdiv (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (cdiv a b : ℝ) := by
  unfold cdiv
  have := ceil_ge a b hb
  simpa [Nat.add_sub_assoc (Nat.succ_le_of_lt hb)] using this

/-- `log 2` enclosure at scale `S = 10^12`. -/
def ln2Lo : ℕ := 693147180555
def ln2Hi : ℕ := 693147180565

theorem ln2_bounds :
    (ln2Lo : ℝ) / S ≤ Real.log 2 ∧ Real.log 2 ≤ (ln2Hi : ℝ) / S := by
  constructor
  · have h : 1 * EXP_P ≤ expLowerNeg EXP_P ln2Lo S K_EXP * 2 := by decide
    have h2 := le_log_div_of_expLowerNeg EXP_P 2 1 ln2Lo S K_EXP EXP_P_pos (by decide) (by decide) S_pos h
    simpa using h2
  · have h : 2 * EXP_P ≤ expLowerPos EXP_P ln2Hi S K_EXP * 1 := by decide
    have h2 := log_div_le_of_expLowerPos EXP_P 2 1 ln2Hi S K_EXP EXP_P_pos (by decide) (by decide) S_pos h
    simpa using h2

/-- Scaled `log(a / b)` upper bound via `2^e` reduction. -/
theorem log_div_le_scaled (a b e remHi uHi : ℕ)
    (ha : 0 < a) (hb : 0 < b)
    (hrem : a * EXP_P ≤ expLowerPos EXP_P remHi S K_EXP * (b * 2 ^ e))
    (hcomb : e * ln2Hi + remHi ≤ uHi) :
    Real.log ((a : ℝ) / b) ≤ (uHi : ℝ) / S := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h2e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hsplit : (a : ℝ) / b = (2 : ℝ) ^ e * ((a : ℝ) / (b * 2 ^ e : ℕ)) := by
    push_cast; field_simp
  rw [hsplit, Real.log_mul h2e.ne' (div_pos haR (by exact_mod_cast Nat.mul_pos hb (pow_pos (by decide) e))).ne',
      Real.log_pow]
  have h1 := log_div_le_of_expLowerPos EXP_P a (b * 2 ^ e) remHi S K_EXP EXP_P_pos ha
    (Nat.mul_pos hb (pow_pos (by decide) e)) S_pos hrem
  have h2 := ln2_bounds.2
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hc : ((e * ln2Hi + remHi : ℕ) : ℝ) ≤ (uHi : ℝ) := by exact_mod_cast hcomb
  push_cast at hc
  calc
    (e : ℝ) * Real.log 2 + Real.log ((a : ℝ) / (b * 2 ^ e : ℕ))
      ≤ (e : ℝ) * ((ln2Hi : ℝ) / S) + (remHi : ℝ) / S := by gcongr
    _ = ((e : ℝ) * (ln2Hi : ℝ) + (remHi : ℝ)) / S := by ring
    _ ≤ (uHi : ℝ) / S := div_le_div_of_nonneg_right hc hS.le

/-- Scaled `log(a / b)` lower bound via `2^e` reduction. -/
theorem le_log_div_scaled (a b e remLo uLo : ℕ)
    (ha : 0 < a) (hb : 0 < b)
    (hrem : (b * 2 ^ e) * EXP_P ≤ expLowerNeg EXP_P remLo S K_EXP * a)
    (hcomb : uLo ≤ e * ln2Lo + remLo) :
    (uLo : ℝ) / S ≤ Real.log ((a : ℝ) / b) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h2e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hsplit : (a : ℝ) / b = (2 : ℝ) ^ e * ((a : ℝ) / (b * 2 ^ e : ℕ)) := by
    push_cast; field_simp
  rw [hsplit, Real.log_mul h2e.ne' (div_pos haR (by exact_mod_cast Nat.mul_pos hb (pow_pos (by decide) e))).ne',
      Real.log_pow]
  have h1 := le_log_div_of_expLowerNeg EXP_P a (b * 2 ^ e) remLo S K_EXP EXP_P_pos ha
    (Nat.mul_pos hb (pow_pos (by decide) e)) S_pos hrem
  have h2 := ln2_bounds.1
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hc : (uLo : ℝ) ≤ ((e * ln2Lo + remLo : ℕ) : ℝ) := by exact_mod_cast hcomb
  push_cast at hc
  calc
    (uLo : ℝ) / S
      ≤ ((e : ℝ) * (ln2Lo : ℝ) + (remLo : ℝ)) / S := div_le_div_of_nonneg_right hc hS.le
    _ = (e : ℝ) * ((ln2Lo : ℝ) / S) + (remLo : ℝ) / S := by ring
    _ ≤ (e : ℝ) * Real.log 2 + Real.log ((a : ℝ) / (b * 2 ^ e : ℕ)) := by gcongr


def ln5150Lo : ℕ := 19802627292
def ln5150Hi : ℕ := 19802627298

theorem ln5150_rat_bounds :
    (ln5150Lo : ℝ) / S ≤ Real.log ((51 : ℝ) / 50) ∧
      Real.log ((51 : ℝ) / 50) ≤ (ln5150Hi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 51 50 0 19802627292 ln5150Lo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 51 50 0 19802627298 ln5150Hi (by decide) (by decide) (by decide) (by decide)


def log300kLo : ℕ := 12611537753547
def log300kHi : ℕ := 12611537753733

theorem log300k_rat_bounds :
    (log300kLo : ℝ) / S ≤ Real.log ((300000 : ℝ) / 1) ∧
      Real.log ((300000 : ℝ) / 1) ≤ (log300kHi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 300000 1 18 134888503557 log300kLo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 300000 1 18 134888503563 log300kHi (by decide) (by decide) (by decide) (by decide)


def log150kLo : ℕ := 11918390572992
def log150kHi : ℕ := 11918390573168

theorem log150k_rat_bounds :
    (log150kLo : ℝ) / S ≤ Real.log ((150000 : ℝ) / 1) ∧
      Real.log ((150000 : ℝ) / 1) ≤ (log150kHi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 150000 1 17 134888503557 log150kLo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 150000 1 17 134888503563 log150kHi (by decide) (by decide) (by decide) (by decide)


def log1200kLo : ℕ := 13997832114657
def log1200kHi : ℕ := 13997832114863

theorem log1200k_rat_bounds :
    (log1200kLo : ℝ) / S ≤ Real.log ((1200000 : ℝ) / 1) ∧
      Real.log ((1200000 : ℝ) / 1) ≤ (log1200kHi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 1200000 1 20 134888503557 log1200kLo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 1200000 1 20 134888503563 log1200kHi (by decide) (by decide) (by decide) (by decide)


def log3000kLo : ℕ := 14914122846523
def log3000kHi : ℕ := 14914122846743

theorem log3000k_rat_bounds :
    (log3000kLo : ℝ) / S ≤ Real.log ((3000000 : ℝ) / 1) ∧
      Real.log ((3000000 : ℝ) / 1) ≤ (log3000kHi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 3000000 1 21 358032054868 log3000kLo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 3000000 1 21 358032054878 log3000kHi (by decide) (by decide) (by decide) (by decide)


def log1500kLo : ℕ := 14220975665968
def log1500kHi : ℕ := 14220975666178

theorem log1500k_rat_bounds :
    (log1500kLo : ℝ) / S ≤ Real.log ((1500000 : ℝ) / 1) ∧
      Real.log ((1500000 : ℝ) / 1) ≤ (log1500kHi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 1500000 1 20 358032054868 log1500kLo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 1500000 1 20 358032054878 log1500kHi (by decide) (by decide) (by decide) (by decide)


def log12000kLo : ℕ := 16300417207633
def log12000kHi : ℕ := 16300417207873

theorem log12000k_rat_bounds :
    (log12000kLo : ℝ) / S ≤ Real.log ((12000000 : ℝ) / 1) ∧
      Real.log ((12000000 : ℝ) / 1) ≤ (log12000kHi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 12000000 1 23 358032054868 log12000kLo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 12000000 1 23 358032054878 log12000kHi (by decide) (by decide) (by decide) (by decide)


def log123MLo : ℕ := 18627694913204
def log123MHi : ℕ := 18627694913469

theorem log123M_rat_bounds :
    (log123MLo : ℝ) / S ≤ Real.log ((123000000 : ℝ) / 1) ∧
      Real.log ((123000000 : ℝ) / 1) ≤ (log123MHi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 123000000 1 26 605868218774 log123MLo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 123000000 1 26 605868218779 log123MHi (by decide) (by decide) (by decide) (by decide)


def L0Lo : ℕ := 83768532084541
def L0Hi : ℕ := 83768532085751

theorem L0_rat_bounds :
    (L0Lo : ℝ) / S ≤ Real.log ((2399999999999999999999999999999888579 : ℝ) / 1) ∧
      Real.log ((2399999999999999999999999999999888579 : ℝ) / 1) ≤ (L0Hi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 2399999999999999999999999999999888579 1 120 590870417941 L0Lo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 2399999999999999999999999999999888579 1 120 590870417951 L0Hi (by decide) (by decide) (by decide) (by decide)


def logX0Lo : ℕ := 74772003936517
def logX0Hi : ℕ := 74772003937592

theorem logX0_rat_bounds :
    (logX0Lo : ℝ) / S ≤ Real.log ((28799999999999999999999999999998662948 : ℝ) / 96900) ∧
      Real.log ((28799999999999999999999999999998662948 : ℝ) / 96900) ≤ (logX0Hi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 28799999999999999999999999999998662948 96900 107 605255617132 logX0Lo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 28799999999999999999999999999998662948 96900 107 605255617137 logX0Hi (by decide) (by decide) (by decide) (by decide)


def logVX0Lo : ℕ := 70166833750556
def logVX0Hi : ℕ := 70166833751576

theorem logVX0_rat_bounds :
    (logVX0Lo : ℝ) / S ≤ Real.log ((28799999999999999999999999999998662948 : ℝ) / 9690000) ∧
      Real.log ((28799999999999999999999999999998662948 : ℝ) / 9690000) ≤ (logVX0Hi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 28799999999999999999999999999998662948 9690000 101 158968514501 logVX0Lo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 28799999999999999999999999999998662948 9690000 101 158968514511 logVX0Hi (by decide) (by decide) (by decide) (by decide)


def logX4Lo : ℕ := 77469582837733
def logX4Hi : ℕ := 77469582838848

theorem logX4_rat_bounds :
    (logX4Lo : ℝ) / S ≤ Real.log ((59999999999999999999999999999997214475 : ℝ) / 13600) ∧
      Real.log ((59999999999999999999999999999997214475 : ℝ) / 13600) ≤ (logX4Hi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 59999999999999999999999999999997214475 13600 111 530245796128 logX4Lo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 59999999999999999999999999999997214475 13600 111 530245796133 logX4Hi (by decide) (by decide) (by decide) (by decide)


def log15Lo : ℕ := 2708050201086
def log15Hi : ℕ := 2708050201121

theorem log15_rat_bounds :
    (log15Lo : ℝ) / S ≤ Real.log ((15 : ℝ) / 1) ∧
      Real.log ((15 : ℝ) / 1) ≤ (log15Hi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 15 1 3 628608659421 log15Lo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 15 1 3 628608659426 log15Hi (by decide) (by decide) (by decide) (by decide)


def dfloorLo : ℕ := 2600691682764
def dfloorHi : ℕ := 2600691682799

theorem dfloor_rat_bounds :
    (dfloorLo : ℝ) / S ≤ Real.log ((27000 : ℝ) / 2004) ∧
      Real.log ((27000 : ℝ) / 2004) ≤ (dfloorHi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 27000 2004 3 521250141099 dfloorLo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 27000 2004 3 521250141104 dfloorHi (by decide) (by decide) (by decide) (by decide)


def log9_2004Lo : ℕ := 1502079394103
def log9_2004Hi : ℕ := 1502079394128

theorem log9_2004_rat_bounds :
    (log9_2004Lo : ℝ) / S ≤ Real.log ((9000 : ℝ) / 2004) ∧
      Real.log ((9000 : ℝ) / 2004) ≤ (log9_2004Hi : ℝ) / S := by
  constructor
  · simpa using le_log_div_scaled 9000 2004 2 115785032993 log9_2004Lo (by decide) (by decide) (by decide) (by decide)
  · simpa using log_div_le_scaled 9000 2004 2 115785032998 log9_2004Hi (by decide) (by decide) (by decide) (by decide)


theorem L0_bounds : (L0Lo : ℝ) / S ≤ L0 ∧ L0 ≤ (L0Hi : ℝ) / S := by
  have h := L0_rat_bounds
  have heq : ((2399999999999999999999999999999888579 : ℝ) / 1) = N0 := by unfold N0 N0Nat; norm_num
  rwa [heq] at h

theorem logX0_bounds : (logX0Lo : ℝ) / S ≤ Real.log X0 ∧ Real.log X0 ≤ (logX0Hi : ℝ) / S := by
  have h := logX0_rat_bounds
  have heq : ((28799999999999999999999999999998662948 : ℝ) / 96900) = X0 := by unfold X0 N0 N0Nat; norm_num
  rwa [heq] at h

theorem logVX0_bounds :
    (logVX0Lo : ℝ) / S ≤ Real.log (V * X0) ∧ Real.log (V * X0) ≤ (logVX0Hi : ℝ) / S := by
  have h := logVX0_rat_bounds
  have heq : ((28799999999999999999999999999998662948 : ℝ) / 9690000) = V * X0 := by unfold V X0 N0 N0Nat; norm_num
  rwa [heq] at h

theorem logX4_bounds : (logX4Lo : ℝ) / S ≤ Real.log X4 ∧ Real.log X4 ≤ (logX4Hi : ℝ) / S := by
  have h := logX4_rat_bounds
  have heq : ((59999999999999999999999999999997214475 : ℝ) / 13600) = X4 := by unfold X4 N0 N0Nat; norm_num
  rwa [heq] at h

theorem log15_bounds : (log15Lo : ℝ) / S ≤ Real.log 15 ∧ Real.log 15 ≤ (log15Hi : ℝ) / S := by
  simpa using log15_rat_bounds

theorem dfloor_ge : (dfloorLo : ℝ) / S ≤ Real.log (27 / (2004 / 1000)) := by
  have h := dfloor_rat_bounds.1
  have heq : ((27000 : ℝ) / 2004) = 27 / (2004 / 1000) := by norm_num
  rwa [heq] at h

/-- `R0 = L0^(7/2)` enclosure at scale `S = 10^12`. -/
def R0Lo : ℕ := 5380011054998021824
def R0Hi : ℕ := 5380011055270013541

theorem R0_bounds : (R0Lo : ℝ) / S ≤ R0 ∧ R0 ≤ (R0Hi : ℝ) / S := by
  unfold R0
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hL0 : 0 ≤ L0 := le_trans (by positivity) L0_bounds.1
  constructor
  · apply le_rpow_seven_halves hL0 (by positivity)
    have hnat : R0Lo ^ 2 * S ^ 5 ≤ L0Lo ^ 7 := by decide
    have hR : ((R0Lo : ℝ) / S) ^ 2 ≤ ((L0Lo : ℝ) / S) ^ 7 := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : (R0Lo : ℝ) ^ 2 * (S : ℝ) ^ 5 ≤ (L0Lo : ℝ) ^ 7 := by exact_mod_cast hnat
      nlinarith [pow_pos hS 2, show (S : ℝ) ^ 7 = (S : ℝ) ^ 5 * (S : ℝ) ^ 2 by ring]
    exact le_trans hR (pow_le_pow_left₀ (by positivity) L0_bounds.1 7)
  · apply rpow_seven_halves_le hL0 (by positivity)
    have hnat : L0Hi ^ 7 ≤ R0Hi ^ 2 * S ^ 5 := by decide
    have hR : ((L0Hi : ℝ) / S) ^ 7 ≤ ((R0Hi : ℝ) / S) ^ 2 := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : (L0Hi : ℝ) ^ 7 ≤ (R0Hi : ℝ) ^ 2 * (S : ℝ) ^ 5 := by exact_mod_cast hnat
      nlinarith [pow_pos hS 2, show (S : ℝ) ^ 7 = (S : ℝ) ^ 5 * (S : ℝ) ^ 2 by ring]
    exact le_trans (pow_le_pow_left₀ hL0 L0_bounds.2 7) hR

theorem R0_pos : 0 < R0 := lt_of_lt_of_le (by unfold R0Lo S; norm_num) R0_bounds.1


def logR0Lo : ℕ := 15498200986858
def logR0Hi : ℕ := 15498200987132

theorem logR0_bounds :
    (logR0Lo : ℝ) / S ≤ Real.log (R0) ∧ Real.log (R0) ≤ (logR0Hi : ℝ) / S := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  constructor
  · have h1 := le_log_div_scaled 5380011054998021824 1000000000000 22 248963014648 logR0Lo (by decide) (by decide) (by decide) (by decide)
    refine le_trans h1 (Real.log_le_log (by positivity) ?_)
    have hR := R0_bounds.1
    unfold R0Lo S at hR; push_cast; linarith
  · have h1 := log_div_le_scaled 5380011055270013541 1000000000000 22 248963014702 logR0Hi (by decide) (by decide) (by decide) (by decide)
    refine le_trans (Real.log_le_log (by linarith [R0_pos]) ?_) h1
    have hR := R0_bounds.2
    unfold R0Hi S at hR; push_cast; linarith


def log10R0Lo : ℕ := 17800786079834
def log10R0Hi : ℕ := 17800786080142

theorem log10R0_bounds :
    (log10R0Lo : ℝ) / S ≤ Real.log (10 * R0) ∧ Real.log (10 * R0) ≤ (log10R0Hi : ℝ) / S := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  constructor
  · have h1 := le_log_div_scaled 53800110549980218240 1000000000000 25 472106565959 log10R0Lo (by decide) (by decide) (by decide) (by decide)
    refine le_trans h1 (Real.log_le_log (by positivity) ?_)
    have hR := R0_bounds.1
    unfold R0Lo S at hR; push_cast; linarith
  · have h1 := log_div_le_scaled 53800110552700135410 1000000000000 25 472106566017 log10R0Hi (by decide) (by decide) (by decide) (by decide)
    refine le_trans (Real.log_le_log (by linarith [R0_pos]) ?_) h1
    have hR := R0_bounds.2
    unfold R0Hi S at hR; push_cast; linarith


def log40R0Lo : ℕ := 19187080440944
def log40R0Hi : ℕ := 19187080441272

theorem log40R0_bounds :
    (log40R0Lo : ℝ) / S ≤ Real.log (40 * R0) ∧ Real.log (40 * R0) ≤ (log40R0Hi : ℝ) / S := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  constructor
  · have h1 := le_log_div_scaled 215200442199920872960 1000000000000 27 472106565959 log40R0Lo (by decide) (by decide) (by decide) (by decide)
    refine le_trans h1 (Real.log_le_log (by positivity) ?_)
    have hR := R0_bounds.1
    unfold R0Lo S at hR; push_cast; linarith
  · have h1 := log_div_le_scaled 215200442210800541640 1000000000000 27 472106566017 log40R0Hi (by decide) (by decide) (by decide) (by decide)
    refine le_trans (Real.log_le_log (by linarith [R0_pos]) ?_) h1
    have hR := R0_bounds.2
    unfold R0Hi S at hR; push_cast; linarith


def logR0HalfLo : ℕ := 14805053806303
def logR0HalfHi : ℕ := 14805053806567

theorem logR0Half_bounds :
    (logR0HalfLo : ℝ) / S ≤ Real.log (R0 / 2) ∧ Real.log (R0 / 2) ≤ (logR0HalfHi : ℝ) / S := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  constructor
  · have h1 := le_log_div_scaled 5380011054998021824 2000000000000 21 248963014648 logR0HalfLo (by decide) (by decide) (by decide) (by decide)
    refine le_trans h1 (Real.log_le_log (by positivity) ?_)
    have hR := R0_bounds.1
    unfold R0Lo S at hR; push_cast; linarith
  · have h1 := log_div_le_scaled 5380011055270013541 2000000000000 21 248963014702 logR0HalfHi (by decide) (by decide) (by decide) (by decide)
    refine le_trans (Real.log_le_log (by linarith [R0_pos]) ?_) h1
    have hR := R0_bounds.2
    unfold R0Hi S at hR; push_cast; linarith


def log5R0Lo : ℕ := 17107638899279
def log5R0Hi : ℕ := 17107638899577

theorem log5R0_bounds :
    (log5R0Lo : ℝ) / S ≤ Real.log (5 * R0) ∧ Real.log (5 * R0) ≤ (log5R0Hi : ℝ) / S := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  constructor
  · have h1 := le_log_div_scaled 26900055274990109120 1000000000000 24 472106565959 log5R0Lo (by decide) (by decide) (by decide) (by decide)
    refine le_trans h1 (Real.log_le_log (by positivity) ?_)
    have hR := R0_bounds.1
    unfold R0Lo S at hR; push_cast; linarith
  · have h1 := log_div_le_scaled 26900055276350067705 1000000000000 24 472106566017 log5R0Hi (by decide) (by decide) (by decide) (by decide)
    refine le_trans (Real.log_le_log (by linarith [R0_pos]) ?_) h1
    have hR := R0_bounds.2
    unfold R0Hi S at hR; push_cast; linarith


def log4R0Lo : ℕ := 16884495347968
def log4R0Hi : ℕ := 16884495348262

theorem log4R0_bounds :
    (log4R0Lo : ℝ) / S ≤ Real.log (4 * R0) ∧ Real.log (4 * R0) ≤ (log4R0Hi : ℝ) / S := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  constructor
  · have h1 := le_log_div_scaled 21520044219992087296 1000000000000 24 248963014648 log4R0Lo (by decide) (by decide) (by decide) (by decide)
    refine le_trans h1 (Real.log_le_log (by positivity) ?_)
    have hR := R0_bounds.1
    unfold R0Lo S at hR; push_cast; linarith
  · have h1 := log_div_le_scaled 21520044221080054164 1000000000000 24 248963014702 log4R0Hi (by decide) (by decide) (by decide) (by decide)
    refine le_trans (Real.log_le_log (by linarith [R0_pos]) ?_) h1
    have hR := R0_bounds.2
    unfold R0Hi S at hR; push_cast; linarith


/-- `capBaseLo / S ≤ log(9 * (V * X0)^(1/3) / 2.004)`. -/
def capBaseLo : ℕ := 24891023977621

theorem capBase_le :
    (capBaseLo : ℝ) / S ≤ Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) := by
  have hVX0 : 0 < V * X0 := by unfold V X0 N0 N0Nat; norm_num
  have hsplit : 9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000) =
      (9000 / 2004 : ℝ) * (V * X0) ^ ((1 : ℝ) / 3) := by ring
  rw [hsplit, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hVX0 _).ne',
      Real.log_rpow hVX0]
  have h1 : (log9_2004Lo : ℝ) / S ≤ Real.log ((9000 : ℝ) / 2004) := log9_2004_rat_bounds.1
  have h2 : (logVX0Lo : ℝ) / S ≤ Real.log (V * X0) := logVX0_bounds.1
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hnat : capBaseLo * 3 ≤ log9_2004Lo * 3 + logVX0Lo := by decide
  have hcast : (capBaseLo : ℝ) * 3 ≤ (log9_2004Lo : ℝ) * 3 + (logVX0Lo : ℝ) := by exact_mod_cast hnat
  calc
    (capBaseLo : ℝ) / S ≤ (log9_2004Lo : ℝ) / S + (1 / 3 : ℝ) * ((logVX0Lo : ℝ) / S) := by
      rw [div_le_iff₀ hS]; linarith [div_mul_cancel₀ (log9_2004Lo : ℝ) hS.ne', div_mul_cancel₀ (logVX0Lo : ℝ) hS.ne']
    _ ≤ Real.log ((9000 : ℝ) / 2004) + (1 / 3 : ℝ) * Real.log (V * X0) := by linarith

/-- Script assertion: `log(9 * (V * X0)^(1/3) / (2.004 * 10 * R0)) > 6`. -/
theorem d0_at_R0_gt_6 :
    6 < Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / ((2004 / 1000 : ℝ) * (10 * R0))) := by
  have hVX0 : 0 < V * X0 := by unfold V X0 N0 N0Nat; norm_num
  have hnum : 0 < 9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000) := by
    have := Real.rpow_pos_of_pos hVX0 ((1 : ℝ) / 3); positivity
  have hsplit : 9 * (V * X0) ^ ((1 : ℝ) / 3) / ((2004 / 1000 : ℝ) * (10 * R0)) =
      (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) / (10 * R0) := by ring
  rw [hsplit, Real.log_div hnum.ne' (by linarith [R0_pos])]
  have h1 := capBase_le
  have h2 := log10R0_bounds.2
  have hchk : 6 * S + log10R0Hi < capBaseLo := by decide
  have hcast : (6 : ℝ) * S + log10R0Hi < capBaseLo := by exact_mod_cast hchk
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have : (6 : ℝ) < (capBaseLo : ℝ) / S - (log10R0Hi : ℝ) / S := by
    unfold capBaseLo log10R0Hi S; norm_num
  linarith

def sqrt10Lo : ℕ := 3162277660168

theorem sqrt10_ge : (sqrt10Lo : ℝ) / S ≤ Real.sqrt 10 := by
  apply le_sqrt_of_sq (by positivity)
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hnat : sqrt10Lo ^ 2 ≤ 10 * S ^ 2 := by decide
  exact_mod_cast hnat

def trHi : ℕ := 2880248342346

theorem tr_le : tr ≤ (trHi : ℝ) / S := by
  unfold tr
  have h2 := ln2_bounds.2
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hnat : 4 * ln2Hi * 103883 ≤ trHi * 100000 := by decide
  have hcast : (4 : ℝ) * ln2Hi * 103883 ≤ (trHi : ℝ) * 100000 := by exact_mod_cast hnat
  calc
    4 * Real.log 2 * (103883 / 100000)
      ≤ 4 * ((ln2Hi : ℝ) / S) * (103883 / 100000) := by linarith
    _ ≤ (trHi : ℝ) / S := by
      unfold ln2Hi trHi S; norm_num

def vx0NegSixthHi : ℕ := 8339791917513
def vx0NegThirdHi : ℕ := 69552130
def x0NegSixthHi : ℕ := 3870988503898
def x0NegThirdHi : ℕ := 14984552
def logVX0Pow32Hi : ℕ := 587757012571415
def logX0Pow32Hi : ℕ := 646559549145424
def vPow52Hi : ℕ := 10000000
def vPow176Hi : ℕ := 2154435
def vPow83Hi : ℕ := 4641589

theorem vx0_neg_sixth_le : (V * X0) ^ (-(1 : ℝ) / 6) ≤ (vx0NegSixthHi : ℝ) / S_TINY := by
  have hVX0 : 0 < V * X0 := by unfold V X0 N0 N0Nat; norm_num
  apply rpow_neg_one_sixth_le hVX0 (by unfold vx0NegSixthHi S_TINY; norm_num)
  have heq : V * X0 = (28799999999999999999999999999998662948 : ℝ) / 9690000 := by unfold V X0 N0 N0Nat; norm_num
  rw [heq, div_pow]
  have hnat : 9690000 * S_TINY ^ 6 ≤ 28799999999999999999999999999998662948 * vx0NegSixthHi ^ 6 := by decide
  have hcast : (9690000 : ℝ) * (S_TINY : ℝ) ^ 6 ≤ (28799999999999999999999999999998662948 : ℝ) * (vx0NegSixthHi : ℝ) ^ 6 := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < 9690000 * (S_TINY : ℝ) ^ 6 := by unfold S_TINY; positivity
  rw [div_mul_div_comm, one_le_div hden]
  exact hcast

theorem vx0_neg_third_le : (V * X0) ^ (-(1 : ℝ) / 3) ≤ (vx0NegThirdHi : ℝ) / S_TINY := by
  have hVX0 : 0 < V * X0 := by unfold V X0 N0 N0Nat; norm_num
  apply rpow_neg_one_third_le hVX0 (by unfold vx0NegThirdHi S_TINY; norm_num)
  have heq : V * X0 = (28799999999999999999999999999998662948 : ℝ) / 9690000 := by unfold V X0 N0 N0Nat; norm_num
  rw [heq, div_pow]
  have hnat : 9690000 * S_TINY ^ 3 ≤ 28799999999999999999999999999998662948 * vx0NegThirdHi ^ 3 := by decide
  have hcast : (9690000 : ℝ) * (S_TINY : ℝ) ^ 3 ≤ (28799999999999999999999999999998662948 : ℝ) * (vx0NegThirdHi : ℝ) ^ 3 := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < 9690000 * (S_TINY : ℝ) ^ 3 := by unfold S_TINY; positivity
  rw [div_mul_div_comm, one_le_div hden]
  exact hcast

theorem x0_neg_sixth_le : X0 ^ (-(1 : ℝ) / 6) ≤ (x0NegSixthHi : ℝ) / S_TINY := by
  have hX0 : 0 < X0 := by unfold X0 N0 N0Nat; norm_num
  apply rpow_neg_one_sixth_le hX0 (by unfold x0NegSixthHi S_TINY; norm_num)
  have heq : X0 = (28799999999999999999999999999998662948 : ℝ) / 96900 := by unfold X0 N0 N0Nat; norm_num
  rw [heq, div_pow]
  have hnat : 96900 * S_TINY ^ 6 ≤ 28799999999999999999999999999998662948 * x0NegSixthHi ^ 6 := by decide
  have hcast : (96900 : ℝ) * (S_TINY : ℝ) ^ 6 ≤ (28799999999999999999999999999998662948 : ℝ) * (x0NegSixthHi : ℝ) ^ 6 := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < 96900 * (S_TINY : ℝ) ^ 6 := by unfold S_TINY; positivity
  rw [div_mul_div_comm, one_le_div hden]
  exact hcast

theorem x0_neg_third_le : X0 ^ (-(1 : ℝ) / 3) ≤ (x0NegThirdHi : ℝ) / S_TINY := by
  have hX0 : 0 < X0 := by unfold X0 N0 N0Nat; norm_num
  apply rpow_neg_one_third_le hX0 (by unfold x0NegThirdHi S_TINY; norm_num)
  have heq : X0 = (28799999999999999999999999999998662948 : ℝ) / 96900 := by unfold X0 N0 N0Nat; norm_num
  rw [heq, div_pow]
  have hnat : 96900 * S_TINY ^ 3 ≤ 28799999999999999999999999999998662948 * x0NegThirdHi ^ 3 := by decide
  have hcast : (96900 : ℝ) * (S_TINY : ℝ) ^ 3 ≤ (28799999999999999999999999999998662948 : ℝ) * (x0NegThirdHi : ℝ) ^ 3 := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < 96900 * (S_TINY : ℝ) ^ 3 := by unfold S_TINY; positivity
  rw [div_mul_div_comm, one_le_div hden]
  exact hcast

theorem logVX0_pow32_le : (Real.log (V * X0)) ^ ((3 : ℝ) / 2) ≤ (logVX0Pow32Hi : ℝ) / S := by
  have hlo : 0 ≤ Real.log (V * X0) := le_trans (by positivity) logVX0_bounds.1
  apply rpow_three_halves_le hlo (by positivity)
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hnat : logVX0Hi ^ 3 ≤ logVX0Pow32Hi ^ 2 * S := by decide
  have hR : ((logVX0Hi : ℝ) / S) ^ 3 ≤ ((logVX0Pow32Hi : ℝ) / S) ^ 2 := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : (logVX0Hi : ℝ) ^ 3 ≤ (logVX0Pow32Hi : ℝ) ^ 2 * S := by exact_mod_cast hnat
    nlinarith [pow_pos hS 2, show (S : ℝ) ^ 3 = (S : ℝ) * (S : ℝ) ^ 2 by ring]
  exact le_trans (pow_le_pow_left₀ hlo logVX0_bounds.2 3) hR

theorem logX0_pow32_le : (Real.log X0) ^ ((3 : ℝ) / 2) ≤ (logX0Pow32Hi : ℝ) / S := by
  have hlo : 0 ≤ Real.log X0 := le_trans (by positivity) logX0_bounds.1
  apply rpow_three_halves_le hlo (by positivity)
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hnat : logX0Hi ^ 3 ≤ logX0Pow32Hi ^ 2 * S := by decide
  have hR : ((logX0Hi : ℝ) / S) ^ 3 ≤ ((logX0Pow32Hi : ℝ) / S) ^ 2 := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : (logX0Hi : ℝ) ^ 3 ≤ (logX0Pow32Hi : ℝ) ^ 2 * S := by exact_mod_cast hnat
    nlinarith [pow_pos hS 2, show (S : ℝ) ^ 3 = (S : ℝ) * (S : ℝ) ^ 2 by ring]
  exact le_trans (pow_le_pow_left₀ hlo logX0_bounds.2 3) hR

theorem v_pow52_le : V ^ ((5 : ℝ) / 2) ≤ (vPow52Hi : ℝ) / S := by
  apply rpow_five_halves_le (by unfold V; norm_num) (by positivity)
  unfold V vPow52Hi S; norm_num

theorem v_pow176_le : V ^ ((3 : ℝ) - 1 / 6) ≤ (vPow176Hi : ℝ) / S := by
  apply rpow_seventeen_sixths_le (by unfold V; norm_num) (by positivity)
  have hnat : S ^ 6 ≤ vPow176Hi ^ 6 * 100 ^ 17 := by decide
  have hcast : (S : ℝ) ^ 6 ≤ (vPow176Hi : ℝ) ^ 6 * (100 : ℝ) ^ 17 := by exact_mod_cast hnat
  unfold V
  rw [one_div_pow, div_pow, div_le_div_iff₀ (by positivity) (by unfold S; positivity)]
  linarith

theorem v_pow83_le : V ^ ((3 : ℝ) - 1 / 3) ≤ (vPow83Hi : ℝ) / S := by
  apply rpow_eight_thirds_le (by unfold V; norm_num) (by positivity)
  have hnat : S ^ 3 ≤ vPow83Hi ^ 3 * 100 ^ 8 := by decide
  have hcast : (S : ℝ) ^ 3 ≤ (vPow83Hi : ℝ) ^ 3 * (100 : ℝ) ^ 8 := by exact_mod_cast hnat
  unfold V
  rw [one_div_pow, div_pow, div_le_div_iff₀ (by positivity) (by unfold S; positivity)]
  linarith

def H0Hi : ℕ := 7481455688303787
def mhalfHi : ℕ := 3191539
def moneHi : ℕ := 39894233
def smallHHi : ℕ := 2324164776
def smallCubHi : ℕ := 20682953418787311082
def kappaHi : ℕ := 2011460360322
def LcR0Hi : ℕ := 41491790643259

theorem H0_le : H0 ≤ (H0Hi : ℝ) / S := by
  unfold H0 h
  have hVX0 : 0 < V * X0 := by unfold V X0 N0 N0Nat; norm_num
  have h1 := vx0_neg_sixth_le
  have h2 := vx0_neg_third_le
  have h3 := logVX0_pow32_le
  have h4 := logVX0_bounds.2
  have h5 := R0_bounds.2
  have h1p : 0 ≤ (V * X0) ^ (-(1 : ℝ) / 6) := Real.rpow_nonneg hVX0.le _
  have h2p : 0 ≤ (V * X0) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hVX0.le _
  have h3p : 0 ≤ (Real.log (V * X0)) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (le_trans (by positivity) logVX0_bounds.1) _
  have h4p : 0 ≤ Real.log (V * X0) := le_trans (by positivity) logVX0_bounds.1
  have hprod1 : (276 / 1000 : ℝ) * (V * X0) ^ (-(1 : ℝ) / 6) * (Real.log (V * X0)) ^ ((3 : ℝ) / 2) ≤
      (276 / 1000 : ℝ) * ((vx0NegSixthHi : ℝ) / S_TINY) * ((logVX0Pow32Hi : ℝ) / S) := by gcongr
  have hprod2 : 1234 * (V * X0) ^ (-(1 : ℝ) / 3) * Real.log (V * X0) ≤
      1234 * ((vx0NegThirdHi : ℝ) / S_TINY) * ((logVX0Hi : ℝ) / S) := by gcongr
  have hsum : (38 / 10 : ℝ) * (V * X0) ^ (-(1 : ℝ) / 6) +
      ((276 / 1000 : ℝ) * (V * X0) ^ (-(1 : ℝ) / 6) * (Real.log (V * X0)) ^ ((3 : ℝ) / 2) +
        1234 * (V * X0) ^ (-(1 : ℝ) / 3) * Real.log (V * X0)) ≤
      (38 / 10 : ℝ) * ((vx0NegSixthHi : ℝ) / S_TINY) +
      ((276 / 1000 : ℝ) * ((vx0NegSixthHi : ℝ) / S_TINY) * ((logVX0Pow32Hi : ℝ) / S) +
        1234 * ((vx0NegThirdHi : ℝ) / S_TINY) * ((logVX0Hi : ℝ) / S)) := by linarith
  have hmul : ((38 / 10 : ℝ) * (V * X0) ^ (-(1 : ℝ) / 6) +
      ((276 / 1000 : ℝ) * (V * X0) ^ (-(1 : ℝ) / 6) * (Real.log (V * X0)) ^ ((3 : ℝ) / 2) +
        1234 * (V * X0) ^ (-(1 : ℝ) / 3) * Real.log (V * X0))) * R0 ≤
      ((38 / 10 : ℝ) * ((vx0NegSixthHi : ℝ) / S_TINY) +
      ((276 / 1000 : ℝ) * ((vx0NegSixthHi : ℝ) / S_TINY) * ((logVX0Pow32Hi : ℝ) / S) +
        1234 * ((vx0NegThirdHi : ℝ) / S_TINY) * ((logVX0Hi : ℝ) / S))) * ((R0Hi : ℝ) / S) := by
    apply mul_le_mul hsum h5 R0_pos.le (by positivity)
  refine le_trans hmul ?_
  unfold vx0NegSixthHi vx0NegThirdHi logVX0Pow32Hi logVX0Hi R0Hi H0Hi S S_TINY
  norm_num

theorem mhalf_le : mhalf ≤ (mhalfHi : ℝ) / S := by
  unfold mhalf
  have h := v_pow52_le
  have hden : (0 : ℝ) < (5 / 2 : ℝ) * L1 := by unfold L1; norm_num
  calc
    V ^ ((5 : ℝ) / 2) / ((5 / 2 : ℝ) * L1)
      ≤ ((vPow52Hi : ℝ) / S) / ((5 / 2 : ℝ) * L1) := div_le_div_of_nonneg_right h hden.le
    _ ≤ (mhalfHi : ℝ) / S := by unfold vPow52Hi L1 mhalfHi S; norm_num

theorem mone_le : mone ≤ (moneHi : ℝ) / S := by
  unfold mone V L1 moneHi S; norm_num

theorem small_h_le : small_h ≤ (smallHHi : ℝ) / S := by
  unfold small_h
  have hX0 : 0 < X0 := by unfold X0 N0 N0Nat; norm_num
  have hV : (0 : ℝ) ≤ V := by unfold V; norm_num
  have h1 := logX0_pow32_le
  have h2 := x0_neg_sixth_le
  have h3 := v_pow176_le
  have h4 := logX0_bounds.2
  have h5 := x0_neg_third_le
  have h6 := v_pow83_le
  have h7 := R0_bounds.2
  have h1p : 0 ≤ (Real.log X0) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (le_trans (by positivity) logX0_bounds.1) _
  have h2p : 0 ≤ X0 ^ (-(1 : ℝ) / 6) := Real.rpow_nonneg hX0.le _
  have h3p : 0 ≤ V ^ ((3 : ℝ) - 1 / 6) := Real.rpow_nonneg hV _
  have h4p : 0 ≤ Real.log X0 := le_trans (by positivity) logX0_bounds.1
  have h5p : 0 ≤ X0 ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hX0.le _
  have h6p : 0 ≤ V ^ ((3 : ℝ) - 1 / 3) := Real.rpow_nonneg hV _
  have hd1 : (0 : ℝ) < ((3 : ℝ) - 1 / 6) * L1 := by unfold L1; norm_num
  have hd2 : (0 : ℝ) < ((3 : ℝ) - 1 / 3) * L1 := by unfold L1; norm_num
  have ht1 : ((276 / 1000 : ℝ) * (Real.log X0) ^ ((3 : ℝ) / 2) + 38 / 10) *
      X0 ^ (-(1 : ℝ) / 6) * V ^ ((3 : ℝ) - 1 / 6) / (((3 : ℝ) - 1 / 6) * L1) ≤
      ((276 / 1000 : ℝ) * ((logX0Pow32Hi : ℝ) / S) + 38 / 10) *
      ((x0NegSixthHi : ℝ) / S_TINY) * ((vPow176Hi : ℝ) / S) / (((3 : ℝ) - 1 / 6) * L1) := by
    gcongr
  have ht2 : 1234 * Real.log X0 * X0 ^ (-(1 : ℝ) / 3) * V ^ ((3 : ℝ) - 1 / 3) /
      (((3 : ℝ) - 1 / 3) * L1) ≤
      1234 * ((logX0Hi : ℝ) / S) * ((x0NegThirdHi : ℝ) / S_TINY) * ((vPow83Hi : ℝ) / S) /
      (((3 : ℝ) - 1 / 3) * L1) := by
    gcongr
  have hmul : R0 * (((276 / 1000 : ℝ) * (Real.log X0) ^ ((3 : ℝ) / 2) + 38 / 10) *
      X0 ^ (-(1 : ℝ) / 6) * V ^ ((3 : ℝ) - 1 / 6) / (((3 : ℝ) - 1 / 6) * L1) +
      1234 * Real.log X0 * X0 ^ (-(1 : ℝ) / 3) * V ^ ((3 : ℝ) - 1 / 3) /
      (((3 : ℝ) - 1 / 3) * L1)) ≤
      ((R0Hi : ℝ) / S) * (((276 / 1000 : ℝ) * ((logX0Pow32Hi : ℝ) / S) + 38 / 10) *
      ((x0NegSixthHi : ℝ) / S_TINY) * ((vPow176Hi : ℝ) / S) / (((3 : ℝ) - 1 / 6) * L1) +
      1234 * ((logX0Hi : ℝ) / S) * ((x0NegThirdHi : ℝ) / S_TINY) * ((vPow83Hi : ℝ) / S) /
      (((3 : ℝ) - 1 / 3) * L1)) := by
    apply mul_le_mul h7 (add_le_add ht1 ht2) (by positivity) (by positivity)
  refine le_trans hmul ?_
  unfold R0Hi logX0Pow32Hi x0NegSixthHi vPow176Hi logX0Hi x0NegThirdHi vPow83Hi L1 smallHHi S S_TINY
  norm_num

theorem small_cub_le : small_cub ≤ (smallCubHi : ℝ) / S := by
  unfold small_cub
  have hX0 : 0 < X0 := by unfold X0 N0 N0Nat; norm_num
  have htr : 0 ≤ tr := by unfold tr; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hXf : (0 : ℝ) ≤ Xfloor := by unfold Xfloor; positivity
  have hcub : (Xfloor * R0 / X0) ^ 3 ≤ (Xfloor * ((R0Hi : ℝ) / S) / X0) ^ 3 := by
    apply pow_le_pow_left₀ (by have := R0_pos; positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left R0_bounds.2 hXf) hX0.le
  have hmul : tr * ((300 : ℝ) ^ 3 + (Xfloor * R0 / X0) ^ 3) / (3 * L1) ≤
      ((trHi : ℝ) / S) * ((300 : ℝ) ^ 3 + (Xfloor * ((R0Hi : ℝ) / S) / X0) ^ 3) / (3 * L1) := by
    have hL1 : (0 : ℝ) < 3 * L1 := by unfold L1; norm_num
    have htrpos : (0 : ℝ) ≤ (trHi : ℝ) / S := by positivity
    have hbr : (0 : ℝ) ≤ (300 : ℝ) ^ 3 + (Xfloor * R0 / X0) ^ 3 := by have := R0_pos; positivity
    apply div_le_div_of_nonneg_right _ hL1.le
    exact mul_le_mul tr_le (add_le_add le_rfl hcub) hbr htrpos
  refine le_trans hmul ?_
  unfold trHi Xfloor R0Hi X0 N0 N0Nat L1 smallCubHi S
  norm_num

theorem kappa_pos : 0 < kappa := by
  unfold kappa
  have hnum : 0 < Real.log X4 + 4 / 10 := by
    have := logX4_bounds.1; unfold logX4Lo S at this; linarith
  have hden : 0 < Real.log X4 / 2 - Real.log 15 / 2 + 133258 / 100000 := by
    have h1 := logX4_bounds.1; have h2 := log15_bounds.2
    unfold logX4Lo S at h1; unfold log15Hi S at h2; linarith
  positivity

theorem kappa_le : kappa ≤ (kappaHi : ℝ) / S := by
  unfold kappa
  have hnum : Real.log X4 + 4 / 10 ≤ (logX4Hi : ℝ) / S + 4 / 10 := by linarith [logX4_bounds.2]
  have hden : (logX4Lo : ℝ) / S / 2 - (log15Hi : ℝ) / S / 2 + 133258 / 100000 ≤
      Real.log X4 / 2 - Real.log 15 / 2 + 133258 / 100000 := by
    linarith [logX4_bounds.1, log15_bounds.2]
  have hden_pos : 0 < (logX4Lo : ℝ) / S / 2 - (log15Hi : ℝ) / S / 2 + 133258 / 100000 := by
    unfold logX4Lo log15Hi S; norm_num
  have hdiv : (Real.log X4 + 4 / 10) / (Real.log X4 / 2 - Real.log 15 / 2 + 133258 / 100000) ≤
      ((logX4Hi : ℝ) / S + 4 / 10) / ((logX4Lo : ℝ) / S / 2 - (log15Hi : ℝ) / S / 2 + 133258 / 100000) := by
    apply div_le_div₀ (by unfold logX4Hi S; norm_num) hnum hden_pos hden
  have hmul : (Real.log X4 + 4 / 10) / (Real.log X4 / 2 - Real.log 15 / 2 + 133258 / 100000) *
      (100001 / 100000) ≤
      ((logX4Hi : ℝ) / S + 4 / 10) / ((logX4Lo : ℝ) / S / 2 - (log15Hi : ℝ) / S / 2 + 133258 / 100000) *
      (100001 / 100000) := by linarith
  refine le_trans hmul ?_
  unfold logX4Hi logX4Lo log15Hi kappaHi S; norm_num

theorem Lc_r0_le : Lc (rMesh 0) ≤ (LcR0Hi : ℝ) / S := by
  unfold Lc
  rw [rMesh_zero]
  have h1 : Real.log (410 * (300000 : ℝ)) ≤ (log123MHi : ℝ) / S := by
    have h := log123M_rat_bounds.2
    have heq : ((123000000 : ℝ) / 1) = 410 * 300000 := by norm_num
    rwa [heq] at h
  have hpos : 0 ≤ Real.log (410 * (300000 : ℝ)) + 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 410 * 300000); linarith
  have hmul : (Real.log (410 * (300000 : ℝ)) + 2) * kappa ≤
      ((log123MHi : ℝ) / S + 2) * ((kappaHi : ℝ) / S) :=
    mul_le_mul (by linarith) kappa_le kappa_pos.le (by positivity)
  refine le_trans hmul ?_
  unfold log123MHi kappaHi LcR0Hi S; norm_num

/-- Script assertion: `Q / Q0 > 20000`. -/
def QLoNat : ℕ := 8574929257125441

theorem Q_ge_QLoNat : (QLoNat : ℝ) ≤ Q := by
  unfold Q
  apply le_sqrt_of_sq (by positivity)
  have heq : X4 / 60 = (59999999999999999999999999999997214475 : ℝ) / 816000 := by unfold X4 N0 N0Nat; norm_num
  rw [heq, le_div_iff₀ (by norm_num)]
  have hnat : QLoNat ^ 2 * 816000 ≤ 59999999999999999999999999999997214475 := by decide
  exact_mod_cast hnat

theorem sieve_Q_div_Q0_gt_20000 : 20000 < Q / Q0 := by
  unfold Q0
  have hQ0pos : 0 < 205 * R0 := by linarith [R0_pos]
  rw [lt_div_iff₀ hQ0pos]
  have hQ := Q_ge_QLoNat
  have hR := R0_bounds.2
  have hcmp : (20000 : ℝ) * (205 * ((R0Hi : ℝ) / S)) < (QLoNat : ℝ) := by
    unfold R0Hi QLoNat S; norm_num
  linarith

/-- Script assertion: `0.6 * log(2 * Q) - log(2 * Q0) > 0`. -/
theorem sieve_rho_pos : 0 < (6 / 10 : ℝ) * Real.log (2 * Q) - Real.log (2 * Q0) := by
  have h1 : (37380766318324 : ℝ) / S ≤ Real.log (2 * Q) := by
    have h := le_log_div_scaled 17149858514250882 1 53 643965748909 37380766318324 (by decide) (by decide) (by decide) (by decide)
    refine le_trans h (Real.log_le_log (by positivity) ?_)
    have hQ := Q_ge_QLoNat
    unfold QLoNat at hQ; push_cast; norm_num at hQ ⊢; linarith
  have h2 : Real.log (2 * Q0) ≤ (21514358146878 : ℝ) / S := by
    have h := log_div_le_scaled 2205804532660705551810 1000000000000 31 26795549363 21514358146878 (by decide) (by decide) (by decide) (by decide)
    refine le_trans (Real.log_le_log (by unfold Q0; linarith [R0_pos]) ?_) h
    unfold Q0
    have hR := R0_bounds.2
    unfold R0Hi S at hR; push_cast; norm_num at hR ⊢; linarith
  have hcmp : (21514358146878 : ℝ) / S < (6 / 10 : ℝ) * ((37380766318324 : ℝ) / S) := by
    unfold S; norm_num
  linarith

/-- 128-entry anchor tables for `log((128 + j) / 128)`, `j = 0..127` at scale `S = 10^12`. -/
def anchLoTbl : ℕ := 40754070935709509328318144682633570765115204539239321341917318539631107652931403917609911438821448824210978899876624912243297945089901320517636058114897190242388995653471955284782109825583472603595619466818861115619153304391142732702104005141049146533834505888930947468685234935887510938992060927263393501751816959865107560159330635960995368937857926528124114542448349908066098456829890742475272587906167454341020591894272375588340714007725673510097812734161096511375086353407547863217238662819802999994530500820166704884002061010982294338110570391535379136021624844792599906270461716219973623485148464214490417932860354564454533098750937033114422927686241989374503791175373774130252482999963665429028929338177555402546985812483616288028086519614305565369616774549745108565160508990922630543564272211621730234462689322638207065774490138176663781140590449176445617411311553235332141793961070364830571905387374296521102516786977070701524621894949038181616725076162132380784667755417798877633247616787708833471000685484403152490321639365681242725985367824196461844288834200444321466541125130629862000503170845851631830799717366901534762476298937678411333589730774068001489466278794733768108340617569832039588755752585321331417311134006754124910277916182172165869541861878674703729561244664851563366243870275783131531759101762445556308155229990591437434801182199661026240906600177957463585357433311322420988583520474711334252947632063211615902871165495480604015938791513862167872513073480742243896499304350840669473588738525675421306755898957573183396235236997469722559094333854759493029540066781155619170801236674391986315935797700178818870088320438123251222946179234666513607901283243484518848806639482897151606881636961960422221153247217156159330851381444749246420667551512033100909510858057009242216226070316809997755577090009444681309123681466349132248923833928951962464746962602890408201172566179895829757584833714172500304948625802436758393456179410218832693514879026538897724252631315987352407288327322500170667668170356151035745590286593707777041064947386936966656716693015543633349967157151250421691055741815896448356953412728205655589940256444902683859022937567736024905327421477014253077557121404436128634159485407589414771666449936690568856617453745180680621686378665855450128294748681750896424797371275088786037292985894119733280896103115548019378233349309452852914160712642877379536816847442064320894814142748798454367487391068010925895650792964096
def anchHiTbl : ℕ := 40754070936241675502541032650195287713298396532224292627589005315517935719134319342489319582648212785569617637071608545865620594295933801221501602289597181510707224229321699288714252888775906178911896653596206919717275458905902671102508752631141488825849668746526638879788438491078763400887407190209098960389612974620465840518256034401767546781944086726714985013062349461471136533100627721713118794930421535500766107320282629582895101251588034269186170658138032119991523821432349899195465640394356233082325234667738895981921248260007081722889112902609823125206051058496234061592209097959610828193427660313756318290006020677189504392091713565147709597869566850706986862934690176686601002772783350038349862151027715380949461493782753498079550837616938740918719681129736074830167403919342298741639602506571042436342584259767882895101242689725910489686951801877146054045967817361328525604736291560880628404512922817079072714870496416681527117415971654120612335270787294318461344229186441948576983581167239025004302955729494219945764471767006913604595712337931727514345894158559146616469370902586905973413734283580793499777981845282869941284934714221454035007481965590119737137190912862322852188845211060639519753753832085775726021424557526146898389215656172494990457457944499847470723187466022908993272819053148212377532314431299746189932282541553821489445147222964276144709224905534521450733471090480003950191255219923437639697610549135239356149640864299825249533353419931267008999905087740458309122227977339247812008925110129760000115106333174642489405224982910439962616973949991104796070769029058843388558927981367934599978093384027930263593672659295429493844374651098090842149053839620399521151057915411326475012863642059488607754975230006492665170632537264463452353951246596104871175586200929643622045792422860110482935832083409740873452423612895664555038034974566598769533308183489951878297021047075368594953894700391242497155134761570931614715053348927307976342568450569881379459930075536059249772076983257220621397230712099212527325950182981321604127895565261891324324923065724337283333452381143967635016892929241298399224289112571678449863774193121571580385468321692503791384230744496831133769702741240861620570675942474996019519142307262377066242109717880089328337588754133781011072007687493663714523604577034422265913758576781303875315798154771348343476863661776699668385089988900713257709564016312485657054152234806956402422933373077774346072939823104

def anchLoOk (j : ℕ) : Bool :=
  decide (128 * EXP_P ≤ expLowerNeg EXP_P (get64 anchLoTbl j) S K_EXP * (128 + j))

def anchHiOk (j : ℕ) : Bool :=
  decide ((128 + j) * EXP_P ≤ expLowerPos EXP_P (get64 anchHiTbl j) S K_EXP * 128)

theorem anch_lo_0 : batch anchLoOk 0 32 = true := by decide
theorem anch_lo_1 : batch anchLoOk 32 32 = true := by decide
theorem anch_lo_2 : batch anchLoOk 64 32 = true := by decide
theorem anch_lo_3 : batch anchLoOk 96 32 = true := by decide

theorem anch_hi_0 : batch anchHiOk 0 32 = true := by decide
theorem anch_hi_1 : batch anchHiOk 32 32 = true := by decide
theorem anch_hi_2 : batch anchHiOk 64 32 = true := by decide
theorem anch_hi_3 : batch anchHiOk 96 32 = true := by decide

theorem anch_bounds (j : ℕ) (hj : j < 128) :
    (get64 anchLoTbl j : ℝ) / S ≤ Real.log (((128 + j : ℕ) : ℝ) / 128) ∧
      Real.log (((128 + j : ℕ) : ℝ) / 128) ≤ (get64 anchHiTbl j : ℝ) / S := by
  constructor
  · have hb : anchLoOk j = true := by
      by_cases h1 : j < 32
      · exact batch_spec anch_lo_0 (Nat.zero_le j) h1
      · by_cases h2 : j < 64
        · exact batch_spec anch_lo_1 (by omega) h2
        · by_cases h3 : j < 96
          · exact batch_spec anch_lo_2 (by omega) h3
          · exact batch_spec anch_lo_3 (by omega) hj
    have h := of_decide_eq_true hb
    exact le_log_div_of_expLowerNeg EXP_P (128 + j) 128 (get64 anchLoTbl j) S K_EXP
      EXP_P_pos (by omega) (by decide) S_pos h
  · have hb : anchHiOk j = true := by
      by_cases h1 : j < 32
      · exact batch_spec anch_hi_0 (Nat.zero_le j) h1
      · by_cases h2 : j < 64
        · exact batch_spec anch_hi_1 (by omega) h2
        · by_cases h3 : j < 96
          · exact batch_spec anch_hi_2 (by omega) h3
          · exact batch_spec anch_hi_3 (by omega) hj
    have h := of_decide_eq_true hb
    exact log_div_le_of_expLowerPos EXP_P (128 + j) 128 (get64 anchHiTbl j) S K_EXP
      EXP_P_pos (by omega) (by decide) S_pos h

/-- Compute `e ∈ {0..6}` such that `2^e * S ≤ x < 2^(e+1) * S` (for `S ≤ x < 128 * S`). -/
def log2Exp (x : ℕ) : ℕ :=
  if x < 2 * S then 0
  else if x < 4 * S then 1
  else if x < 8 * S then 2
  else if x < 16 * S then 3
  else if x < 32 * S then 4
  else if x < 64 * S then 5
  else 6

theorem log2Exp_spec {x : ℕ} (hlo : S ≤ x) (hhi : x < 128 * S) :
    2 ^ log2Exp x * S ≤ x ∧ x < 2 ^ (log2Exp x + 1) * S := by
  unfold log2Exp
  split_ifs <;> omega

/-- Computable sound upper bound on `S * log(x / S)` for `S ≤ x < 128 * S`. -/
def logUpperNat (x : ℕ) : ℕ :=
  let e := log2Exp x
  let q := 2 ^ e * S
  let k := ((x - q) * 128) / q
  let num := 128 * x - (128 + k) * q
  let den := (128 + k) * q
  let padeHi := cdiv (S * num * (6 * den + num)) (den * (6 * den + 4 * num))
  e * ln2Hi + get64 anchHiTbl k + padeHi

theorem logUpperNat_sound {r : ℝ} {x : ℕ}
    (hr : 0 < r) (hlo : S ≤ x) (hhi : x < 128 * S) (hru : r ≤ (x : ℝ) / S) :
    Real.log r ≤ (logUpperNat x : ℝ) / S := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hxpos : (0 : ℝ) < (x : ℝ) / S := lt_of_lt_of_le hr hru
  refine le_trans (Real.log_le_log hr hru) ?_
  unfold logUpperNat
  set e := log2Exp x
  set q := 2 ^ e * S
  set k := ((x - q) * 128) / q
  set num := 128 * x - (128 + k) * q
  set den := (128 + k) * q
  have hspec := log2Exp_spec hlo hhi
  have hq_pos : 0 < q := Nat.mul_pos (pow_pos (by decide) e) S_pos
  have hq_le : q ≤ x := hspec.1
  have hx_lt : x < 2 * q := by
    have h2 : x < 2 ^ (e + 1) * S := hspec.2
    have h3 : 2 ^ (e + 1) * S = 2 * q := by dsimp [q]; rw [pow_succ']; ring
    omega
  have hk_lt : k < 128 := by
    show ((x - q) * 128) / q < 128
    rw [Nat.div_lt_iff_lt_mul hq_pos]
    omega
  have hmul_le : (128 + k) * q ≤ 128 * x := by
    have hdiv : k * q ≤ (x - q) * 128 := Nat.div_mul_le_self ((x - q) * 128) q
    have : (128 + k) * q = 128 * q + k * q := by ring
    omega
  have h128k_pos : 0 < 128 + k := Nat.add_pos_left (by decide) k
  have hden_pos : 0 < den := Nat.mul_pos h128k_pos hq_pos
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hsplit : (x : ℝ) / S = (2 : ℝ) ^ e * (((128 + k : ℕ) : ℝ) / 128) * (1 + (num : ℝ) / den) := by
    have hnum_eq : (num : ℝ) = 128 * (x : ℝ) - ((128 + k : ℕ) : ℝ) * q := by
      unfold num
      rw [Nat.cast_sub hmul_le]
      push_cast; ring
    have hden_eq : (den : ℝ) = ((128 + k : ℕ) : ℝ) * q := by unfold den; push_cast; ring
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ e * S := by unfold q; push_cast; ring
    have h128k : ((128 + k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hnum_eq, hden_eq]
    field_simp [hS.ne', hqR.ne', h128k]
    rw [hq_eq]; ring
  rw [hsplit,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
  have h1 : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * ((ln2Hi : ℝ) / S) :=
    mul_le_mul_of_nonneg_left ln2_bounds.2 (Nat.cast_nonneg e)
  have h2 : Real.log (((128 + k : ℕ) : ℝ) / 128) ≤ (get64 anchHiTbl k : ℝ) / S :=
    (anch_bounds k hk_lt).2
  have h3 : Real.log (1 + (num : ℝ) / den) ≤
      (cdiv (S * num * (6 * den + num)) (den * (6 * den + 4 * num)) : ℝ) / S := by
    have hpade := log_one_add_le_pade (show (0 : ℝ) ≤ (num : ℝ) / den by positivity)
    have hcd := div_le_cdiv (S * num * (6 * den + num)) (den * (6 * den + 4 * num))
      (Nat.mul_pos hden_pos (by omega))
    have halg : (num : ℝ) / den * (6 + (num : ℝ) / den) / (6 + 4 * ((num : ℝ) / den)) =
        (((S * num * (6 * den + num) : ℕ) : ℝ) / ((den * (6 * den + 4 * num) : ℕ) : ℝ)) / S := by
      push_cast
      have h64 : (6 : ℝ) * den + 4 * num ≠ 0 := by positivity
      field_simp [hS.ne', hdenR.ne', h64]
    calc
      Real.log (1 + (num : ℝ) / den)
        ≤ (num : ℝ) / den * (6 + (num : ℝ) / den) / (6 + 4 * ((num : ℝ) / den)) := hpade
      _ = (((S * num * (6 * den + num) : ℕ) : ℝ) / ((den * (6 * den + 4 * num) : ℕ) : ℝ)) / S := halg
      _ ≤ (cdiv (S * num * (6 * den + num)) (den * (6 * den + 4 * num)) : ℝ) / S :=
          div_le_div_of_nonneg_right hcd hS.le
  push_cast at h2 ⊢
  calc
    (e : ℝ) * Real.log 2 + Real.log ((128 + (k : ℝ)) / 128) + Real.log (1 + (num : ℝ) / den)
      ≤ (e : ℝ) * ((ln2Hi : ℝ) / S) + (get64 anchHiTbl k : ℝ) / S +
          (cdiv (S * num * (6 * den + num)) (den * (6 * den + 4 * num)) : ℝ) / S := by linarith
    _ = ((e : ℝ) * (ln2Hi : ℝ) + (get64 anchHiTbl k : ℝ) +
          (cdiv (S * num * (6 * den + num)) (den * (6 * den + 4 * num)) : ℝ)) / S := by ring

/-- Computable sound lower bound on `S * log(x / S)` for `S ≤ x < 128 * S`. -/
def logLowerNat (x : ℕ) : ℕ :=
  let e := log2Exp x
  let q := 2 ^ e * S
  let k := ((x - q) * 128) / q
  let num := 128 * x - (128 + k) * q
  let den := (128 + k) * q
  let t1 := 12 * den ^ 3 - 6 * num * den ^ 2
  let t2 := 4 * num ^ 2 * den - 3 * num ^ 3
  let polyLo := (S * num * (t1 + t2)) / (12 * den ^ 4)
  e * ln2Lo + get64 anchLoTbl k + polyLo

theorem logLowerNat_sound {r : ℝ} {x : ℕ}
    (hlo : S ≤ x) (hhi : x < 128 * S) (hrl : (x : ℝ) / S ≤ r) :
    (logLowerNat x : ℝ) / S ≤ Real.log r := by
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hxpos : (0 : ℝ) < (x : ℝ) / S := div_pos (by exact_mod_cast lt_of_lt_of_le S_pos hlo) hS
  refine le_trans ?_ (Real.log_le_log hxpos hrl)
  unfold logLowerNat
  set e := log2Exp x
  set q := 2 ^ e * S
  set k := ((x - q) * 128) / q
  set num := 128 * x - (128 + k) * q
  set den := (128 + k) * q
  have hspec := log2Exp_spec hlo hhi
  have hq_pos : 0 < q := Nat.mul_pos (pow_pos (by decide) e) S_pos
  have hq_le : q ≤ x := hspec.1
  have hx_lt : x < 2 * q := by
    have h2 : x < 2 ^ (e + 1) * S := hspec.2
    have h3 : 2 ^ (e + 1) * S = 2 * q := by dsimp [q]; rw [pow_succ']; ring
    omega
  have hk_lt : k < 128 := by
    show ((x - q) * 128) / q < 128
    rw [Nat.div_lt_iff_lt_mul hq_pos]
    omega
  have hmul_le : (128 + k) * q ≤ 128 * x := by
    have hdiv : k * q ≤ (x - q) * 128 := Nat.div_mul_le_self ((x - q) * 128) q
    have : (128 + k) * q = 128 * q + k * q := by ring
    omega
  have hnum_le_q : num < q := by
    have hlt : (x - q) * 128 < (k + 1) * q := by
      have hlt0 := Nat.lt_div_mul_add (a := (x - q) * 128) hq_pos
      have hadd : ((x - q) * 128) / q * q + q = (k + 1) * q := by dsimp [k]; ring
      omega
    have h128x : 128 * x = 128 * q + (x - q) * 128 := by omega
    have h128k : (128 + k) * q + q = 128 * q + (k + 1) * q := by ring
    dsimp [num]
    omega
  have hnum_le_den : num ≤ den := by
    have hqd : q ≤ den := Nat.le_mul_of_pos_left q (Nat.add_pos_left (by decide) k)
    omega
  have h128k_pos : 0 < 128 + k := Nat.add_pos_left (by decide) k
  have hden_pos : 0 < den := Nat.mul_pos h128k_pos hq_pos
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hsplit : (x : ℝ) / S = (2 : ℝ) ^ e * (((128 + k : ℕ) : ℝ) / 128) * (1 + (num : ℝ) / den) := by
    have hnum_eq : (num : ℝ) = 128 * (x : ℝ) - ((128 + k : ℕ) : ℝ) * q := by
      unfold num
      rw [Nat.cast_sub hmul_le]
      push_cast; ring
    have hden_eq : (den : ℝ) = ((128 + k : ℕ) : ℝ) * q := by unfold den; push_cast; ring
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ e * S := by unfold q; push_cast; ring
    have h128k : ((128 + k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hnum_eq, hden_eq]
    field_simp [hS.ne', hqR.ne', h128k]
    rw [hq_eq]; ring
  rw [hsplit,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
  have h1 : (e : ℝ) * ((ln2Lo : ℝ) / S) ≤ (e : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left ln2_bounds.1 (Nat.cast_nonneg e)
  have h2 : (get64 anchLoTbl k : ℝ) / S ≤ Real.log (((128 + k : ℕ) : ℝ) / 128) :=
    (anch_bounds k hk_lt).1
  have ht1_le : 6 * num * den ^ 2 ≤ 12 * den ^ 3 := by
    have hA : num * den ^ 2 ≤ den ^ 3 := by
      calc num * den ^ 2 ≤ den * den ^ 2 := Nat.mul_le_mul_right (den ^ 2) hnum_le_den
        _ = den ^ 3 := by ring
    calc 6 * num * den ^ 2 = 6 * (num * den ^ 2) := by ring
      _ ≤ 6 * den ^ 3 := Nat.mul_le_mul_left 6 hA
      _ ≤ 12 * den ^ 3 := Nat.mul_le_mul_right (den ^ 3) (by decide)
  have ht2_le : 3 * num ^ 3 ≤ 4 * num ^ 2 * den := by
    have hA : num ^ 3 ≤ num ^ 2 * den := by
      calc num ^ 3 = num ^ 2 * num := by ring
        _ ≤ num ^ 2 * den := Nat.mul_le_mul_left (num ^ 2) hnum_le_den
    calc 3 * num ^ 3 ≤ 3 * (num ^ 2 * den) := Nat.mul_le_mul_left 3 hA
      _ ≤ 4 * (num ^ 2 * den) := Nat.mul_le_mul_right (num ^ 2 * den) (by decide)
      _ = 4 * num ^ 2 * den := by ring
  have h3 : (((S * num * ((12 * den ^ 3 - 6 * num * den ^ 2) + (4 * num ^ 2 * den - 3 * num ^ 3)) /
      (12 * den ^ 4) : ℕ) : ℝ) / S) ≤ Real.log (1 + (num : ℝ) / den) := by
    have hpoly := poly_le_log_one_add (show (0 : ℝ) ≤ (num : ℝ) / den by positivity)
    have hfl := floor_le (S * num * ((12 * den ^ 3 - 6 * num * den ^ 2) + (4 * num ^ 2 * den - 3 * num ^ 3)))
      (12 * den ^ 4) (Nat.mul_pos (by decide) (pow_pos hden_pos 4))
    have halg : (((S * num * ((12 * den ^ 3 - 6 * num * den ^ 2) + (4 * num ^ 2 * den - 3 * num ^ 3)) : ℕ) : ℝ) /
        ((12 * den ^ 4 : ℕ) : ℝ)) / S =
        (num : ℝ) / den - ((num : ℝ) / den) ^ 2 / 2 + ((num : ℝ) / den) ^ 3 / 3 - ((num : ℝ) / den) ^ 4 / 4 := by
      push_cast [Nat.cast_sub ht1_le, Nat.cast_sub ht2_le]
      field_simp [hS.ne', hdenR.ne']
      ring
    calc
      (((S * num * ((12 * den ^ 3 - 6 * num * den ^ 2) + (4 * num ^ 2 * den - 3 * num ^ 3)) /
          (12 * den ^ 4) : ℕ) : ℝ) / S)
        ≤ (((S * num * ((12 * den ^ 3 - 6 * num * den ^ 2) + (4 * num ^ 2 * den - 3 * num ^ 3)) : ℕ) : ℝ) /
            ((12 * den ^ 4 : ℕ) : ℝ)) / S := div_le_div_of_nonneg_right hfl hS.le
      _ = (num : ℝ) / den - ((num : ℝ) / den) ^ 2 / 2 + ((num : ℝ) / den) ^ 3 / 3 - ((num : ℝ) / den) ^ 4 / 4 := halg
      _ ≤ Real.log (1 + (num : ℝ) / den) := hpoly
  push_cast at h2 ⊢
  calc
    ((e : ℝ) * (ln2Lo : ℝ) + (get64 anchLoTbl k : ℝ) +
        (((S * num * ((12 * den ^ 3 - 6 * num * den ^ 2) + (4 * num ^ 2 * den - 3 * num ^ 3)) /
          (12 * den ^ 4) : ℕ) : ℝ))) / S
      = (e : ℝ) * ((ln2Lo : ℝ) / S) + (get64 anchLoTbl k : ℝ) / S +
          (((S * num * ((12 * den ^ 3 - 6 * num * den ^ 2) + (4 * num ^ 2 * den - 3 * num ^ 3)) /
            (12 * den ^ 4) : ℕ) : ℝ)) / S := by ring
    _ ≤ (e : ℝ) * Real.log 2 + Real.log ((128 + (k : ℝ)) / 128) + Real.log (1 + (num : ℝ) / den) := by
        linarith

end G42
