import Errors

open Real

namespace Tool1Raw

/-! ### Part 1: Elementary transcendental and numerical helper bounds -/

lemma mul_exp_neg_antitone {c a b : ℝ} (ha : 0 < a) (hca : 1 ≤ c * a) (hab : a ≤ b) :
    b * Real.exp (-c * b) ≤ a * Real.exp (-c * a) := by
  have h1 : b / a ≤ Real.exp ((b - a) / a) := by
    have hba : b / a = (b - a) / a + 1 := by field_simp; ring
    rw [hba]
    exact Real.add_one_le_exp _
  have h2 : (b - a) / a ≤ c * (b - a) := by
    rw [div_le_iff₀ ha]
    nlinarith
  have h3 : b / a ≤ Real.exp (c * (b - a)) := h1.trans (Real.exp_le_exp.mpr h2)
  have h4 : b ≤ a * Real.exp (c * (b - a)) := by
    rwa [div_le_iff₀ ha, mul_comm] at h3
  have h5 : b * Real.exp (-c * b) ≤ a * Real.exp (c * (b - a)) * Real.exp (-c * b) :=
    mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have h6 : Real.exp (c * (b - a)) * Real.exp (-c * b) = Real.exp (-c * a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith [show a * Real.exp (c * (b - a)) * Real.exp (-c * b) = a * Real.exp (-c * a) by
    rw [mul_assoc, h6]]

lemma log_le_nat_mul_log_two_add {y : ℝ} (hy : 0 < y) (k : ℕ) :
    Real.log y ≤ (k : ℝ) * Real.log 2 + (y / (2 : ℝ) ^ k - 1) := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv : 0 < y / (2 : ℝ) ^ k := div_pos hy h2k
  have hsplit : Real.log y = (k : ℝ) * Real.log 2 + Real.log (y / (2 : ℝ) ^ k) := by
    rw [Real.log_div hy.ne' h2k.ne', Real.log_pow]
    ring
  linarith [Real.log_le_sub_one_of_pos hdiv]

lemma log_ten_div_23_gt : (1.466294 : ℝ) < Real.log (10 / 2.3) := by
  have h1 : (10 : ℝ) / 2.3 = (2 : ℝ) ^ 2 / (23 / 25) := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  have h2 : Real.log (23 / 25 : ℝ) ≤ 23 / 25 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 := Real.log_two_gt_d9
  push_cast
  linarith

lemma log_ten_div_3_gt : (1.18 : ℝ) < Real.log (10 / 3) := by
  have h1 : (10 : ℝ) / 3 = (2 : ℝ) ^ 2 / (6 / 5) := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  have h2 : Real.log (6 / 5 : ℝ) ≤ 6 / 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 := Real.log_two_gt_d9
  push_cast
  linarith

lemma sqrt_pi_div_two_gt : (1.253314 : ℝ) < Real.sqrt (Real.pi / 2) := by
  rw [Real.lt_sqrt (by norm_num)]
  have hpi := Real.pi_gt_d6
  linarith

/-! ### Part 2: Positivity, monotonicity, and general-T q = 1 zeta branch dominance -/

lemma BP_eq_pow (q : ℕ) (T : ℝ) :
    A17.Raw.BP q T = 1400 * (q : ℝ) ^ 9 * ((q : ℝ) + 1) * (|T| + 22) * (1.25 * (|T| + 11)) ^ 10 := by
  unfold A17.Raw.BP
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma BP_pos {q : ℕ} (hq : 1 ≤ q) (T : ℝ) : 0 < A17.Raw.BP q T := by
  rw [BP_eq_pow]
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  positivity

lemma BPz2_pos (T : ℝ) : 0 < A17.Raw.BPz2 T := by
  unfold A17.Raw.BPz2
  positivity

lemma BPz2_le_BP_one (T : ℝ) : A17.Raw.BPz2 T ≤ A17.Raw.BP 1 T := by
  rw [BP_eq_pow]
  unfold A17.Raw.BPz2
  set a : ℝ := |T| + 11
  have ha : 11 ≤ a := by simp only [a]; linarith [abs_nonneg T]
  have h22 : |T| + 22 = a + 11 := by simp only [a]; ring
  rw [h22]
  have hb_pow : a ^ 2 ≤ (1.25 * a) ^ 7 := by
    have h1 : (1 : ℝ) ≤ (1.25 * a) ^ 5 := one_le_pow₀ (by linarith)
    have h2 : a ^ 2 ≤ (1.25 * a) ^ 2 := by nlinarith
    calc a ^ 2 ≤ (1.25 * a) ^ 2 * 1 := by linarith
      _ ≤ (1.25 * a) ^ 2 * (1.25 * a) ^ 5 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1.25 * a) ^ 7 := by ring
  have hterm2 : 20 * (a + 11) ^ 3 * (1.25 * a) ^ 2 ≤ 80 * (a + 11) * (1.25 * a) ^ 9 := by
    have hsq : (a + 11) ^ 2 ≤ 4 * a ^ 2 := by nlinarith
    calc 20 * (a + 11) ^ 3 * (1.25 * a) ^ 2
        = 20 * (a + 11) * (a + 11) ^ 2 * (1.25 * a) ^ 2 := by ring
      _ ≤ 20 * (a + 11) * (4 * a ^ 2) * (1.25 * a) ^ 2 := by gcongr
      _ = 80 * (a + 11) * a ^ 2 * (1.25 * a) ^ 2 := by ring
      _ ≤ 80 * (a + 11) * (1.25 * a) ^ 7 * (1.25 * a) ^ 2 := by gcongr
      _ = 80 * (a + 11) * (1.25 * a) ^ 9 := by ring
  have hmain : (9280 : ℝ) ≤ 3500 * a := by linarith
  have hrhs : 1400 * ((1 : ℕ) : ℝ) ^ 9 * (((1 : ℕ) : ℝ) + 1) * (a + 11) * (1.25 * a) ^ 10
      = 3500 * a * (a + 11) * (1.25 * a) ^ 9 := by push_cast; ring
  rw [hrhs]
  have hpos : 0 ≤ (a + 11) * (1.25 * a) ^ 9 := by positivity
  nlinarith

lemma BP_mono_q {q Q : ℕ} (hq : 1 ≤ q) (hQ : q ≤ Q) (T : ℝ) :
    A17.Raw.BP q T ≤ A17.Raw.BP Q T := by
  rw [BP_eq_pow, BP_eq_pow]
  have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  gcongr

lemma BP_ge_one {q : ℕ} (hq : 1 ≤ q) (T : ℝ) : (1 : ℝ) ≤ A17.Raw.BP q T / 0.355 := by
  have h1 : A17.Raw.BP 1 T ≤ A17.Raw.BP q T := BP_mono_q (le_refl 1) hq T
  have h2 : (1 : ℝ) ≤ A17.Raw.BP 1 T / 0.355 := by
    rw [BP_eq_pow]
    have h22 : (22 : ℝ) ≤ |T| + 22 := by linarith [abs_nonneg T]
    have h11 : (1 : ℝ) ≤ 1.25 * (|T| + 11) := by linarith [abs_nonneg T]
    have h10 : (1 : ℝ) ≤ (1.25 * (|T| + 11)) ^ 10 := one_le_pow₀ h11
    have hprod : (22 : ℝ) ≤ (|T| + 22) * (1.25 * (|T| + 11)) ^ 10 := by nlinarith
    have hnum : (2800 * 22 : ℝ) ≤
        1400 * ((1 : ℕ) : ℝ) ^ 9 * (((1 : ℕ) : ℝ) + 1) * (|T| + 22) * (1.25 * (|T| + 11)) ^ 10 := by
      push_cast; nlinarith
    rw [le_div_iff₀ (by norm_num)]
    linarith
  linarith [div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 0.355)]

lemma thetaD_pos (δ : ℝ) : 0 < A17.Raw.thetaD δ := by
  unfold A17.Raw.thetaD
  positivity

lemma DN_one_gt_three : (3 : ℝ) < A17.Raw.DN 1 := by
  unfold A17.Raw.DN
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  have : (Real.exp 1) ^ 3 < (2.719 : ℝ) ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  norm_num at this ⊢
  linarith

lemma DN_mono {q Q : ℕ} (hq : 1 ≤ q) (hQ : q ≤ Q) : A17.Raw.DN q ≤ A17.Raw.DN Q := by
  unfold A17.Raw.DN
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  apply Real.log_le_log (by positivity)
  gcongr

lemma DN_add_37_pos {q : ℕ} (hq : 1 ≤ q) : 0 < A17.Raw.DN q + 37 := by
  have h1 : A17.Raw.DN 1 ≤ A17.Raw.DN q := DN_mono (le_refl 1) hq
  linarith [DN_one_gt_three]

lemma Vz_le_Vb_one (δ : ℝ) : A17.Raw.Vz δ ≤ A17.Raw.Vb 1 δ := by
  unfold A17.Raw.Vz A17.Raw.Vb
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hth : 0 < A17.Raw.thetaD δ := thetaD_pos δ
  have hdn : (40 : ℝ) ≤ A17.Raw.DN 1 + 37 := by linarith [DN_one_gt_three]
  gcongr

lemma rhoB_lt_one : A17.Raw.rhoB < 1 := by
  unfold A17.Raw.rhoB
  rw [Real.exp_lt_one_iff]
  norm_num

lemma rhoA_lt_one (δ : ℝ) : A17.Raw.rhoA δ < 1 := by
  unfold A17.Raw.rhoA
  rw [Real.exp_lt_one_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < Real.pi * (|δ| + 1) := by positivity
  have hnum : (0 : ℝ) < 1.93 * 4.4 / (Real.pi * (|δ| + 1)) := div_pos (by norm_num) hden
  linarith

lemma EB_nonneg {T0 : ℝ} (hT : 0 ≤ T0) : 0 ≤ A17.Raw.EB T0 := by
  unfold A17.Raw.EB
  positivity

lemma EA_nonneg (T0 δ : ℝ) : 0 ≤ A17.Raw.EA T0 δ := by
  unfold A17.Raw.EA
  split_ifs
  · exact le_refl 0
  · positivity

lemma ZL_nonneg {q : ℕ} (hq : 1 ≤ q) (T0 : ℝ) : 0 ≤ A17.Raw.ZL q T0 := by
  unfold A17.Raw.ZL
  exact div_nonneg (Real.log_nonneg (BP_ge_one hq _)) (by linarith [log_ten_div_23_gt])

lemma Z3_nonneg {q : ℕ} (hq : 1 ≤ q) (T0 : ℝ) : 0 ≤ A17.Raw.Z3 q T0 := by
  unfold A17.Raw.Z3
  exact div_nonneg (Real.log_nonneg (BP_ge_one hq _)) (by linarith [log_ten_div_3_gt])

lemma c3_nonneg {T0 : ℝ} (hT : 0 < T0) : 0 ≤ A17.Raw.c3 T0 := by
  unfold A17.Raw.c3
  have hlog3 : 0 < Real.log (10 / 3) := by linarith [log_ten_div_3_gt]
  positivity

lemma E0b_nonneg {q : ℕ} (hq : 1 ≤ q) : 0 ≤ A17.Raw.E0b q := by
  unfold A17.Raw.E0b
  have hlog3 : 0 < Real.log (10 / 3) := by linarith [log_ten_div_3_gt]
  exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (BP_ge_one hq _)) hlog3.le)

lemma Vb_nonneg {q : ℕ} (hq : 1 ≤ q) (δ : ℝ) : 0 ≤ A17.Raw.Vb q δ := by
  unfold A17.Raw.Vb
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hth : 0 < A17.Raw.thetaD δ := thetaD_pos δ
  have hdn : 0 < A17.Raw.DN q + 37 := DN_add_37_pos hq
  positivity

lemma errZ_le_errNew_one {T0 δ x : ℝ} (hT : 0 < T0) (hx : 0 < x) :
    A17.Raw.errZ T0 δ x ≤ A17.Raw.errNew 1 T0 δ x := by
  unfold A17.Raw.errZ A17.Raw.errNew
  have hlog23 : 0 < Real.log (10 / 2.3) := by linarith [log_ten_div_23_gt]
  have hlog3 : 0 < Real.log (10 / 3) := by linarith [log_ten_div_3_gt]
  have hZL : A17.Raw.ZLg A17.Raw.BPz2 T0 ≤ A17.Raw.ZL 1 T0 := by
    unfold A17.Raw.ZLg A17.Raw.ZL
    apply div_le_div_of_nonneg_right _ hlog23.le
    apply Real.log_le_log (div_pos (BPz2_pos _) (by norm_num))
    exact div_le_div_of_nonneg_right (BPz2_le_BP_one _) (by norm_num)
  have hZ3_T : A17.Raw.Z3g A17.Raw.BPz2 T0 ≤ A17.Raw.Z3 1 T0 := by
    unfold A17.Raw.Z3g A17.Raw.Z3
    apply div_le_div_of_nonneg_right _ hlog3.le
    apply Real.log_le_log (div_pos (BPz2_pos _) (by norm_num))
    exact div_le_div_of_nonneg_right (BPz2_le_BP_one _) (by norm_num)
  have hZ3_0 : 112 * A17.Raw.Z3g A17.Raw.BPz2 0 ≤ A17.Raw.E0b 1 := by
    unfold A17.Raw.Z3g A17.Raw.E0b
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div_of_nonneg_right _ hlog3.le
    apply Real.log_le_log (div_pos (BPz2_pos _) (by norm_num))
    exact div_le_div_of_nonneg_right (BPz2_le_BP_one _) (by norm_num)
  have hc3 : A17.Raw.c3g 10 T0 ≤ A17.Raw.c3 T0 := by
    unfold A17.Raw.c3g A17.Raw.c3
    gcongr
    norm_num
  have hE2 : A17.Raw.E2g A17.Raw.BPz2 10 T0 (A17.Raw.EB T0) (A17.Raw.EA T0 δ)
      A17.Raw.rhoB (A17.Raw.rhoA δ) ≤ A17.Raw.E2b 1 T0 δ := by
    unfold A17.Raw.E2g A17.Raw.E2b
    have h1rB : 0 < 1 - A17.Raw.rhoB := sub_pos.mpr rhoB_lt_one
    have h1rA : 0 < 1 - A17.Raw.rhoA δ := sub_pos.mpr (rhoA_lt_one δ)
    have hEB : 0 ≤ A17.Raw.EB T0 := EB_nonneg hT.le
    have hEA : 0 ≤ A17.Raw.EA T0 δ := EA_nonneg T0 δ
    gcongr
  have hE1 : A17.Raw.E1g A17.Raw.BPz2 T0 (2 * Real.pi * 0.6647) (2 * Real.pi * 0.1707) ≤
      A17.Raw.E1b 1 T0 := by
    unfold A17.Raw.E1g A17.Raw.E1b
    apply mul_le_mul_of_nonneg_right hZL
    positivity
  have hV : A17.Raw.Vz δ ≤ A17.Raw.Vb 1 δ := Vz_le_Vb_one δ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  gcongr

lemma err932N_le_errNew {q : ℕ} {T0 δ x : ℝ} (hT : 0 < T0) (hx : 0 < x) :
    A17.Raw.err932N q T0 δ x ≤ A17.Raw.errNew q T0 δ x := by
  unfold A17.Raw.err932N
  split_ifs with h1
  · subst h1
    exact errZ_le_errNew_one hT hx
  · exact le_refl _

/-! ### Part 3: Joint q * T = 10^8 bounds for BP, ZL, Z3, Jl, and √q * E1b -/

lemma BP_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    A17.Raw.BP q (T + 3.48) ≤ 2800 * 107644000 * (1.25 * 104344000) ^ 10 := by
  rw [BP_eq_pow]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq_le : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hT_pos : 0 < T := by rw [hT]; positivity
  have hT_abs : |T + 3.48| = T + 3.48 := abs_of_pos (by linarith)
  rw [hT_abs]
  have hqT : (q : ℝ) * T = 1e8 := by
    rw [hT]
    field_simp [hq_pos.ne']
  have hq1_le : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by linarith
  have h1 : 1400 * (q : ℝ) ^ 9 * ((q : ℝ) + 1) * (T + 3.48 + 22) * (1.25 * (T + 3.48 + 11)) ^ 10 ≤
      2800 * (q : ℝ) ^ 10 * (T + 25.48) * (1.25 * (T + 14.48)) ^ 10 := by
    have hcoef : 1400 * (q : ℝ) ^ 9 * ((q : ℝ) + 1) ≤ 2800 * (q : ℝ) ^ 10 := by
      calc 1400 * (q : ℝ) ^ 9 * ((q : ℝ) + 1)
          ≤ 1400 * (q : ℝ) ^ 9 * (2 * (q : ℝ)) := by gcongr
        _ = 2800 * (q : ℝ) ^ 10 := by ring
    have heq1 : T + 3.48 + 22 = T + 25.48 := by ring
    have heq2 : T + 3.48 + 11 = T + 14.48 := by ring
    rw [heq1, heq2]
    gcongr
  have hident : 2800 * (q : ℝ) ^ 10 * (T + 25.48) * (1.25 * (T + 14.48)) ^ 10 =
      (2800 / (q : ℝ)) * ((q : ℝ) * T + 25.48 * (q : ℝ)) *
        (1.25 * ((q : ℝ) * T + 14.48 * (q : ℝ))) ^ 10 := by
    field_simp [hq_pos.ne']
  have h2800 : 2800 / (q : ℝ) ≤ 2800 := div_le_self (by norm_num) hq_ge1
  have hA : (q : ℝ) * T + 25.48 * (q : ℝ) ≤ 107644000 := by linarith
  have hB : 1.25 * ((q : ℝ) * T + 14.48 * (q : ℝ)) ≤ 1.25 * 104344000 := by linarith
  calc 1400 * (q : ℝ) ^ 9 * ((q : ℝ) + 1) * (T + 3.48 + 22) * (1.25 * (T + 3.48 + 11)) ^ 10
      ≤ 2800 * (q : ℝ) ^ 10 * (T + 25.48) * (1.25 * (T + 14.48)) ^ 10 := h1
    _ = (2800 / (q : ℝ)) * ((q : ℝ) * T + 25.48 * (q : ℝ)) *
          (1.25 * ((q : ℝ) * T + 14.48 * (q : ℝ))) ^ 10 := hident
    _ ≤ 2800 * 107644000 * (1.25 * 104344000) ^ 10 := by
          have hA0 : 0 ≤ (q : ℝ) * T + 25.48 * (q : ℝ) := by positivity
          have hB0 : 0 ≤ 1.25 * ((q : ℝ) * T + 14.48 * (q : ℝ)) := by positivity
          gcongr

lemma log_BP_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    Real.log (A17.Raw.BP q (T + 3.48) / 0.355) ≤ 214.3424 := by
  have hBP := BP_joint_le hq1 hq hT
  have hYpos : 0 < 2800 * 107644000 * (1.25 * 104344000 : ℝ) ^ 10 / 0.355 := by positivity
  have hlog_mono : Real.log (A17.Raw.BP q (T + 3.48) / 0.355) ≤
      Real.log (2800 * 107644000 * (1.25 * 104344000 : ℝ) ^ 10 / 0.355) := by
    apply Real.log_le_log (div_pos (BP_pos hq1 _) (by norm_num))
    exact div_le_div_of_nonneg_right hBP (by norm_num)
  have hstep := log_le_nat_mul_log_two_add hYpos 309
  have h2pow : (2 : ℝ) ^ 309 = (2 : ℝ) ^ 100 * (2 : ℝ) ^ 100 * (2 : ℝ) ^ 109 := by
    rw [← pow_add, ← pow_add]
  have hr : 2800 * 107644000 * (1.25 * 104344000 : ℝ) ^ 10 / 0.355 / (2 : ℝ) ^ 309 - 1 ≤
      0.159915 := by
    rw [h2pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have hmul : (309 : ℝ) * Real.log 2 ≤ 309 * 0.6931471808 := by linarith
  have hfinal : (309 : ℝ) * Real.log 2 +
      (2800 * 107644000 * (1.25 * 104344000 : ℝ) ^ 10 / 0.355 / (2 : ℝ) ^ 309 - 1) ≤ 214.3424 :=
    (add_le_add hmul hr).trans (by norm_num)
  exact hlog_mono.trans (hstep.trans hfinal)

lemma ZL_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    A17.Raw.ZL q T ≤ 214.3424 / 1.466294 := by
  unfold A17.Raw.ZL
  have hnum := log_BP_joint_le hq1 hq hT
  have hden := log_ten_div_23_gt
  calc Real.log (A17.Raw.BP q (T + 3.48) / 0.355) / Real.log (10 / 2.3)
      ≤ 214.3424 / Real.log (10 / 2.3) := div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ 214.3424 / 1.466294 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden.le

lemma Z3_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    A17.Raw.Z3 q T ≤ 183 := by
  unfold A17.Raw.Z3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have hT_pos : 0 < T := by rw [hT]; positivity
  have hBP_le : A17.Raw.BP q T ≤ A17.Raw.BP q (T + 3.48) := by
    rw [BP_eq_pow, BP_eq_pow, abs_of_pos hT_pos, abs_of_pos (by linarith)]
    gcongr <;> linarith
  have hlog : Real.log (A17.Raw.BP q T / 0.355) ≤ 214.3424 := by
    have h1 : Real.log (A17.Raw.BP q T / 0.355) ≤ Real.log (A17.Raw.BP q (T + 3.48) / 0.355) := by
      apply Real.log_le_log (div_pos (BP_pos hq1 _) (by norm_num))
      exact div_le_div_of_nonneg_right hBP_le (by norm_num)
    exact h1.trans (log_BP_joint_le hq1 hq hT)
  have hden := log_ten_div_3_gt
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma q_mul_Jl_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    (q : ℝ) * ((A17.Raw.Jl T : ℝ) * 3.48) ≤ 101044000 := by
  unfold A17.Raw.Jl
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have hq_le : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hT_pos : 0 < T := by rw [hT]; positivity
  have hfl : (⌊T / 3.48⌋₊ : ℝ) ≤ T / 3.48 := Nat.floor_le (by positivity)
  have hJl : ((⌊T / 3.48⌋₊ + 1 : ℕ) : ℝ) * 3.48 ≤ T + 3.48 := by
    push_cast
    have : (⌊T / 3.48⌋₊ : ℝ) * 3.48 ≤ (T / 3.48) * 3.48 := by nlinarith
    have hdiv : (T / 3.48) * 3.48 = T := by ring
    linarith
  have hqT : (q : ℝ) * T = 1e8 := by
    rw [hT]
    field_simp [hq_pos.ne']
  calc (q : ℝ) * (((⌊T / 3.48⌋₊ + 1 : ℕ) : ℝ) * 3.48)
      ≤ (q : ℝ) * (T + 3.48) := mul_le_mul_of_nonneg_left hJl hq_pos.le
    _ = (q : ℝ) * T + 3.48 * (q : ℝ) := by ring
    _ ≤ 101044000 := by linarith

lemma sqrt_q_mul_E1b_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    Real.sqrt (q : ℝ) * A17.Raw.E1b q T ≤ 3372462 := by
  unfold A17.Raw.E1b
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hJ := q_mul_Jl_le hq1 hq hT
  have hpi := Real.pi_lt_d6
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  have hsq1 : Real.sqrt (q : ℝ) *
      Real.sqrt (2 * Real.pi * 0.6647 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48))) ≤ 29051.801 := by
    rw [← Real.sqrt_mul hq0]
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hrew : (q : ℝ) * (2 * Real.pi * 0.6647 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48))) =
        2 * Real.pi * 0.6647 * (2 * ((q : ℝ) * ((A17.Raw.Jl T : ℝ) * 3.48))) := by ring
    rw [hrew]
    have h1 : 2 * Real.pi * 0.6647 * (2 * ((q : ℝ) * ((A17.Raw.Jl T : ℝ) * 3.48))) ≤
        2 * 3.141593 * 0.6647 * (2 * 101044000) := by
      have hJ0 : 0 ≤ (q : ℝ) * ((A17.Raw.Jl T : ℝ) * 3.48) := by positivity
      gcongr
    linarith
  have hsq2 : Real.sqrt (q : ℝ) *
      Real.sqrt (2 * Real.pi * 0.1707 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48))) ≤ 14722.346 := by
    rw [← Real.sqrt_mul hq0]
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hrew : (q : ℝ) * (2 * Real.pi * 0.1707 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48))) =
        2 * Real.pi * 0.1707 * (2 * ((q : ℝ) * ((A17.Raw.Jl T : ℝ) * 3.48))) := by ring
    rw [hrew]
    have h1 : 2 * Real.pi * 0.1707 * (2 * ((q : ℝ) * ((A17.Raw.Jl T : ℝ) * 3.48))) ≤
        2 * 3.141593 * 0.1707 * (2 * 101044000) := by
      have hJ0 : 0 ≤ (q : ℝ) * ((A17.Raw.Jl T : ℝ) * 3.48) := by positivity
      gcongr
    linarith
  have hsf : (1 / 3.48 : ℝ) * (Real.sqrt (q : ℝ) *
        Real.sqrt (2 * Real.pi * 0.6647 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48)))) +
      Real.sqrt (q : ℝ) *
        Real.sqrt (2 * Real.pi * 0.1707 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48))) ≤ 23070.566 := by
    linarith
  have hZL := ZL_joint_le hq1 hq hT
  have hZL0 := ZL_nonneg hq1 T
  have hpull : Real.sqrt (q : ℝ) * (A17.Raw.ZL q T *
      ((1 / 3.48 : ℝ) * Real.sqrt (2 * Real.pi * 0.6647 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48))) +
        Real.sqrt (2 * Real.pi * 0.1707 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48))))) =
      A17.Raw.ZL q T *
      ((1 / 3.48 : ℝ) * (Real.sqrt (q : ℝ) *
          Real.sqrt (2 * Real.pi * 0.6647 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48)))) +
        Real.sqrt (q : ℝ) *
          Real.sqrt (2 * Real.pi * 0.1707 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48)))) := by
    ring
  rw [hpull]
  have hprod : A17.Raw.ZL q T *
      ((1 / 3.48 : ℝ) * (Real.sqrt (q : ℝ) *
          Real.sqrt (2 * Real.pi * 0.6647 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48)))) +
        Real.sqrt (q : ℝ) *
          Real.sqrt (2 * Real.pi * 0.1707 * (2 * ((A17.Raw.Jl T : ℝ) * 3.48)))) ≤
      (214.3424 / 1.466294) * 23070.566 :=
    mul_le_mul hZL hsf (by positivity) (by norm_num)
  linarith

/-! ### Part 4: Uniform upper bounds on E2b, E0b, Vb, and combined tail -/

lemma c3_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    A17.Raw.c3 T ≤ 0.13 := by
  unfold A17.Raw.c3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have hq_le : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hT_ge : (1000 / 3 : ℝ) ≤ T := by
    rw [hT, le_div_iff₀ hq_pos]
    linarith
  have hden := log_ten_div_3_gt
  have h1 : 11 * 4.4 / T ≤ 11 * 4.4 / (1000 / 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT_ge
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma one_sub_rhoB_ge : (0.38 : ℝ) ≤ 1 - A17.Raw.rhoB := by
  unfold A17.Raw.rhoB
  have h1 : (1.615 : ℝ) ≤ Real.exp (0.1398 * 4.4) := by
    linarith [Real.add_one_le_exp (0.1398 * 4.4 : ℝ)]
  rw [Real.exp_neg]
  have h2 : (Real.exp (0.1398 * 4.4))⁻¹ ≤ (1.615 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h1
  norm_num at h2
  linarith

lemma one_sub_rhoA_ge {q : ℕ} (hq1 : 1 ≤ q) {δ : ℝ} (hδ : |δ| ≤ 1.2e6 / (q : ℝ)) :
    (2.2e-6 : ℝ) ≤ 1 - A17.Raw.rhoA δ := by
  unfold A17.Raw.rhoA
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hδ_le : |δ| ≤ 1200000 := by
    calc |δ| ≤ 1.2e6 / (q : ℝ) := hδ
      _ ≤ 1.2e6 := div_le_self (by norm_num) hq_ge1
      _ = 1200000 := by norm_num
  have hpi : Real.pi < 3.1416 := by linarith [Real.pi_lt_d6]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have harg : (2.25e-6 : ℝ) ≤ 1.93 * 4.4 / (Real.pi * (|δ| + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg δ]
  have h1 : (1 + 2.25e-6 : ℝ) ≤ Real.exp (1.93 * 4.4 / (Real.pi * (|δ| + 1))) := by
    have := Real.add_one_le_exp (1.93 * 4.4 / (Real.pi * (|δ| + 1)))
    linarith
  rw [Real.exp_neg]
  have h2 : (Real.exp (1.93 * 4.4 / (Real.pi * (|δ| + 1))))⁻¹ ≤ (1 + 2.25e-6 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h1
  norm_num at h2
  linarith

lemma EB_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {T : ℝ} (hT : T = 1e8 / (q : ℝ)) :
    A17.Raw.EB T ≤ 1e-20 := by
  unfold A17.Raw.EB
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have hq_le : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hT_ge : (1000 / 3 : ℝ) ≤ T := by
    rw [hT, le_div_iff₀ hq_pos]
    linarith
  have hmono : T * Real.exp (-0.1598 * T) ≤ (1000 / 3 : ℝ) * Real.exp (-0.1598 * (1000 / 3)) :=
    mul_exp_neg_antitone (by norm_num) (by norm_num) hT_ge
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h53 : (2.718 : ℝ) ^ 53 ≤ Real.exp 53 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) he 53
    rwa [← Real.exp_nat_mul, mul_one] at this
  have h53e : (2.718 : ℝ) ^ 53 ≤ Real.exp (0.1598 * (1000 / 3)) :=
    h53.trans (Real.exp_le_exp.mpr (by norm_num))
  have hexp : Real.exp (-0.1598 * (1000 / 3)) ≤ ((2.718 : ℝ) ^ 53)⁻¹ := by
    rw [show (-0.1598 : ℝ) * (1000 / 3) = -(0.1598 * (1000 / 3)) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) h53e
  have hnum : 0.892 * (1000 / 3 : ℝ) * ((2.718 : ℝ) ^ 53)⁻¹ ≤ 1e-20 := by norm_num
  have hmul : 0.892 * (T * Real.exp (-0.1598 * T)) ≤
      0.892 * ((1000 / 3 : ℝ) * ((2.718 : ℝ) ^ 53)⁻¹) :=
    mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
      (by norm_num)
  linarith

lemma u_ge_26_5 {q : ℕ} (hq1 : 1 ≤ q) {T δ : ℝ} (hT : T = 1e8 / (q : ℝ))
    (hδ0 : δ ≠ 0) (hδ : |δ| ≤ 1.2e6 / (q : ℝ)) :
    (26.5 : ℝ) ≤ T / (Real.pi * |δ|) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have habs_pos : 0 < |δ| := abs_pos.mpr hδ0
  have hpi : Real.pi < 3.1416 := by linarith [Real.pi_lt_d6]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  rw [hT, le_div_iff₀ (by positivity)]
  have h1 : 26.5 * (Real.pi * |δ|) ≤ 26.5 * (3.1416 * (1.2e6 / (q : ℝ))) := by
    gcongr
  have h2 : 26.5 * (3.1416 * (1.2e6 / (q : ℝ))) ≤ 1e8 / (q : ℝ) := by
    rw [show 26.5 * (3.1416 * (1.2e6 / (q : ℝ))) = (26.5 * 3.1416 * 1.2e6) / (q : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hq_pos.le
  exact h1.trans h2

lemma EA_joint_le {q : ℕ} (hq1 : 1 ≤ q) {T δ : ℝ} (hT : T = 1e8 / (q : ℝ))
    (hδ : |δ| ≤ 1.2e6 / (q : ℝ)) :
    A17.Raw.EA T δ ≤ 1e-29 := by
  unfold A17.Raw.EA
  split_ifs with h0
  · norm_num
  · set u : ℝ := T / (Real.pi * |δ|)
    have hu : (26.5 : ℝ) ≤ u := u_ge_26_5 hq1 hT h0 hδ
    have hu2 : (26.5 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
    have hmono : u ^ 2 * Real.exp (-0.1065 * u ^ 2) ≤
        (26.5 : ℝ) ^ 2 * Real.exp (-0.1065 * (26.5 : ℝ) ^ 2) :=
      mul_exp_neg_antitone (by norm_num) (by norm_num) hu2
    have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h74 : (2.718 : ℝ) ^ 74 ≤ Real.exp 74 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) he 74
      rwa [← Real.exp_nat_mul, mul_one] at this
    have h74e : (2.718 : ℝ) ^ 74 ≤ Real.exp (0.1065 * (26.5 : ℝ) ^ 2) :=
      h74.trans (Real.exp_le_exp.mpr (by norm_num))
    have hexp : Real.exp (-0.1065 * (26.5 : ℝ) ^ 2) ≤ ((2.718 : ℝ) ^ 74)⁻¹ := by
      rw [show (-0.1065 : ℝ) * (26.5 : ℝ) ^ 2 = -(0.1065 * (26.5 : ℝ) ^ 2) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) h74e
    have hnum : 0.588 * (26.5 : ℝ) ^ 2 * ((2.718 : ℝ) ^ 74)⁻¹ ≤ 1e-29 := by norm_num
    have h1 : 0.588 * (u ^ 2 * Real.exp (-0.1065 * u ^ 2)) ≤
        0.588 * ((26.5 : ℝ) ^ 2 * ((2.718 : ℝ) ^ 74)⁻¹) :=
      mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
        (by norm_num)
    linarith

lemma E2b_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {T δ : ℝ}
    (hT : T = 1e8 / (q : ℝ)) (hδ : |δ| ≤ 1.2e6 / (q : ℝ)) :
    A17.Raw.E2b q T δ ≤ 1e-16 := by
  unfold A17.Raw.E2b
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have hT_pos : 0 < T := by rw [hT]; positivity
  have hZ3 := Z3_joint_le hq1 hq hT
  have hc3 := c3_joint_le hq1 hq hT
  have hZ30 := Z3_nonneg hq1 T
  have hc30 := c3_nonneg hT_pos
  have hrB := one_sub_rhoB_ge
  have hrA := one_sub_rhoA_ge hq1 hδ
  have hEB := EB_joint_le hq1 hq hT
  have hEA := EA_joint_le hq1 hT hδ
  have hEB0 := EB_nonneg hT_pos.le
  have hEA0 := EA_nonneg T δ
  have hB1 : 2 * A17.Raw.Z3 q T / (1 - A17.Raw.rhoB) +
      2 * A17.Raw.c3 T / (1 - A17.Raw.rhoB) ^ 2 ≤ 2 * 183 / 0.38 + 2 * 0.13 / 0.38 ^ 2 := by
    gcongr
  have hA1 : 2 * A17.Raw.Z3 q T / (1 - A17.Raw.rhoA δ) +
      2 * A17.Raw.c3 T / (1 - A17.Raw.rhoA δ) ^ 2 ≤
      2 * 183 / 2.2e-6 + 2 * 0.13 / (2.2e-6) ^ 2 := by
    gcongr
  have hB2 : A17.Raw.EB T * (2 * A17.Raw.Z3 q T / (1 - A17.Raw.rhoB) +
      2 * A17.Raw.c3 T / (1 - A17.Raw.rhoB) ^ 2) ≤
      1e-20 * (2 * 183 / 0.38 + 2 * 0.13 / 0.38 ^ 2) :=
    mul_le_mul hEB hB1 (by positivity) (by norm_num)
  have hA2 : A17.Raw.EA T δ * (2 * A17.Raw.Z3 q T / (1 - A17.Raw.rhoA δ) +
      2 * A17.Raw.c3 T / (1 - A17.Raw.rhoA δ) ^ 2) ≤
      1e-29 * (2 * 183 / 2.2e-6 + 2 * 0.13 / (2.2e-6) ^ 2) :=
    mul_le_mul hEA hA1 (by positivity) (by norm_num)
  norm_num at hB2 hA2
  linarith

lemma E0b_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) : A17.Raw.E0b q ≤ 16000 := by
  unfold A17.Raw.E0b
  have hBP : A17.Raw.BP q 0 / 0.355 ≤ (2 : ℝ) ^ 240 := by
    have h1 : A17.Raw.BP q 0 ≤ A17.Raw.BP 300000 0 := BP_mono_q hq1 hq 0
    have h2 : A17.Raw.BP 300000 0 / 0.355 ≤ (2 : ℝ) ^ 240 := by
      rw [BP_eq_pow, show (2 : ℝ) ^ 240 = (2 : ℝ) ^ 120 * (2 : ℝ) ^ 120 by rw [← pow_add]]
      norm_num
    exact (div_le_div_of_nonneg_right h1 (by norm_num)).trans h2
  have hlog : Real.log (A17.Raw.BP q 0 / 0.355) ≤ Real.log ((2 : ℝ) ^ 240) :=
    Real.log_le_log (div_pos (BP_pos hq1 0) (by norm_num)) hBP
  rw [Real.log_pow] at hlog
  have h2 := Real.log_two_lt_d9
  push_cast at hlog
  have hnum : Real.log (A17.Raw.BP q 0 / 0.355) ≤ 167 := by linarith
  have hden := log_ten_div_3_gt
  have hdiv : Real.log (A17.Raw.BP q 0 / 0.355) / Real.log (10 / 3) ≤ 167 / 1.18 := by
    rw [div_le_iff₀ (by linarith)]
    have : (167 / 1.18 : ℝ) * 1.18 = 167 := by norm_num
    nlinarith
  linarith

lemma DN_joint_add_37_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) :
    A17.Raw.DN q + 37 ≤ 172 := by
  have hmono : A17.Raw.DN q ≤ A17.Raw.DN 300000 := DN_mono hq1 hq
  have h300 : A17.Raw.DN 300000 + 37 ≤ 172 := by
    unfold A17.Raw.DN
    have h1 : 512 * ((300000 : ℕ) : ℝ) ^ 9 * (((300000 : ℕ) : ℝ) + 1) / 0.355 ≤ (2 : ℝ) ^ 194 := by
      rw [show (2 : ℝ) ^ 194 = (2 : ℝ) ^ 100 * (2 : ℝ) ^ 94 by rw [← pow_add]]
      norm_num
    have h2 : Real.log (512 * ((300000 : ℕ) : ℝ) ^ 9 * (((300000 : ℕ) : ℝ) + 1) / 0.355) ≤
        Real.log ((2 : ℝ) ^ 194) := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_lt_d9
    push_cast at h2
    linarith
  linarith

lemma Vb_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) {δ : ℝ} (hδ : |δ| ≤ 1.2e6 / (q : ℝ)) :
    A17.Raw.Vb q δ ≤ 1e17 := by
  unfold A17.Raw.Vb
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hδ_le : |δ| ≤ 1200000 := by
    calc |δ| ≤ 1.2e6 / (q : ℝ) := hδ
      _ ≤ 1.2e6 := div_le_self (by norm_num) hq_ge1
      _ = 1200000 := by norm_num
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdn : A17.Raw.DN q + 37 ≤ 172 := DN_joint_add_37_le hq1 hq
  have hdn0 : 0 < A17.Raw.DN q + 37 := DN_add_37_pos hq1
  have hth_ge : (0.28 / 1200001 : ℝ) ≤ A17.Raw.thetaD δ := by
    unfold A17.Raw.thetaD
    have : 1 + |δ| ≤ 1200001 := by linarith
    gcongr
  have hfac : 2 / Real.log 2 + 4.8 ≤ 2 / 0.69 + 4.8 := by gcongr
  have h1 : 112 * (2 / Real.log 2 + 4.8) *
      ((A17.Raw.DN q + 37) * (2 / A17.Raw.thetaD δ) + 2.6 * (2 / A17.Raw.thetaD δ ^ 2)) ≤
      112 * (2 / 0.69 + 4.8) *
        (172 * (2 / (0.28 / 1200001)) + 2.6 * (2 / (0.28 / 1200001) ^ 2)) := by
    gcongr
  norm_num at h1
  linarith

lemma tail_terms_joint_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    {T δ x : ℝ} (hT : T = 1e8 / (q : ℝ)) (hδ : |δ| ≤ 1.2e6 / (q : ℝ)) (hx : 7e20 ≤ x) :
    Real.sqrt (q : ℝ) *
      (A17.Raw.E2b q T δ + A17.Raw.E0b q / x +
        A17.Raw.Vb q δ / (2 * Real.pi * (x * Real.sqrt x))) /
      Real.sqrt (Real.pi / 2) ≤ 4e-12 := by
  have hxpos : 0 < x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
  have hT_pos : 0 < T := by rw [hT]; positivity
  have hq_le : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hsqq : Real.sqrt (q : ℝ) ≤ 548 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith
  have hE2 := E2b_joint_le hq1 hq hT hδ
  have hE0 : A17.Raw.E0b q / x ≤ 3e-17 := by
    have h0 := E0b_joint_le hq1 hq
    rw [div_le_iff₀ hxpos]
    linarith
  have hV : A17.Raw.Vb q δ / (2 * Real.pi * (x * Real.sqrt x)) ≤ 2e-15 := by
    have hV0 := Vb_joint_le hq1 hq hδ
    have hsqx : (2e10 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hxpos.le]
      linarith
    have hxsq : (1.4e31 : ℝ) ≤ x * Real.sqrt x := by nlinarith
    have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    have hden : (8.4e31 : ℝ) ≤ 2 * Real.pi * (x * Real.sqrt x) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsum : A17.Raw.E2b q T δ + A17.Raw.E0b q / x +
      A17.Raw.Vb q δ / (2 * Real.pi * (x * Real.sqrt x)) ≤ 3e-15 := by linarith
  have hsum0 : 0 ≤ A17.Raw.E2b q T δ + A17.Raw.E0b q / x +
      A17.Raw.Vb q δ / (2 * Real.pi * (x * Real.sqrt x)) := by
    have h1 : 0 ≤ A17.Raw.E2b q T δ := by
      unfold A17.Raw.E2b
      have := sub_pos.mpr rhoB_lt_one
      have := sub_pos.mpr (rhoA_lt_one δ)
      have := EB_nonneg hT_pos.le
      have := EA_nonneg T δ
      have := Z3_nonneg hq1 T
      have := c3_nonneg hT_pos
      positivity
    have h2 : 0 ≤ A17.Raw.E0b q / x := div_nonneg (E0b_nonneg hq1) hxpos.le
    have h3 : 0 ≤ A17.Raw.Vb q δ / (2 * Real.pi * (x * Real.sqrt x)) :=
      div_nonneg (Vb_nonneg hq1 δ) (by positivity)
    linarith
  have hsqpi := sqrt_pi_div_two_gt
  rw [div_le_iff₀ (by linarith)]
  have hprod : Real.sqrt (q : ℝ) * (A17.Raw.E2b q T δ + A17.Raw.E0b q / x +
      A17.Raw.Vb q δ / (2 * Real.pi * (x * Real.sqrt x))) ≤ 548 * 3e-15 :=
    mul_le_mul hsqq hsum hsum0 (by norm_num)
  linarith

end Tool1Raw
