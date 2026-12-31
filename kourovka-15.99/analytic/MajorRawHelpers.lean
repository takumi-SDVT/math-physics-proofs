import Errors

open Real

namespace MajorRaw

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

lemma Jl_500_eq : A17.Raw.Jl 500 = 144 := by
  unfold A17.Raw.Jl
  have hfl : ⌊(500 : ℝ) / 3.48⌋₊ = 143 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  omega

lemma sqrt_factor_500_le :
    (1 / 3.48 : ℝ) * Real.sqrt (2 * Real.pi * 0.6647 * (2 * ((A17.Raw.Jl 500 : ℝ) * 3.48))) +
      Real.sqrt (2 * Real.pi * 0.1707 * (2 * ((A17.Raw.Jl 500 : ℝ) * 3.48))) ≤ 51.3778 := by
  rw [Jl_500_eq]
  have hpi := Real.pi_lt_d6
  have hs1 : Real.sqrt (2 * Real.pi * 0.6647 * (2 * ((144 : ℕ) * 3.48))) ≤ 64.69771 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    push_cast
    linarith
  have hs2 : Real.sqrt (2 * Real.pi * 0.1707 * (2 * ((144 : ℕ) * 3.48))) ≤ 32.7864 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    push_cast
    linarith
  linarith

/-! ### Part 2: Positivity and q = 1 zeta branch dominance -/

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
  have ha2 : a + 11 ≤ 2 * a := by linarith
  have hb : (13.75 : ℝ) ≤ 1.25 * a := by linarith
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

lemma errZ_le_errNew_one {δ x : ℝ} (hx : 0 < x) :
    A17.Raw.errZ 500 δ x ≤ A17.Raw.errNew 1 500 δ x := by
  unfold A17.Raw.errZ A17.Raw.errNew
  have hlog23 : 0 < Real.log (10 / 2.3) := by linarith [log_ten_div_23_gt]
  have hlog3 : 0 < Real.log (10 / 3) := by linarith [log_ten_div_3_gt]
  have hZL : A17.Raw.ZLg A17.Raw.BPz2 500 ≤ A17.Raw.ZL 1 500 := by
    unfold A17.Raw.ZLg A17.Raw.ZL
    apply div_le_div_of_nonneg_right _ hlog23.le
    apply Real.log_le_log (div_pos (BPz2_pos _) (by norm_num))
    exact div_le_div_of_nonneg_right (BPz2_le_BP_one _) (by norm_num)
  have hZ3_500 : A17.Raw.Z3g A17.Raw.BPz2 500 ≤ A17.Raw.Z3 1 500 := by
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
  have hc3 : A17.Raw.c3g 10 500 ≤ A17.Raw.c3 500 := by
    unfold A17.Raw.c3g A17.Raw.c3
    gcongr
    norm_num
  have hE2 : A17.Raw.E2g A17.Raw.BPz2 10 500 (A17.Raw.EB 500) (A17.Raw.EA 500 δ)
      A17.Raw.rhoB (A17.Raw.rhoA δ) ≤ A17.Raw.E2b 1 500 δ := by
    unfold A17.Raw.E2g A17.Raw.E2b
    have h1rB : 0 < 1 - A17.Raw.rhoB := sub_pos.mpr rhoB_lt_one
    have h1rA : 0 < 1 - A17.Raw.rhoA δ := sub_pos.mpr (rhoA_lt_one δ)
    have hEB : 0 ≤ A17.Raw.EB 500 := EB_nonneg (by norm_num)
    have hEA : 0 ≤ A17.Raw.EA 500 δ := EA_nonneg 500 δ
    gcongr
  have hE1 : A17.Raw.E1g A17.Raw.BPz2 500 (2 * Real.pi * 0.6647) (2 * Real.pi * 0.1707) ≤
      A17.Raw.E1b 1 500 := by
    unfold A17.Raw.E1g A17.Raw.E1b
    apply mul_le_mul_of_nonneg_right hZL
    positivity
  have hV : A17.Raw.Vz δ ≤ A17.Raw.Vb 1 δ := Vz_le_Vb_one δ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  gcongr

lemma err932N_le_errNew {q : ℕ} (hq : 1 ≤ q) {δ x : ℝ} (hx : 0 < x) :
    A17.Raw.err932N q 500 δ x ≤ A17.Raw.errNew q 500 δ x := by
  unfold A17.Raw.err932N
  split_ifs with h1
  · subst h1
    exact errZ_le_errNew_one hx
  · exact le_refl _

/-! ### Part 3: Monotonicity of errNew in q, |δ|, and x (including δ = 0 branch) -/

lemma BP_mono {q Q : ℕ} (hq : 1 ≤ q) (hQ : q ≤ Q) (T : ℝ) :
    A17.Raw.BP q T ≤ A17.Raw.BP Q T := by
  rw [BP_eq_pow, BP_eq_pow]
  have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  gcongr

lemma BP_ge_one {q : ℕ} (hq : 1 ≤ q) (T : ℝ) : (1 : ℝ) ≤ A17.Raw.BP q T / 0.355 := by
  have h1 : A17.Raw.BP 1 T ≤ A17.Raw.BP q T := BP_mono (le_refl 1) hq T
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

lemma ZL_nonneg {q : ℕ} (hq : 1 ≤ q) (T0 : ℝ) : 0 ≤ A17.Raw.ZL q T0 := by
  unfold A17.Raw.ZL
  exact div_nonneg (Real.log_nonneg (BP_ge_one hq _)) (by linarith [log_ten_div_23_gt])

lemma Z3_nonneg {q : ℕ} (hq : 1 ≤ q) (T0 : ℝ) : 0 ≤ A17.Raw.Z3 q T0 := by
  unfold A17.Raw.Z3
  exact div_nonneg (Real.log_nonneg (BP_ge_one hq _)) (by linarith [log_ten_div_3_gt])

lemma c3_500_nonneg : 0 ≤ A17.Raw.c3 500 := by
  unfold A17.Raw.c3
  have hlog3 : 0 < Real.log (10 / 3) := by linarith [log_ten_div_3_gt]
  positivity

lemma E0b_nonneg {q : ℕ} (hq : 1 ≤ q) : 0 ≤ A17.Raw.E0b q := by
  unfold A17.Raw.E0b
  have hlog3 : 0 < Real.log (10 / 3) := by linarith [log_ten_div_3_gt]
  exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (BP_ge_one hq _)) hlog3.le)

lemma E1b_nonneg {q : ℕ} (hq : 1 ≤ q) (T0 : ℝ) : 0 ≤ A17.Raw.E1b q T0 := by
  unfold A17.Raw.E1b
  exact mul_nonneg (ZL_nonneg hq T0) (by positivity)

lemma DN_mono {q Q : ℕ} (hq : 1 ≤ q) (hQ : q ≤ Q) : A17.Raw.DN q ≤ A17.Raw.DN Q := by
  unfold A17.Raw.DN
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  apply Real.log_le_log (by positivity)
  gcongr

lemma DN_add_37_pos {q : ℕ} (hq : 1 ≤ q) : 0 < A17.Raw.DN q + 37 := by
  have h1 : A17.Raw.DN 1 ≤ A17.Raw.DN q := DN_mono (le_refl 1) hq
  linarith [DN_one_gt_three]

lemma Vb_nonneg {q : ℕ} (hq : 1 ≤ q) (δ : ℝ) : 0 ≤ A17.Raw.Vb q δ := by
  unfold A17.Raw.Vb
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hth : 0 < A17.Raw.thetaD δ := thetaD_pos δ
  have hdn : 0 < A17.Raw.DN q + 37 := DN_add_37_pos hq
  positivity

lemma EA_le_of_abs_le {δ D : ℝ} (hD0 : 0 < D) (hD : D ≤ 7.5) (hδ : |δ| ≤ D) :
    A17.Raw.EA 500 δ ≤ A17.Raw.EA 500 D := by
  unfold A17.Raw.EA
  have hDne : D ≠ 0 := hD0.ne'
  rw [ite_eq_right (fun h => absurd h hDne)]
  split_ifs with h0
  · positivity
  · have habs_pos : 0 < |δ| := abs_pos.mpr h0
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi_hi : Real.pi < 3.1416 := by linarith [Real.pi_lt_d6]
    have hDabs : |D| = D := abs_of_pos hD0
    rw [hDabs]
    set u0 : ℝ := 500 / (Real.pi * D)
    set u : ℝ := 500 / (Real.pi * |δ|)
    have hu0_gt : (21 : ℝ) < u0 := by
      simp only [u0]
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hu0_le_u : u0 ≤ u := by
      simp only [u0, u]
      gcongr
    have ha_pos : 0 < u0 ^ 2 := by positivity
    have hca : (1 : ℝ) ≤ 0.1065 * u0 ^ 2 := by nlinarith
    have hab : u0 ^ 2 ≤ u ^ 2 := by nlinarith
    have hmono := mul_exp_neg_antitone ha_pos hca hab
    have hmul : 0.588 * (u ^ 2 * Real.exp (-0.1065 * u ^ 2)) ≤
        0.588 * (u0 ^ 2 * Real.exp (-0.1065 * u0 ^ 2)) :=
      mul_le_mul_of_nonneg_left hmono (by norm_num)
    linarith

lemma rhoA_le_of_abs_le {δ D : ℝ} (hD0 : 0 ≤ D) (hδ : |δ| ≤ D) :
    A17.Raw.rhoA δ ≤ A17.Raw.rhoA D := by
  unfold A17.Raw.rhoA
  rw [abs_of_nonneg hD0]
  apply Real.exp_le_exp.mpr
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 1.93 * 4.4 / (Real.pi * (D + 1)) ≤ 1.93 * 4.4 / (Real.pi * (|δ| + 1)) := by
    gcongr
  linarith

lemma thetaD_ge_of_abs_le {δ D : ℝ} (hD0 : 0 ≤ D) (hδ : |δ| ≤ D) :
    A17.Raw.thetaD D ≤ A17.Raw.thetaD δ := by
  unfold A17.Raw.thetaD
  rw [abs_of_nonneg hD0]
  gcongr

lemma errNew_mono {q Q : ℕ} (hq : 1 ≤ q) (hQ : q ≤ Q)
    {δ D x X : ℝ} (hD0 : 0 < D) (hD : D ≤ 7.5) (hδ : |δ| ≤ D) (hX : 0 < X) (hx : X ≤ x) :
    A17.Raw.errNew q 500 δ x ≤ A17.Raw.errNew Q 500 D X := by
  unfold A17.Raw.errNew
  have hQ1 : 1 ≤ Q := le_trans hq hQ
  have hlog23 : 0 < Real.log (10 / 2.3) := by linarith [log_ten_div_23_gt]
  have hlog3 : 0 < Real.log (10 / 3) := by linarith [log_ten_div_3_gt]
  have hZL : A17.Raw.ZL q 500 ≤ A17.Raw.ZL Q 500 := by
    unfold A17.Raw.ZL
    apply div_le_div_of_nonneg_right _ hlog23.le
    apply Real.log_le_log (div_pos (BP_pos hq _) (by norm_num))
    exact div_le_div_of_nonneg_right (BP_mono hq hQ _) (by norm_num)
  have hZ3 : A17.Raw.Z3 q 500 ≤ A17.Raw.Z3 Q 500 := by
    unfold A17.Raw.Z3
    apply div_le_div_of_nonneg_right _ hlog3.le
    apply Real.log_le_log (div_pos (BP_pos hq _) (by norm_num))
    exact div_le_div_of_nonneg_right (BP_mono hq hQ _) (by norm_num)
  have hE0 : A17.Raw.E0b q ≤ A17.Raw.E0b Q := by
    unfold A17.Raw.E0b
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div_of_nonneg_right _ hlog3.le
    apply Real.log_le_log (div_pos (BP_pos hq _) (by norm_num))
    exact div_le_div_of_nonneg_right (BP_mono hq hQ _) (by norm_num)
  have hE1 : A17.Raw.E1b q 500 ≤ A17.Raw.E1b Q 500 := by
    unfold A17.Raw.E1b
    exact mul_le_mul_of_nonneg_right hZL (by positivity)
  have hE2 : A17.Raw.E2b q 500 δ ≤ A17.Raw.E2b Q 500 D := by
    unfold A17.Raw.E2b
    have h1rB : 0 < 1 - A17.Raw.rhoB := sub_pos.mpr rhoB_lt_one
    have h1rAD : 0 < 1 - A17.Raw.rhoA D := sub_pos.mpr (rhoA_lt_one D)
    have h1rAδ : 0 < 1 - A17.Raw.rhoA δ := sub_pos.mpr (rhoA_lt_one δ)
    have hrA : A17.Raw.rhoA δ ≤ A17.Raw.rhoA D := rhoA_le_of_abs_le hD0.le hδ
    have h1rA_le : 1 - A17.Raw.rhoA D ≤ 1 - A17.Raw.rhoA δ := by linarith
    have hEA : A17.Raw.EA 500 δ ≤ A17.Raw.EA 500 D := EA_le_of_abs_le hD0 hD hδ
    have hEB : 0 ≤ A17.Raw.EB 500 := EB_nonneg (by norm_num)
    have hEA0 : 0 ≤ A17.Raw.EA 500 δ := EA_nonneg 500 δ
    have hEAD0 : 0 ≤ A17.Raw.EA 500 D := EA_nonneg 500 D
    have hZ30 : 0 ≤ A17.Raw.Z3 q 500 := Z3_nonneg hq 500
    have hZ3Q0 : 0 ≤ A17.Raw.Z3 Q 500 := Z3_nonneg hQ1 500
    have hc30 : 0 ≤ A17.Raw.c3 500 := c3_500_nonneg
    gcongr
  have hV : A17.Raw.Vb q δ ≤ A17.Raw.Vb Q D := by
    unfold A17.Raw.Vb
    have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hthD : 0 < A17.Raw.thetaD D := thetaD_pos D
    have hthδ : 0 < A17.Raw.thetaD δ := thetaD_pos δ
    have hth : A17.Raw.thetaD D ≤ A17.Raw.thetaD δ := thetaD_ge_of_abs_le hD0.le hδ
    have hdn : A17.Raw.DN q + 37 ≤ A17.Raw.DN Q + 37 := by linarith [DN_mono hq hQ]
    have hdn0 : 0 < A17.Raw.DN q + 37 := DN_add_37_pos hq
    have hdnQ0 : 0 < A17.Raw.DN Q + 37 := DN_add_37_pos hQ1
    gcongr
  have hsqX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hsq_le : Real.sqrt X ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 ≤ x := le_trans hX.le hx
  have hE1Q0 : 0 ≤ A17.Raw.E1b Q 500 := E1b_nonneg hQ1 500
  have hE0Q0 : 0 ≤ A17.Raw.E0b Q := E0b_nonneg hQ1
  have hVQ0 : 0 ≤ A17.Raw.Vb Q D := Vb_nonneg hQ1 D
  gcongr

/-! ### Part 4: Uniform upper bounds on the small terms (E2b, E0b/X, Vb/(2π X √X)) -/

lemma log_BP_36720_le (T : ℝ) (hT : |T| ≤ 504) :
    Real.log (A17.Raw.BP 36720 T / 0.355) ≤ 190 := by
  have hBP_le : A17.Raw.BP 36720 T / 0.355 ≤ (2 : ℝ) ^ 267 := by
    rw [BP_eq_pow]
    have h1 : |T| + 22 ≤ 526 := by linarith
    have h2 : 1.25 * (|T| + 11) ≤ 1.25 * 515 := by linarith
    have h3 : (1.25 * (|T| + 11)) ^ 10 ≤ (1.25 * 515 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by positivity) h2 10
    have h4 : 1400 * ((36720 : ℕ) : ℝ) ^ 9 * (((36720 : ℕ) : ℝ) + 1) * (|T| + 22) *
        (1.25 * (|T| + 11)) ^ 10 ≤
        1400 * ((36720 : ℕ) : ℝ) ^ 9 * (((36720 : ℕ) : ℝ) + 1) * 526 * (1.25 * 515) ^ 10 := by
      gcongr
    have hpow : (2 : ℝ) ^ 267 = (2 : ℝ) ^ 200 * (2 : ℝ) ^ 67 := by rw [← pow_add]
    have hnum : 1400 * ((36720 : ℕ) : ℝ) ^ 9 * (((36720 : ℕ) : ℝ) + 1) * 526 *
        (1.25 * 515 : ℝ) ^ 10 / 0.355 ≤ (2 : ℝ) ^ 200 * (2 : ℝ) ^ 67 := by norm_num
    rw [hpow]
    exact (div_le_div_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 0.355)).trans hnum
  have hlog : Real.log (A17.Raw.BP 36720 T / 0.355) ≤ Real.log ((2 : ℝ) ^ 267) :=
    Real.log_le_log (div_pos (BP_pos (by omega) T) (by norm_num)) hBP_le
  rw [Real.log_pow] at hlog
  have h2 := Real.log_two_lt_d9
  push_cast at hlog
  linarith

lemma Z3_36720_500_le : A17.Raw.Z3 36720 500 ≤ 162 := by
  unfold A17.Raw.Z3
  have hnum : Real.log (A17.Raw.BP 36720 500 / 0.355) ≤ 190 :=
    log_BP_36720_le 500 (by norm_num)
  have hden : (1.18 : ℝ) < Real.log (10 / 3) := log_ten_div_3_gt
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma c3_500_le : A17.Raw.c3 500 ≤ 0.1 := by
  unfold A17.Raw.c3
  have hden : (1.18 : ℝ) < Real.log (10 / 3) := log_ten_div_3_gt
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma one_sub_rhoB_ge : (0.38 : ℝ) ≤ 1 - A17.Raw.rhoB := by
  unfold A17.Raw.rhoB
  have h1 : (1.615 : ℝ) ≤ Real.exp (0.1398 * 4.4) := by
    linarith [Real.add_one_le_exp (0.1398 * 4.4 : ℝ)]
  have h2 : Real.exp (-(0.1398 * 4.4)) = (Real.exp (0.1398 * 4.4))⁻¹ := Real.exp_neg _
  rw [h2]
  have h3 : (Real.exp (0.1398 * 4.4))⁻¹ ≤ (1.615 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h1
  norm_num at h3
  linarith

lemma one_sub_rhoA_75_ge : (0.24 : ℝ) ≤ 1 - A17.Raw.rhoA 7.5 := by
  unfold A17.Raw.rhoA
  have hpi : Real.pi < 3.1416 := by linarith [Real.pi_lt_d6]
  have harg : (0.317 : ℝ) ≤ 1.93 * 4.4 / (Real.pi * (|(7.5 : ℝ)| + 1)) := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7.5)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h1 : (1.317 : ℝ) ≤ Real.exp (1.93 * 4.4 / (Real.pi * (|(7.5 : ℝ)| + 1))) := by
    have := Real.add_one_le_exp (1.93 * 4.4 / (Real.pi * (|(7.5 : ℝ)| + 1)))
    linarith
  rw [Real.exp_neg]
  have h2 : (Real.exp (1.93 * 4.4 / (Real.pi * (|(7.5 : ℝ)| + 1))))⁻¹ ≤ (1.317 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h1
  norm_num at h2
  linarith

lemma EB_500_le : A17.Raw.EB 500 ≤ 1e-25 := by
  unfold A17.Raw.EB
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h79 : (2.718 : ℝ) ^ 79 ≤ Real.exp 79 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) he 79
    rwa [← Real.exp_nat_mul, mul_one] at this
  have h799 : (2.718 : ℝ) ^ 79 ≤ Real.exp (0.1598 * 500) :=
    h79.trans (Real.exp_le_exp.mpr (by norm_num))
  have hexp : Real.exp (-0.1598 * 500) ≤ ((2.718 : ℝ) ^ 79)⁻¹ := by
    rw [show (-0.1598 : ℝ) * 500 = -(0.1598 * 500) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) h799
  have hnum : 0.892 * 500 * ((2.718 : ℝ) ^ 79)⁻¹ ≤ 1e-25 := by norm_num
  have hmul : 0.892 * 500 * Real.exp (-0.1598 * 500) ≤ 0.892 * 500 * ((2.718 : ℝ) ^ 79)⁻¹ :=
    mul_le_mul_of_nonneg_left hexp (by norm_num)
  linarith

lemma EA_500_75_le : A17.Raw.EA 500 7.5 ≤ 1e-17 := by
  unfold A17.Raw.EA
  rw [ite_eq_right (fun h => absurd h (by norm_num : (7.5 : ℝ) ≠ 0)),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7.5)]
  set u : ℝ := 500 / (Real.pi * 7.5)
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3.1416 := by linarith [Real.pi_lt_d6]
  have hu_lo : (21.2 : ℝ) ≤ u := by
    simp only [u]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hu_hi : u ≤ 21.3 := by
    simp only [u]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hu2_lo : (449 : ℝ) ≤ u ^ 2 := by nlinarith
  have hu2_hi : u ^ 2 ≤ 454 := by nlinarith
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h47 : (2.718 : ℝ) ^ 47 ≤ Real.exp 47 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) he 47
    rwa [← Real.exp_nat_mul, mul_one] at this
  have h47u : (2.718 : ℝ) ^ 47 ≤ Real.exp (0.1065 * u ^ 2) :=
    h47.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp : Real.exp (-0.1065 * u ^ 2) ≤ ((2.718 : ℝ) ^ 47)⁻¹ := by
    rw [show (-0.1065 : ℝ) * u ^ 2 = -(0.1065 * u ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) h47u
  have hnum : 0.588 * 454 * ((2.718 : ℝ) ^ 47)⁻¹ ≤ 1e-17 := by norm_num
  have h1 : 0.588 * u ^ 2 * Real.exp (-0.1065 * u ^ 2) ≤ 0.588 * 454 * ((2.718 : ℝ) ^ 47)⁻¹ := by
    gcongr
  linarith

lemma E2b_36720_75_le : A17.Raw.E2b 36720 500 7.5 ≤ 2e-14 := by
  unfold A17.Raw.E2b
  have hZ3 := Z3_36720_500_le
  have hc3 := c3_500_le
  have hZ30 := Z3_nonneg (by omega : 1 ≤ 36720) 500
  have hc30 := c3_500_nonneg
  have hrB := one_sub_rhoB_ge
  have hrA := one_sub_rhoA_75_ge
  have hEB := EB_500_le
  have hEA := EA_500_75_le
  have hEB0 := EB_nonneg (by norm_num : (0 : ℝ) ≤ 500)
  have hEA0 := EA_nonneg 500 7.5
  have hB1 : 2 * A17.Raw.Z3 36720 500 / (1 - A17.Raw.rhoB) +
      2 * A17.Raw.c3 500 / (1 - A17.Raw.rhoB) ^ 2 ≤ 2 * 162 / 0.38 + 2 * 0.1 / 0.38 ^ 2 := by
    gcongr
  have hA1 : 2 * A17.Raw.Z3 36720 500 / (1 - A17.Raw.rhoA 7.5) +
      2 * A17.Raw.c3 500 / (1 - A17.Raw.rhoA 7.5) ^ 2 ≤ 2 * 162 / 0.24 + 2 * 0.1 / 0.24 ^ 2 := by
    gcongr
  have hB2 : A17.Raw.EB 500 * (2 * A17.Raw.Z3 36720 500 / (1 - A17.Raw.rhoB) +
      2 * A17.Raw.c3 500 / (1 - A17.Raw.rhoB) ^ 2) ≤ 1e-25 * (2 * 162 / 0.38 + 2 * 0.1 / 0.38 ^ 2) :=
    mul_le_mul hEB hB1 (by positivity) (by norm_num)
  have hA2 : A17.Raw.EA 500 7.5 * (2 * A17.Raw.Z3 36720 500 / (1 - A17.Raw.rhoA 7.5) +
      2 * A17.Raw.c3 500 / (1 - A17.Raw.rhoA 7.5) ^ 2) ≤ 1e-17 * (2 * 162 / 0.24 + 2 * 0.1 / 0.24 ^ 2) :=
    mul_le_mul hEA hA1 (by positivity) (by norm_num)
  norm_num at hB2 hA2
  linarith

lemma E0b_36720_le : A17.Raw.E0b 36720 ≤ 20000 := by
  unfold A17.Raw.E0b
  have hnum : Real.log (A17.Raw.BP 36720 0 / 0.355) ≤ 190 :=
    log_BP_36720_le 0 (by norm_num)
  have hden : (1.18 : ℝ) < Real.log (10 / 3) := log_ten_div_3_gt
  have hdiv : Real.log (A17.Raw.BP 36720 0 / 0.355) / Real.log (10 / 3) ≤ 190 / 1.18 := by
    rw [div_le_iff₀ (by linarith)]
    have : (190 / 1.18 : ℝ) * 1.18 = 190 := by norm_num
    nlinarith
  linarith

lemma DN_36720_add_37_le : A17.Raw.DN 36720 + 37 ≤ 237 := by
  unfold A17.Raw.DN
  have h1 : 512 * ((36720 : ℕ) : ℝ) ^ 9 * (((36720 : ℕ) : ℝ) + 1) / 0.355 ≤ (2 : ℝ) ^ 170 := by
    norm_num
  have h2 : Real.log (512 * ((36720 : ℕ) : ℝ) ^ 9 * (((36720 : ℕ) : ℝ) + 1) / 0.355) ≤
      Real.log ((2 : ℝ) ^ 170) := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_lt_d9
  push_cast at h2
  linarith

lemma Vb_36720_75_le : A17.Raw.Vb 36720 7.5 ≤ 2e7 := by
  unfold A17.Raw.Vb
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdn : A17.Raw.DN 36720 + 37 ≤ 237 := DN_36720_add_37_le
  have hdn0 : 0 < A17.Raw.DN 36720 + 37 := DN_add_37_pos (by omega)
  have hth : A17.Raw.thetaD 7.5 = 0.28 / 8.5 := by
    unfold A17.Raw.thetaD
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7.5)]
    norm_num
  rw [hth]
  have hfac : 2 / Real.log 2 + 4.8 ≤ 2 / 0.69 + 4.8 := by gcongr
  have h1 : 112 * (2 / Real.log 2 + 4.8) *
      ((A17.Raw.DN 36720 + 37) * (2 / (0.28 / 8.5)) + 2.6 * (2 / (0.28 / 8.5) ^ 2)) ≤
      112 * (2 / 0.69 + 4.8) * (237 * (2 / (0.28 / 8.5)) + 2.6 * (2 / (0.28 / 8.5) ^ 2)) := by
    gcongr
  norm_num at h1
  linarith

lemma tail_terms_uniform_bound {Q : ℕ} (hQ1 : 1 ≤ Q) (hQ : Q ≤ 36720)
    {X : ℝ} (hX : 7e20 ≤ X) :
    Real.sqrt (Q : ℝ) *
      (A17.Raw.E2b Q 500 7.5 + A17.Raw.E0b Q / X +
        A17.Raw.Vb Q 7.5 / (2 * Real.pi * (X * Real.sqrt X))) /
      Real.sqrt (Real.pi / 2) ≤ 4e-12 := by
  have hXpos : 0 < X := by linarith
  have hQ_le : (Q : ℝ) ≤ 36720 := by exact_mod_cast hQ
  have hsqQ : Real.sqrt (Q : ℝ) ≤ 192 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith
  have hE2 : A17.Raw.E2b Q 500 7.5 ≤ 2e-14 := by
    have hlog3 : 0 < Real.log (10 / 3) := by linarith [log_ten_div_3_gt]
    have hZ3 : A17.Raw.Z3 Q 500 ≤ A17.Raw.Z3 36720 500 := by
      unfold A17.Raw.Z3
      apply div_le_div_of_nonneg_right _ hlog3.le
      apply Real.log_le_log (div_pos (BP_pos hQ1 _) (by norm_num))
      exact div_le_div_of_nonneg_right (BP_mono hQ1 hQ _) (by norm_num)
    have h1rB : 0 < 1 - A17.Raw.rhoB := sub_pos.mpr rhoB_lt_one
    have h1rA : 0 < 1 - A17.Raw.rhoA 7.5 := sub_pos.mpr (rhoA_lt_one 7.5)
    have hEB0 : 0 ≤ A17.Raw.EB 500 := EB_nonneg (by norm_num)
    have hEA0 : 0 ≤ A17.Raw.EA 500 7.5 := EA_nonneg 500 7.5
    have hle : A17.Raw.E2b Q 500 7.5 ≤ A17.Raw.E2b 36720 500 7.5 := by
      unfold A17.Raw.E2b; gcongr
    exact hle.trans E2b_36720_75_le
  have hE0 : A17.Raw.E0b Q / X ≤ 1e-15 := by
    have hlog3 : 0 < Real.log (10 / 3) := by linarith [log_ten_div_3_gt]
    have h0 : A17.Raw.E0b Q ≤ A17.Raw.E0b 36720 := by
      unfold A17.Raw.E0b
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ hlog3.le
      apply Real.log_le_log (div_pos (BP_pos hQ1 _) (by norm_num))
      exact div_le_div_of_nonneg_right (BP_mono hQ1 hQ _) (by norm_num)
    have h1 : A17.Raw.E0b Q ≤ 20000 := h0.trans E0b_36720_le
    rw [div_le_iff₀ hXpos]
    linarith
  have hV : A17.Raw.Vb Q 7.5 / (2 * Real.pi * (X * Real.sqrt X)) ≤ 1e-22 := by
    have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hth : 0 < A17.Raw.thetaD 7.5 := thetaD_pos 7.5
    have hdn : A17.Raw.DN Q + 37 ≤ A17.Raw.DN 36720 + 37 := by linarith [DN_mono hQ1 hQ]
    have hVle : A17.Raw.Vb Q 7.5 ≤ A17.Raw.Vb 36720 7.5 := by
      unfold A17.Raw.Vb; gcongr
    have hV2 : A17.Raw.Vb Q 7.5 ≤ 2e7 := hVle.trans Vb_36720_75_le
    have hsqX : (2e10 : ℝ) ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) hXpos.le]
      linarith
    have hXsq : (1.4e31 : ℝ) ≤ X * Real.sqrt X := by nlinarith
    have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    have hden : (8e31 : ℝ) ≤ 2 * Real.pi * (X * Real.sqrt X) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsum : A17.Raw.E2b Q 500 7.5 + A17.Raw.E0b Q / X +
      A17.Raw.Vb Q 7.5 / (2 * Real.pi * (X * Real.sqrt X)) ≤ 2.2e-14 := by linarith
  have hsum0 : 0 ≤ A17.Raw.E2b Q 500 7.5 + A17.Raw.E0b Q / X +
      A17.Raw.Vb Q 7.5 / (2 * Real.pi * (X * Real.sqrt X)) := by
    have h1 : 0 ≤ A17.Raw.E2b Q 500 7.5 := by
      unfold A17.Raw.E2b
      have := sub_pos.mpr rhoB_lt_one
      have := sub_pos.mpr (rhoA_lt_one 7.5)
      have := EB_nonneg (by norm_num : (0 : ℝ) ≤ 500)
      have := EA_nonneg 500 7.5
      have := Z3_nonneg hQ1 500
      have := c3_500_nonneg
      positivity
    have h2 : 0 ≤ A17.Raw.E0b Q / X := div_nonneg (E0b_nonneg hQ1) hXpos.le
    have h3 : 0 ≤ A17.Raw.Vb Q 7.5 / (2 * Real.pi * (X * Real.sqrt X)) :=
      div_nonneg (Vb_nonneg hQ1 7.5) (by positivity)
    linarith
  have hsqpi : (1.253314 : ℝ) < Real.sqrt (Real.pi / 2) := sqrt_pi_div_two_gt
  rw [div_le_iff₀ (by linarith)]
  have hprod : Real.sqrt (Q : ℝ) * (A17.Raw.E2b Q 500 7.5 + A17.Raw.E0b Q / X +
      A17.Raw.Vb Q 7.5 / (2 * Real.pi * (X * Real.sqrt X))) ≤ 192 * 2.2e-14 :=
    mul_le_mul hsqQ hsum hsum0 (by norm_num)
  linarith

/-! ### Part 5: Master single-row reduction lemma -/

lemma row_bound_of_E1_bound {q Q : ℕ} (hq : 1 ≤ q) (hQ : q ≤ Q) (hQmax : Q ≤ 36720)
    {δ D x X ε : ℝ} (hD : D ≤ 7.5) (hδ : |δ| ≤ D)
    (hX7 : 7e20 ≤ X) (hx : X ≤ x)
    (hE1 : Real.sqrt (Q : ℝ) * A17.Raw.E1b Q 500 / Real.sqrt X / Real.sqrt (Real.pi / 2) + 5e-12 < ε) :
    Real.sqrt (Q : ℝ) * A17.Raw.err932N q 500 δ x / Real.sqrt (Real.pi / 2) + (1e-12 : ℝ) < ε := by
  have hXpos : 0 < X := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le hXpos hx
  have hQ1 : 1 ≤ Q := le_trans hq hQ
  have h1 : A17.Raw.err932N q 500 δ x ≤ A17.Raw.errNew q 500 δ x :=
    err932N_le_errNew hq hxpos
  have h2 : A17.Raw.errNew q 500 δ x ≤ A17.Raw.errNew Q 500 7.5 X :=
    errNew_mono hq hQ (by norm_num) (le_refl 7.5) (hδ.trans hD) hXpos hx
  have h3 : A17.Raw.err932N q 500 δ x ≤ A17.Raw.errNew Q 500 7.5 X := h1.trans h2
  have hsqpi : 0 < Real.sqrt (Real.pi / 2) := by linarith [sqrt_pi_div_two_gt]
  have hmul : Real.sqrt (Q : ℝ) * A17.Raw.err932N q 500 δ x / Real.sqrt (Real.pi / 2) ≤
      Real.sqrt (Q : ℝ) * A17.Raw.errNew Q 500 7.5 X / Real.sqrt (Real.pi / 2) := by
    gcongr
  have hsplit : Real.sqrt (Q : ℝ) * A17.Raw.errNew Q 500 7.5 X / Real.sqrt (Real.pi / 2) =
      Real.sqrt (Q : ℝ) * A17.Raw.E1b Q 500 / Real.sqrt X / Real.sqrt (Real.pi / 2) +
      Real.sqrt (Q : ℝ) * (A17.Raw.E2b Q 500 7.5 + A17.Raw.E0b Q / X +
        A17.Raw.Vb Q 7.5 / (2 * Real.pi * (X * Real.sqrt X))) / Real.sqrt (Real.pi / 2) := by
    unfold A17.Raw.errNew
    ring
  have htail := tail_terms_uniform_bound hQ1 hQmax hX7
  linarith

end MajorRaw
