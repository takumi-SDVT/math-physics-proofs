import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue

/-!
# G42 Sound Transcendental & Algebraic Enclosures

Kernel-verified rational enclosures for `exp`, `log`, `sqrt`, and rational `rpow`,
reusing the `G31.SoundArith` `sqDown` / `[2/1]` Padé machinery and adding a
4th-order polynomial lower bound for `log(1 + δ)` plus additional rational `rpow`
lemmas (`7/2`, `-1/3`, `5/2`, `17/6`, `8/3`).
-/

namespace G42

open Real

/-- Fixed-point repeated squaring `x ↦ ⌊x² / p⌋` (`k` iterations), reused from G31/A20. -/
def sqDown (p x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => let z := sqDown p x k; z * z / p

theorem floor_le (a d : ℕ) (hd : 0 < d) : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d := by
  rw [le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  exact_mod_cast Nat.div_mul_le_self a d

theorem ceil_ge (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / d ≤ (((a + (d - 1)) / d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  have h := Nat.mod_lt (a + (d - 1)) hd
  have e := Nat.mod_add_div (a + (d - 1)) d
  rw [Nat.mul_comm d] at e
  exact_mod_cast (show a ≤ (a + (d - 1)) / d * d by omega)

/-- Soundness of `sqDown`. -/
theorem sqDown_le_exp (p x : ℕ) (hp : 0 < p) (k : ℕ) (r : ℝ)
    (h : (x : ℝ) / p ≤ Real.exp (r / 2 ^ k)) :
    (sqDown p x k : ℝ) / p ≤ Real.exp r := by
  induction k generalizing r with
  | zero => simpa [sqDown] using h
  | succ k ih =>
    have z := ih (r / 2) (by rwa [div_div, ← pow_succ'])
    rw [sqDown]
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    calc
      ((sqDown p x k * sqDown p x k / p : ℕ) : ℝ) / p
        ≤ ((↑(sqDown p x k * sqDown p x k) : ℝ) / p) / p :=
          div_le_div_of_nonneg_right (floor_le _ _ hp) hpR.le
      _ = ((sqDown p x k : ℝ) / p) ^ 2 := by push_cast; ring
      _ ≤ (Real.exp (r / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) z _
      _ = Real.exp r := by rw [sq, ← Real.exp_add]; ring_nf

theorem sqDown_le_exp_of_lin (p x : ℕ) (hp : 0 < p) (k : ℕ) (r : ℝ)
    (h : (x : ℝ) / p ≤ 1 + r / 2 ^ k) :
    (sqDown p x k : ℝ) / p ≤ Real.exp r :=
  sqDown_le_exp p x hp k r (h.trans (by rw [add_comm]; exact Real.add_one_le_exp _))

/-- Computable lower bound on `p * exp(num / den)` via `k` squarings. -/
def expLowerPos (p num den k : ℕ) : ℕ :=
  sqDown p (p + p * num / (den * 2 ^ k)) k

theorem expLowerPos_le (p num den k : ℕ) (hp : 0 < p) (hd : 0 < den) :
    (expLowerPos p num den k : ℝ) / p ≤ Real.exp ((num : ℝ) / den) := by
  apply sqDown_le_exp_of_lin p _ hp k
  have hden2 : 0 < den * 2 ^ k := Nat.mul_pos hd (pow_pos (by decide) k)
  have hfl := floor_le (p * num) (den * 2 ^ k) hden2
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hdR : (0 : ℝ) < den := by exact_mod_cast hd
  calc
    ((p + p * num / (den * 2 ^ k) : ℕ) : ℝ) / p
      = ((p : ℝ) + ((p * num / (den * 2 ^ k) : ℕ) : ℝ)) / p := by push_cast; rfl
    _ ≤ ((p : ℝ) + (p * num : ℕ) / (den * 2 ^ k : ℕ)) / p :=
        div_le_div_of_nonneg_right (add_le_add le_rfl hfl) hpR.le
    _ = 1 + ((num : ℝ) / den) / 2 ^ k := by
        push_cast; field_simp

/-- Computable lower bound on `p * exp(-num / den)` via `k` squarings. -/
def expLowerNeg (p num den k : ℕ) : ℕ :=
  let q := den * 2 ^ k
  sqDown p (p - (p * num + (q - 1)) / q) k

theorem expLowerNeg_le (p num den k : ℕ) (hp : 0 < p) (hd : 0 < den) :
    (expLowerNeg p num den k : ℝ) / p ≤ Real.exp (-((num : ℝ) / den)) := by
  unfold expLowerNeg
  set q := den * 2 ^ k
  have hq : 0 < q := Nat.mul_pos hd (pow_pos (by decide) k)
  apply sqDown_le_exp p _ hp k
  by_cases hle : (p * num + (q - 1)) / q ≤ p
  · apply le_trans _ (Real.add_one_le_exp _)
    rw [Nat.cast_sub hle]
    have hce := ceil_ge (p * num) q hq
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hdR : (0 : ℝ) < den := by exact_mod_cast hd
    calc
      ((p : ℝ) - (((p * num + (q - 1)) / q : ℕ) : ℝ)) / p
        ≤ ((p : ℝ) - ((p * num : ℕ) : ℝ) / (q : ℝ)) / p :=
          div_le_div_of_nonneg_right (sub_le_sub_left hce _) hpR.le
      _ = -((num : ℝ) / den) / 2 ^ k + 1 := by
          dsimp [q]; push_cast; field_simp; ring
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

/-- Soundness of rational upper bound on `log(a / b)` via `expLowerPos`. -/
theorem log_div_le_of_expLowerPos (p a b un ud k : ℕ)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hud : 0 < ud)
    (hchk : a * p ≤ expLowerPos p un ud k * b) :
    Real.log ((a : ℝ) / b) ≤ (un : ℝ) / ud := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.log_le_iff_le_exp (div_pos haR hbR)]
  calc
    (a : ℝ) / b ≤ (expLowerPos p un ud k : ℝ) / p := by
      rw [div_le_div_iff₀ hbR hpR]
      exact_mod_cast hchk
    _ ≤ Real.exp ((un : ℝ) / ud) := expLowerPos_le p un ud k hp hud

/-- Soundness of rational lower bound on `log(a / b)` via `expLowerNeg`. -/
theorem le_log_div_of_expLowerNeg (p a b ln ld k : ℕ)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hld : 0 < ld)
    (hchk : b * p ≤ expLowerNeg p ln ld k * a) :
    (ln : ℝ) / ld ≤ Real.log ((a : ℝ) / b) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.le_log_iff_exp_le (div_pos haR hbR)]
  have h1 : (b : ℝ) / a ≤ Real.exp (-((ln : ℝ) / ld)) := by
    calc
      (b : ℝ) / a ≤ (expLowerNeg p ln ld k : ℝ) / p := by
        rw [div_le_div_iff₀ haR hpR]
        exact_mod_cast hchk
      _ ≤ Real.exp (-((ln : ℝ) / ld)) := expLowerNeg_le p ln ld k hp hld
  rw [Real.exp_neg, div_le_iff₀ haR, le_inv_mul_iff₀ (Real.exp_pos _)] at h1
  rw [le_div_iff₀ hbR]
  linarith

/-- `[2/1]` Padé upper bound: for `δ ≥ 0`, `log(1 + δ) ≤ δ * (6 + δ) / (6 + 4 * δ)`. -/
theorem log_one_add_le_pade {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.log (1 + δ) ≤ δ * (6 + δ) / (6 + 4 * δ) := by
  let g : ℝ → ℝ := fun x => x * (6 + x) / (6 + 4 * x) - Real.log (1 + x)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (4 * x ^ 3 / ((6 + 4 * x) ^ 2 * (1 + x))) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h64 : 6 + 4 * x ≠ 0 := by linarith
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => x * (6 + x)) (6 + 2 * x) x := by
      have h := (hasDerivAt_id' x).mul ((hasDerivAt_const x (6 : ℝ)).add (hasDerivAt_id' x))
      convert h using 1; simp only [Pi.add_apply]; ring
    have hd2 : HasDerivAt (fun x : ℝ => 6 + 4 * x) 4 x := by
      have h := (hasDerivAt_const x (6 : ℝ)).add ((hasDerivAt_id' x).const_mul (4 : ℝ))
      convert h using 1
      ring
    have hdq : HasDerivAt (fun x : ℝ => x * (6 + x) / (6 + 4 * x))
        (((6 + 2 * x) * (6 + 4 * x) - x * (6 + x) * 4) / (6 + 4 * x) ^ 2) x :=
      hd1.div hd2 h64
    have hdl : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) (0 + 1) x :=
        (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)
      convert h1.log h1x using 1; ring
    have hsub := hdq.sub hdl
    convert hsub using 1
    field_simp [h64, h1x]
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
      exact (hg_deriv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (0 : ℝ) ≤ x := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      positivity
  have h0 : g 0 ≤ g δ := hmono (Set.mem_Ici.mpr le_rfl) hδ hδ
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

/-- 4th-order alternating Taylor lower bound: for `δ ≥ 0`,
    `δ - δ^2 / 2 + δ^3 / 3 - δ^4 / 4 ≤ log(1 + δ)`. -/
theorem poly_le_log_one_add {δ : ℝ} (hδ : 0 ≤ δ) :
    δ - δ ^ 2 / 2 + δ ^ 3 / 3 - δ ^ 4 / 4 ≤ Real.log (1 + δ) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (x ^ 4 / (1 + x)) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hdl : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) (0 + 1) x :=
        (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)
      convert h1.log h1x using 1; ring
    have hdp : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
        (1 - x + x ^ 2 - x ^ 3) x := by
      have h1 := hasDerivAt_id' x
      have h2 := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      have h3 := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      have h4 := (hasDerivAt_pow 4 x).div_const (4 : ℝ)
      convert ((h1.sub h2).add h3).sub h4 using 1
      ring
    have hsub := hdl.sub hdp
    convert hsub using 1
    field_simp [h1x]
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
      exact (hg_deriv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (0 : ℝ) ≤ x := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      positivity
  have h0 : g 0 ≤ g δ := hmono (Set.mem_Ici.mpr le_rfl) hδ hδ
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

/-- Square root upper bound from squaring. -/
theorem sqrt_le_of_sq {x u : ℝ} (hu : 0 ≤ u) (h : x ≤ u ^ 2) : Real.sqrt x ≤ u := by
  rw [Real.sqrt_le_left hu]
  exact h

/-- Square root lower bound from squaring. -/
theorem le_sqrt_of_sq {x l : ℝ} (hl : 0 ≤ l) (h : l ^ 2 ≤ x) : l ≤ Real.sqrt x := by
  rw [Real.le_sqrt hl (le_trans (sq_nonneg l) h)]
  exact h

/-- Cube root lower bound: `0 ≤ l`, `l^3 ≤ x` implies `l ≤ x^(1/3)`. -/
theorem le_rpow_one_third {x l : ℝ} (hl : 0 ≤ l) (h : l ^ 3 ≤ x) :
    l ≤ x ^ ((1 : ℝ) / 3) := by
  calc
    l = l ^ ((3 : ℝ) * ((1 : ℝ) / 3)) := by norm_num
    _ = (l ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by rw [Real.rpow_mul hl]
    _ = (l ^ 3) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_natCast l 3]; norm_num
    _ ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (pow_nonneg hl 3) h (by norm_num)

/-- `x^(-1/6) ≤ u` from `1 ≤ x * u^6` (for `0 < x`, `0 < u`). -/
theorem rpow_neg_one_sixth_le {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (h : 1 ≤ x * u ^ 6) :
    x ^ (-(1 : ℝ) / 6) ≤ u := by
  have hinv : x⁻¹ ≤ u ^ 6 := by
    rw [inv_le_iff_one_le_mul₀' hx]
    exact h
  have h1 : (x⁻¹) ^ ((1 : ℝ) / 6) ≤ u := by
    calc
      (x⁻¹) ^ ((1 : ℝ) / 6) ≤ (u ^ 6) ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hinv (by norm_num)
      _ = (u ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_natCast u 6]; norm_num
      _ = u ^ ((6 : ℝ) * ((1 : ℝ) / 6)) := by rw [← Real.rpow_mul hu.le]
      _ = u := by norm_num
  have h2 : x ^ (-(1 : ℝ) / 6) = (x⁻¹) ^ ((1 : ℝ) / 6) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    ring_nf
  rwa [h2]

/-- `x^(-1/3) ≤ u` from `1 ≤ x * u^3` (for `0 < x`, `0 < u`). -/
theorem rpow_neg_one_third_le {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (h : 1 ≤ x * u ^ 3) :
    x ^ (-(1 : ℝ) / 3) ≤ u := by
  have hinv : x⁻¹ ≤ u ^ 3 := by
    rw [inv_le_iff_one_le_mul₀' hx]
    exact h
  have h1 : (x⁻¹) ^ ((1 : ℝ) / 3) ≤ u := by
    calc
      (x⁻¹) ^ ((1 : ℝ) / 3) ≤ (u ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hinv (by norm_num)
      _ = (u ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_natCast u 3]; norm_num
      _ = u ^ ((3 : ℝ) * ((1 : ℝ) / 3)) := by rw [← Real.rpow_mul hu.le]
      _ = u := by norm_num
  have h2 : x ^ (-(1 : ℝ) / 3) = (x⁻¹) ^ ((1 : ℝ) / 3) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    ring_nf
  rwa [h2]

/-- `x^(3/2) ≤ u` from `x^3 ≤ u^2` (for `0 ≤ x`, `0 ≤ u`). -/
theorem rpow_three_halves_le {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : x ^ 3 ≤ u ^ 2) :
    x ^ ((3 : ℝ) / 2) ≤ u := by
  calc
    x ^ ((3 : ℝ) / 2) = (x ^ (3 : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_mul hx]; norm_num
    _ = (x ^ 3) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast x 3]; norm_num
    _ = Real.sqrt (x ^ 3) := by rw [← Real.sqrt_eq_rpow]
    _ ≤ u := sqrt_le_of_sq hu h

/-- `x^(5/2) ≤ u` from `x^5 ≤ u^2` (for `0 ≤ x`, `0 ≤ u`). -/
theorem rpow_five_halves_le {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : x ^ 5 ≤ u ^ 2) :
    x ^ ((5 : ℝ) / 2) ≤ u := by
  calc
    x ^ ((5 : ℝ) / 2) = (x ^ (5 : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_mul hx]; norm_num
    _ = (x ^ 5) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast x 5]; norm_num
    _ = Real.sqrt (x ^ 5) := by rw [← Real.sqrt_eq_rpow]
    _ ≤ u := sqrt_le_of_sq hu h

/-- `x^(7/2) ≤ u` from `x^7 ≤ u^2` (for `0 ≤ x`, `0 ≤ u`). -/
theorem rpow_seven_halves_le {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : x ^ 7 ≤ u ^ 2) :
    x ^ ((7 : ℝ) / 2) ≤ u := by
  calc
    x ^ ((7 : ℝ) / 2) = (x ^ (7 : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_mul hx]; norm_num
    _ = (x ^ 7) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast x 7]; norm_num
    _ = Real.sqrt (x ^ 7) := by rw [← Real.sqrt_eq_rpow]
    _ ≤ u := sqrt_le_of_sq hu h

/-- `l ≤ x^(7/2)` from `l^2 ≤ x^7` (for `0 ≤ x`, `0 ≤ l`). -/
theorem le_rpow_seven_halves {x l : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (h : l ^ 2 ≤ x ^ 7) :
    l ≤ x ^ ((7 : ℝ) / 2) := by
  calc
    l ≤ Real.sqrt (x ^ 7) := le_sqrt_of_sq hl h
    _ = (x ^ 7) ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow]
    _ = (x ^ (7 : ℝ)) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast x 7]; norm_num
    _ = x ^ ((7 : ℝ) / 2) := by rw [← Real.rpow_mul hx]; norm_num

/-- `x^(3 - 1/6) ≤ u` from `x^17 ≤ u^6` (for `0 ≤ x`, `0 ≤ u`). -/
theorem rpow_seventeen_sixths_le {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : x ^ 17 ≤ u ^ 6) :
    x ^ ((3 : ℝ) - 1 / 6) ≤ u := by
  have heq : (3 : ℝ) - 1 / 6 = (17 : ℝ) * ((1 : ℝ) / 6) := by norm_num
  rw [heq, Real.rpow_mul hx]
  calc
    (x ^ (17 : ℝ)) ^ ((1 : ℝ) / 6) = (x ^ 17) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_natCast x 17]; norm_num
    _ ≤ (u ^ 6) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (pow_nonneg hx 17) h (by norm_num)
    _ = (u ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_natCast u 6]; norm_num
    _ = u ^ ((6 : ℝ) * ((1 : ℝ) / 6)) := by rw [← Real.rpow_mul hu]
    _ = u := by norm_num

/-- `x^(3 - 1/3) ≤ u` from `x^8 ≤ u^3` (for `0 ≤ x`, `0 ≤ u`). -/
theorem rpow_eight_thirds_le {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : x ^ 8 ≤ u ^ 3) :
    x ^ ((3 : ℝ) - 1 / 3) ≤ u := by
  have heq : (3 : ℝ) - 1 / 3 = (8 : ℝ) * ((1 : ℝ) / 3) := by norm_num
  rw [heq, Real.rpow_mul hx]
  calc
    (x ^ (8 : ℝ)) ^ ((1 : ℝ) / 3) = (x ^ 8) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast x 8]; norm_num
    _ ≤ (u ^ 3) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (pow_nonneg hx 8) h (by norm_num)
    _ = (u ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_natCast u 3]; norm_num
    _ = u ^ ((3 : ℝ) * ((1 : ℝ) / 3)) := by rw [← Real.rpow_mul hu]
    _ = u := by norm_num

end G42
