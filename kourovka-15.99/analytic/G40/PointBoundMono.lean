import G31.Spec
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Max

/-!
# G40: PointBound Monotonicity and Finite-Maximum Seam

Proves the missing calculus and finite-maximum seam for `G31.pointBound` and
`G31.branchBinBound` from `G31/Spec.lean` without modifying any `G31` definitions:

1. `pointBoundConstZ`: exact constant-`z` version of `G31.pointBound`, with
   `pointBound_eq_constZ : G31.pointBound logXlo t = pointBoundConstZ logXlo t (G31.z t)` by `rfl`.
2. Numerical log bounds (`DFLOOR > 2.6`, `log t > 8`, `LO4 + log t > 9.39` for `t ≥ 2999`)
   and exact derivative estimates following R12b §4 on both the clamped (`d = DFLOOR`) and
   unclamped (`d = CLOG + logXlo / 3 - log t`) branches, joined at the clamp transition.
3. Antitonicity of `pointBoundConstZ logXlo · Zt` on `t ≥ 2999` for fixed `logXlo` and `Zt ≥ 1`.
4. Antitonicity of `pointBoundConstZ · t Zt` in `logXlo` for fixed `Zt ≥ 1` and `t ≥ 2999`
   (and corollary for `G31.pointBound`).
5. Monotonicity of `pointBoundConstZ logXlo t ·` in `Zt ≥ 1` for `t ≥ 2999`.
6. Finite-maximum seam on `[tlo, tmax]` (`tlo ≥ 2999`): `G31.pointBound logXlo t` is bounded
   by its value at `tlo` or at an actual primorial jump `2 * P m ∈ [tlo, tmax]`, plus the
   direct bridge to `G31.branchBinBound`.
-/

namespace G40

open Real G31

/-! ## 1. Constant-`z` version of `G31.pointBound` -/

/-- Constant-`z` version of `G31.pointBound`, matching `G31/Spec.lean` verbatim. -/
noncomputable def pointBoundConstZ (logXlo t Zt : ℝ) : ℝ :=
  let lt := Real.log t
  let st := Real.sqrt t
  let d := max DFLOOR (CLOG + logXlo / 3 - lt)
  let R := (27125 / 100000 : ℝ) * Real.log (1 + (LO4 + lt) / (2 * d)) + (41415 / 100000)
  let L := Zt * ((325 / 100 : ℝ) * lt + (782 / 100)) + (1366 / 100) * lt + (3755 / 100)
  ((R * lt + (8764 / 10000)) * Real.sqrt Zt + (2526 / 1000)) / st + 2 * L / t

/-- Exact definitional (`rfl`) substitution `Zt = G31.z t`. -/
theorem pointBound_eq_constZ (logXlo t : ℝ) :
    pointBound logXlo t = pointBoundConstZ logXlo t (z t) := rfl

/-! ## 2. Numerical bounds for R12b §4 (`t ≥ 2999`) -/

/-- Upper bound `exp (65 / 100) < 19156 / 10000` via Taylor series (`Real.exp_bound`). -/
lemma exp_065_lt : Real.exp (65 / 100 : ℝ) < 19156 / 10000 := by
  have h := Real.exp_bound (x := (65 / 100 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have hsum : (∑ m ∈ Finset.range 8, (65 / 100 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(65 / 100 : ℝ)| ^ 8 * ((8 + 1 : ℕ) / ((8 : ℕ).factorial * (8 : ℕ))) < 19156 / 10000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h.2]

/-- `DFLOOR = log (27 / 2.004) > 2.6`. -/
theorem DFLOOR_gt_26 : (26 / 10 : ℝ) < DFLOOR := by
  unfold DFLOOR
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp : Real.exp (26 / 10 : ℝ) = (Real.exp (65 / 100 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp]
  have hpos : 0 ≤ Real.exp (65 / 100 : ℝ) := (Real.exp_pos _).le
  have hpow : (Real.exp (65 / 100 : ℝ)) ^ 4 < (19156 / 10000 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ exp_065_lt hpos (by norm_num)
  linarith [hpow, show (19156 / 10000 : ℝ) ^ 4 < 27 / (2004 / 1000) by norm_num]

theorem DFLOOR_pos : 0 < DFLOOR :=
  lt_trans (by norm_num) DFLOOR_gt_26

/-- `log 2999 > 8` (so `1 / log t < 0.125 < 0.126` for `t ≥ 2999`). -/
theorem log_2999_gt_8 : (8 : ℝ) < Real.log 2999 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp : Real.exp (8 : ℝ) = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp]
  have hpow : (Real.exp 1) ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  linarith [hpow, show (2.7182818286 : ℝ) ^ 8 < 2999 by norm_num]

/-- Upper bound `exp (39 / 100) < 1477 / 1000` via Taylor series (`Real.exp_bound`). -/
lemma exp_039_lt : Real.exp (39 / 100 : ℝ) < 1477 / 1000 := by
  have h := Real.exp_bound (x := (39 / 100 : ℝ)) (n := 6) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have hsum : (∑ m ∈ Finset.range 6, (39 / 100 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(39 / 100 : ℝ)| ^ 6 * ((6 + 1 : ℕ) / ((6 : ℕ).factorial * (6 : ℕ))) < 1477 / 1000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h.2]

/-- `LO4 + log t = log (4 * t) > 9.39` for `t ≥ 2999`. -/
theorem u_gt_939 {t : ℝ} (ht : 2999 ≤ t) : (939 / 100 : ℝ) < LO4 + Real.log t := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hLO4 : LO4 + Real.log t = Real.log (4 * t) := by
    unfold LO4
    rw [Real.log_mul (by norm_num) htpos.ne']
  rw [hLO4, Real.lt_log_iff_exp_lt (by linarith)]
  have hexp : Real.exp (939 / 100 : ℝ) = (Real.exp 1) ^ 9 * Real.exp (39 / 100 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
  rw [hexp]
  have hpow : (Real.exp 1) ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hmul : (Real.exp 1) ^ 9 * Real.exp (39 / 100 : ℝ) <
      (2.7182818286 : ℝ) ^ 9 * (1477 / 1000 : ℝ) :=
    mul_lt_mul'' hpow exp_039_lt (pow_nonneg (Real.exp_pos 1).le 9) (Real.exp_pos _).le
  have hnum : (2.7182818286 : ℝ) ^ 9 * (1477 / 1000 : ℝ) < 4 * 2999 := by norm_num
  linarith

/-- `log t > 8` for `t ≥ 2999`. -/
theorem log_gt_8 {t : ℝ} (ht : 2999 ≤ t) : (8 : ℝ) < Real.log t :=
  lt_of_lt_of_le log_2999_gt_8 (Real.log_le_log (by norm_num) ht)

/-- `1 / log t < 0.126` for `t ≥ 2999`. -/
theorem inv_log_lt_0126 {t : ℝ} (ht : 2999 ≤ t) : 1 / Real.log t < 126 / 1000 := by
  have h8 : (8 : ℝ) < Real.log t := log_gt_8 ht
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Key R12b §4 numeric inequality: `(0.27125 / 0.41415) * (1 / u + 1 / d) < 0.323`
when `u > 9.39` and `d > 2.6`. -/
theorem r12b_logderiv_lt_0323 {u d : ℝ} (hu : 939 / 100 < u) (hd : 26 / 10 < d) :
    ((27125 / 100000 : ℝ) / (41415 / 100000)) * (1 / u + 1 / d) < 323 / 1000 := by
  have h1 : 1 / u < 1 / (939 / 100 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hu
  have h2 : 1 / d < 1 / (26 / 10 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hd
  have hsum : 1 / u + 1 / d < 1 / (939 / 100 : ℝ) + 1 / (26 / 10 : ℝ) := add_lt_add h1 h2
  have hc : (0 : ℝ) < (27125 / 100000 : ℝ) / (41415 / 100000) := by norm_num
  have hmul := mul_lt_mul_of_pos_left hsum hc
  linarith [hmul, show ((27125 / 100000 : ℝ) / (41415 / 100000)) *
      (1 / (939 / 100 : ℝ) + 1 / (26 / 10 : ℝ)) < 323 / 1000 by norm_num]

/-! ## 3. Derivative & Antitonicity of `R(t) * log t / sqrt t` on Clamped & Unclamped Branches -/

/-- `R` as a function of `t` given a branch function `d : ℝ → ℝ`. -/
noncomputable def ROf (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  (27125 / 100000 : ℝ) * Real.log (1 + (LO4 + Real.log t) / (2 * d t)) + (41415 / 100000)

/-- The main term `R(t) * log t / sqrt t` for a branch function `d : ℝ → ℝ`. -/
noncomputable def mainTerm (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  ROf d t * Real.log t / Real.sqrt t

/-- Clamped branch `d(t) = DFLOOR`. -/
noncomputable def dClamped (_ : ℝ) : ℝ := DFLOOR

/-- Unclamped branch `d(t) = CLOG + logXlo / 3 - log t`. -/
noncomputable def dUnclamped (logXlo t : ℝ) : ℝ := CLOG + logXlo / 3 - Real.log t

/-- Clamp transition point `t* = exp (CLOG + logXlo / 3 - DFLOOR)`. -/
noncomputable def tClamp (logXlo : ℝ) : ℝ := Real.exp (CLOG + logXlo / 3 - DFLOOR)

lemma ROf_gt_c2 {d : ℝ → ℝ} {t : ℝ} (ht : 2999 ≤ t) (hd : 0 < d t) :
    (41415 / 100000 : ℝ) < ROf d t := by
  unfold ROf
  have hu : 0 < LO4 + Real.log t := lt_trans (by norm_num) (u_gt_939 ht)
  have hq : 0 < (LO4 + Real.log t) / (2 * d t) := div_pos hu (by linarith)
  have hlog : 0 < Real.log (1 + (LO4 + Real.log t) / (2 * d t)) :=
    Real.log_pos (by linarith)
  linarith [mul_pos (show (0 : ℝ) < 27125 / 100000 by norm_num) hlog]

/-- Generic derivative of `mainTerm d` when `HasDerivAt (ROf d) r' t`. -/
lemma hasDerivAt_mainTerm {d : ℝ → ℝ} {t r' : ℝ} (ht : 0 < t)
    (hR : HasDerivAt (ROf d) r' t) :
    HasDerivAt (mainTerm d)
      (((r' * Real.log t + ROf d t * t⁻¹) * Real.sqrt t -
        ROf d t * Real.log t * (2 * Real.sqrt t)⁻¹) / t) t := by
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hnum : HasDerivAt (fun x => ROf d x * Real.log x)
      (r' * Real.log t + ROf d t * t⁻¹) t := hR.mul hlog
  have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt t)⁻¹ t := by
    simpa [one_div] using Real.hasDerivAt_sqrt ht.ne'
  have hdiv := hnum.div hsqrt (Real.sqrt_pos.mpr ht).ne'
  have hfun : (fun x => ROf d x * Real.log x) / Real.sqrt = mainTerm d := by
    funext x; rfl
  rw [hfun, Real.sq_sqrt ht.le] at hdiv
  exact hdiv

/-- Sign criterion: if `t * r' / ROf d t + 1 / log t ≤ 1 / 2`, then the derivative of
`mainTerm d` at `t` is nonpositive. -/
lemma mainTerm_deriv_nonpos_of_logderiv {d : ℝ → ℝ} {t r' : ℝ}
    (ht : 2999 ≤ t) (hd : 0 < d t)
    (hbound : t * r' / ROf d t + 1 / Real.log t ≤ 1 / 2) :
    ((r' * Real.log t + ROf d t * t⁻¹) * Real.sqrt t -
      ROf d t * Real.log t * (2 * Real.sqrt t)⁻¹) / t ≤ 0 := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hlt : 0 < Real.log t := lt_trans (by norm_num) (log_gt_8 ht)
  have hR : 0 < ROf d t := lt_trans (by norm_num) (ROf_gt_c2 ht hd)
  have heq :
      ((r' * Real.log t + ROf d t * t⁻¹) * Real.sqrt t -
        ROf d t * Real.log t * (2 * Real.sqrt t)⁻¹) / t =
      (ROf d t * Real.log t / (t * Real.sqrt t)) *
        (t * r' / ROf d t + 1 / Real.log t - 1 / 2) := by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
    field_simp [htpos.ne', hst.ne', hlt.ne', hR.ne']
    rw [hsq]
    ring
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (mul_nonneg hR.le hlt.le) (mul_nonneg htpos.le hst.le))
    (by linarith)

/-- Exact derivative of `ROf dClamped` at `t ≥ 2999`. -/
lemma hasDerivAt_ROf_clamped {t : ℝ} (ht : 2999 ≤ t) :
    HasDerivAt (ROf dClamped)
      ((27125 / 100000 : ℝ) * (1 / (t * (2 * DFLOOR + (LO4 + Real.log t))))) t := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hdpos : 0 < DFLOOR := DFLOOR_pos
  have hu : 0 < LO4 + Real.log t := lt_trans (by norm_num) (u_gt_939 ht)
  have harg : 0 < 1 + (LO4 + Real.log t) / (2 * DFLOOR) := by positivity
  have h1 : HasDerivAt (fun x => LO4 + Real.log x) t⁻¹ t :=
    (Real.hasDerivAt_log htpos.ne').const_add LO4
  have h2 : HasDerivAt (fun x => (LO4 + Real.log x) / (2 * DFLOOR)) (t⁻¹ / (2 * DFLOOR)) t :=
    h1.div_const (2 * DFLOOR)
  have hinner : HasDerivAt (fun x => 1 + (LO4 + Real.log x) / (2 * DFLOOR))
      (t⁻¹ / (2 * DFLOOR)) t := h2.const_add 1
  have hlog : HasDerivAt (fun x => Real.log (1 + (LO4 + Real.log x) / (2 * DFLOOR)))
      ((t⁻¹ / (2 * DFLOOR)) / (1 + (LO4 + Real.log t) / (2 * DFLOOR))) t :=
    hinner.log harg.ne'
  have hfull : HasDerivAt (ROf dClamped)
      ((27125 / 100000 : ℝ) * ((t⁻¹ / (2 * DFLOOR)) / (1 + (LO4 + Real.log t) / (2 * DFLOOR)))) t :=
    (hlog.const_mul (27125 / 100000 : ℝ)).add_const (41415 / 100000 : ℝ)
  convert hfull using 1
  have hden : 2 * DFLOOR + (LO4 + Real.log t) ≠ 0 := by linarith
  field_simp [htpos.ne', hdpos.ne', hden]

/-- Exact log-derivative bound for clamped `R`: `t * R'/R ≤ (0.27125/0.41415) * (1/u + 1/d) < 0.323`. -/
lemma logderiv_ROf_clamped_lt {t : ℝ} (ht : 2999 ≤ t) :
    t * ((27125 / 100000 : ℝ) * (1 / (t * (2 * DFLOOR + (LO4 + Real.log t))))) /
      ROf dClamped t < 323 / 1000 := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hd26 : (26 / 10 : ℝ) < DFLOOR := DFLOOR_gt_26
  have hu939 : (939 / 100 : ℝ) < LO4 + Real.log t := u_gt_939 ht
  have hR : (41415 / 100000 : ℝ) < ROf dClamped t := ROf_gt_c2 ht DFLOOR_pos
  have hRpos : 0 < ROf dClamped t := lt_trans (by norm_num) hR
  have hden_pos : 0 < 2 * DFLOOR + (LO4 + Real.log t) := by linarith
  have hsimp :
      t * ((27125 / 100000 : ℝ) * (1 / (t * (2 * DFLOOR + (LO4 + Real.log t))))) /
        ROf dClamped t =
      ((27125 / 100000 : ℝ) / ROf dClamped t) * (1 / (2 * DFLOOR + (LO4 + Real.log t))) := by
    field_simp [htpos.ne', hden_pos.ne', hRpos.ne']
  rw [hsimp]
  have h1 : (27125 / 100000 : ℝ) / ROf dClamped t ≤ (27125 / 100000 : ℝ) / (41415 / 100000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR.le
  have h2 : 1 / (2 * DFLOOR + (LO4 + Real.log t)) ≤ 1 / (LO4 + Real.log t) + 1 / DFLOOR := by
    have hle : 1 / (2 * DFLOOR + (LO4 + Real.log t)) ≤ 1 / (LO4 + Real.log t) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hpos : 0 ≤ 1 / DFLOOR := by positivity
    linarith
  have h3 : ((27125 / 100000 : ℝ) / ROf dClamped t) * (1 / (2 * DFLOOR + (LO4 + Real.log t))) ≤
      ((27125 / 100000 : ℝ) / (41415 / 100000)) * (1 / (LO4 + Real.log t) + 1 / DFLOOR) :=
    mul_le_mul h1 h2 (by positivity) (by norm_num)
  exact lt_of_le_of_lt h3 (r12b_logderiv_lt_0323 hu939 hd26)

/-- Clamped `mainTerm dClamped` is antitone on `[2999, ∞)`. -/
theorem mainTerm_clamped_antitoneOn :
    AntitoneOn (mainTerm dClamped) (Set.Ici 2999) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2999)
  · intro t ht
    exact (hasDerivAt_mainTerm (lt_of_lt_of_le (by norm_num) ht)
      (hasDerivAt_ROf_clamped ht)).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : 2999 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    exact (hasDerivAt_mainTerm (lt_of_lt_of_le (by norm_num) ht')
      (hasDerivAt_ROf_clamped ht')).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 2999 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    rw [(hasDerivAt_mainTerm (lt_of_lt_of_le (by norm_num) ht')
      (hasDerivAt_ROf_clamped ht')).deriv]
    apply mainTerm_deriv_nonpos_of_logderiv ht' DFLOOR_pos
    have h1 := logderiv_ROf_clamped_lt ht'
    have h2 := inv_log_lt_0126 ht'
    linarith

/-- Exact derivative of `ROf (dUnclamped logXlo)` at `t ≥ 2999` with `dUnclamped logXlo t ≥ DFLOOR`. -/
lemma hasDerivAt_ROf_unclamped {logXlo t : ℝ} (ht : 2999 ≤ t)
    (hd : DFLOOR ≤ dUnclamped logXlo t) :
    HasDerivAt (ROf (dUnclamped logXlo))
      ((27125 / 100000 : ℝ) *
        ((dUnclamped logXlo t + (LO4 + Real.log t)) /
          (t * dUnclamped logXlo t * (2 * dUnclamped logXlo t + (LO4 + Real.log t))))) t := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hdpos : 0 < dUnclamped logXlo t := lt_of_lt_of_le DFLOOR_pos hd
  have hu : 0 < LO4 + Real.log t := lt_trans (by norm_num) (u_gt_939 ht)
  have harg : 0 < 1 + (LO4 + Real.log t) / (2 * dUnclamped logXlo t) := by positivity
  have hu_deriv : HasDerivAt (fun x => LO4 + Real.log x) t⁻¹ t :=
    (Real.hasDerivAt_log htpos.ne').const_add LO4
  have hsub : HasDerivAt (dUnclamped logXlo) (-t⁻¹) t :=
    (Real.hasDerivAt_log htpos.ne').const_sub (CLOG + logXlo / 3)
  have hd_deriv : HasDerivAt (fun x => 2 * dUnclamped logXlo x) (2 * (-t⁻¹)) t :=
    hsub.const_mul 2
  have hq_deriv : HasDerivAt (fun x => (LO4 + Real.log x) / (2 * dUnclamped logXlo x))
      ((t⁻¹ * (2 * dUnclamped logXlo t) - (LO4 + Real.log t) * (2 * (-t⁻¹))) /
        (2 * dUnclamped logXlo t) ^ 2) t :=
    hu_deriv.div hd_deriv (by linarith)
  have h1q_deriv : HasDerivAt (fun x => 1 + (LO4 + Real.log x) / (2 * dUnclamped logXlo x))
      ((t⁻¹ * (2 * dUnclamped logXlo t) - (LO4 + Real.log t) * (2 * (-t⁻¹))) /
        (2 * dUnclamped logXlo t) ^ 2) t :=
    hq_deriv.const_add 1
  have hlog : HasDerivAt
      (fun x => Real.log (1 + (LO4 + Real.log x) / (2 * dUnclamped logXlo x)))
      (((t⁻¹ * (2 * dUnclamped logXlo t) - (LO4 + Real.log t) * (2 * (-t⁻¹))) /
        (2 * dUnclamped logXlo t) ^ 2) /
        (1 + (LO4 + Real.log t) / (2 * dUnclamped logXlo t))) t :=
    h1q_deriv.log harg.ne'
  have hfull : HasDerivAt (ROf (dUnclamped logXlo))
      ((27125 / 100000 : ℝ) *
        (((t⁻¹ * (2 * dUnclamped logXlo t) - (LO4 + Real.log t) * (2 * (-t⁻¹))) /
          (2 * dUnclamped logXlo t) ^ 2) /
          (1 + (LO4 + Real.log t) / (2 * dUnclamped logXlo t)))) t :=
    (hlog.const_mul (27125 / 100000 : ℝ)).add_const (41415 / 100000 : ℝ)
  convert hfull using 1
  have hden : 2 * dUnclamped logXlo t + (LO4 + Real.log t) ≠ 0 := by linarith
  field_simp [htpos.ne', hdpos.ne', hden]
  ring

/-- Exact log-derivative bound for unclamped `R`:
`t * R'/R ≤ (0.27125/0.41415) * (1/u + 1/d) < 0.323`. -/
lemma logderiv_ROf_unclamped_lt {logXlo t : ℝ} (ht : 2999 ≤ t)
    (hd : DFLOOR ≤ dUnclamped logXlo t) :
    t * ((27125 / 100000 : ℝ) *
      ((dUnclamped logXlo t + (LO4 + Real.log t)) /
        (t * dUnclamped logXlo t * (2 * dUnclamped logXlo t + (LO4 + Real.log t))))) /
      ROf (dUnclamped logXlo) t < 323 / 1000 := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hd26 : (26 / 10 : ℝ) < dUnclamped logXlo t := lt_of_lt_of_le DFLOOR_gt_26 hd
  have hdpos : 0 < dUnclamped logXlo t := lt_trans (by norm_num) hd26
  have hu939 : (939 / 100 : ℝ) < LO4 + Real.log t := u_gt_939 ht
  have hupos : 0 < LO4 + Real.log t := lt_trans (by norm_num) hu939
  have hR : (41415 / 100000 : ℝ) < ROf (dUnclamped logXlo) t := ROf_gt_c2 ht hdpos
  have hRpos : 0 < ROf (dUnclamped logXlo) t := lt_trans (by norm_num) hR
  have hden_pos : 0 < 2 * dUnclamped logXlo t + (LO4 + Real.log t) := by linarith
  set d := dUnclamped logXlo t
  set u := LO4 + Real.log t
  have hsimp :
      t * ((27125 / 100000 : ℝ) * ((d + u) / (t * d * (2 * d + u)))) /
        ROf (dUnclamped logXlo) t =
      ((27125 / 100000 : ℝ) / ROf (dUnclamped logXlo) t) *
        ((d + u) / (d * (2 * d + u))) := by
    field_simp [htpos.ne', hdpos.ne', hden_pos.ne', hRpos.ne']
  rw [hsimp]
  have h1 : (27125 / 100000 : ℝ) / ROf (dUnclamped logXlo) t ≤
      (27125 / 100000 : ℝ) / (41415 / 100000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR.le
  have h2 : (d + u) / (d * (2 * d + u)) ≤ 1 / u + 1 / d := by
    rw [div_add_div _ _ hupos.ne' hdpos.ne',
      div_le_div_iff₀ (mul_pos hdpos hden_pos) (mul_pos hupos hdpos)]
    have hdiff : (1 * d + u * 1) * (d * (2 * d + u)) - (d + u) * (u * d) =
        2 * d ^ 2 * (d + u) := by ring
    have hnonneg : 0 ≤ 2 * d ^ 2 * (d + u) := by positivity
    linarith
  have h3 : ((27125 / 100000 : ℝ) / ROf (dUnclamped logXlo) t) *
      ((d + u) / (d * (2 * d + u))) ≤
      ((27125 / 100000 : ℝ) / (41415 / 100000)) * (1 / u + 1 / d) :=
    mul_le_mul h1 h2 (by positivity) (by norm_num)
  exact lt_of_le_of_lt h3 (r12b_logderiv_lt_0323 hu939 hd26)

/-- Unclamped `mainTerm (dUnclamped logXlo)` is antitone on `[2999, tClamp logXlo]`. -/
theorem mainTerm_unclamped_antitoneOn (logXlo : ℝ) :
    AntitoneOn (mainTerm (dUnclamped logXlo)) (Set.Icc 2999 (tClamp logXlo)) := by
  have hd_ge : ∀ t ∈ Set.Icc (2999 : ℝ) (tClamp logXlo), DFLOOR ≤ dUnclamped logXlo t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have hlog : Real.log t ≤ CLOG + logXlo / 3 - DFLOOR := by
      have h1 := Real.log_le_log htpos ht.2
      rwa [show tClamp logXlo = Real.exp (CLOG + logXlo / 3 - DFLOOR) from rfl,
        Real.log_exp] at h1
    unfold dUnclamped
    linarith
  apply antitoneOn_of_deriv_nonpos (convex_Icc 2999 (tClamp logXlo))
  · intro t ht
    exact (hasDerivAt_mainTerm (lt_of_lt_of_le (by norm_num) ht.1)
      (hasDerivAt_ROf_unclamped ht.1 (hd_ge t ht))).continuousAt.continuousWithinAt
  · intro t ht
    have ht' := interior_subset ht
    exact (hasDerivAt_mainTerm (lt_of_lt_of_le (by norm_num) ht'.1)
      (hasDerivAt_ROf_unclamped ht'.1 (hd_ge t ht'))).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(hasDerivAt_mainTerm (lt_of_lt_of_le (by norm_num) ht'.1)
      (hasDerivAt_ROf_unclamped ht'.1 (hd_ge t ht'))).deriv]
    apply mainTerm_deriv_nonpos_of_logderiv ht'.1 (lt_of_lt_of_le DFLOOR_pos (hd_ge t ht'))
    have h1 := logderiv_ROf_unclamped_lt ht'.1 (hd_ge t ht')
    have h2 := inv_log_lt_0126 ht'.1
    linarith

/-- Full `d(t) = max DFLOOR (CLOG + logXlo / 3 - log t)` matches `dUnclamped` for `t ≤ tClamp`
and `dClamped` for `tClamp ≤ t`. -/
noncomputable def dFull (logXlo t : ℝ) : ℝ :=
  max DFLOOR (CLOG + logXlo / 3 - Real.log t)

lemma dFull_eq_unclamped {logXlo t : ℝ} (htpos : 0 < t) (ht : t ≤ tClamp logXlo) :
    dFull logXlo t = dUnclamped logXlo t := by
  have hlog : Real.log t ≤ CLOG + logXlo / 3 - DFLOOR := by
    have h1 := Real.log_le_log htpos ht
    rwa [show tClamp logXlo = Real.exp (CLOG + logXlo / 3 - DFLOOR) from rfl,
      Real.log_exp] at h1
  unfold dFull dUnclamped
  exact max_eq_right (by linarith)

lemma dFull_eq_clamped {logXlo t : ℝ} (ht : tClamp logXlo ≤ t) :
    dFull logXlo t = dClamped t := by
  have hlog : CLOG + logXlo / 3 - DFLOOR ≤ Real.log t := by
    have h1 := Real.log_le_log (Real.exp_pos (CLOG + logXlo / 3 - DFLOOR)) ht
    rwa [Real.log_exp] at h1
  unfold dFull dClamped
  exact max_eq_left (by linarith)

/-- Join at the clamp transition `tClamp logXlo`: `mainTerm (dFull logXlo)` is antitone on
`[2999, ∞)`. -/
theorem mainTerm_full_antitoneOn (logXlo : ℝ) :
    AntitoneOn (mainTerm (dFull logXlo)) (Set.Ici 2999) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁pos : 0 < t₁ := lt_of_lt_of_le (by norm_num) ht₁
  have ht₂pos : 0 < t₂ := lt_of_lt_of_le (by norm_num) ht₂
  have hmeq_u : ∀ t, 0 < t → t ≤ tClamp logXlo →
      mainTerm (dFull logXlo) t = mainTerm (dUnclamped logXlo) t := by
    intro t hp hle'
    unfold mainTerm ROf
    rw [dFull_eq_unclamped hp hle']
  have hmeq_c : ∀ t, tClamp logXlo ≤ t →
      mainTerm (dFull logXlo) t = mainTerm dClamped t := by
    intro t hge'
    unfold mainTerm ROf
    rw [dFull_eq_clamped hge']
  by_cases h1 : t₂ ≤ tClamp logXlo
  · -- Both `t₁, t₂` in unclamped branch
    rw [hmeq_u t₁ ht₁pos (hle.trans h1), hmeq_u t₂ ht₂pos h1]
    exact mainTerm_unclamped_antitoneOn logXlo ⟨ht₁, hle.trans h1⟩ ⟨ht₂, h1⟩ hle
  · push Not at h1
    by_cases h2 : tClamp logXlo ≤ t₁
    · -- Both `t₁, t₂` in clamped branch
      rw [hmeq_c t₁ h2, hmeq_c t₂ (h2.trans hle)]
      exact mainTerm_clamped_antitoneOn ht₁ ht₂ hle
    · -- Straddling the clamp transition: `2999 ≤ t₁ < tClamp logXlo < t₂`
      push Not at h2
      have htc_ge : (2999 : ℝ) ≤ tClamp logXlo := le_trans ht₁ h2.le
      have hstep1 : mainTerm (dFull logXlo) t₂ ≤ mainTerm (dFull logXlo) (tClamp logXlo) := by
        rw [hmeq_c t₂ h1.le, hmeq_c (tClamp logXlo) le_rfl]
        exact mainTerm_clamped_antitoneOn htc_ge ht₂ h1.le
      have hstep2 : mainTerm (dFull logXlo) (tClamp logXlo) ≤ mainTerm (dFull logXlo) t₁ := by
        rw [hmeq_u (tClamp logXlo) (Real.exp_pos _) le_rfl, hmeq_u t₁ ht₁pos h2.le]
        exact mainTerm_unclamped_antitoneOn logXlo ⟨ht₁, h2.le⟩ ⟨htc_ge, le_rfl⟩ h2.le
      exact le_trans hstep1 hstep2

/-! ## 4. Antitonicity of `L / t` and `pointBoundConstZ` in `t ≥ 2999` -/

/-- `log t / t` is antitone on `[2999, ∞)`. -/
lemma log_div_self_antitoneOn : AntitoneOn (fun t : ℝ => Real.log t / t) (Set.Ici 2999) := by
  have hderiv : ∀ t ∈ Set.Ici (2999 : ℝ),
      HasDerivAt (fun x : ℝ => Real.log x / x) ((1 - Real.log t) / t ^ 2) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have h := (Real.hasDerivAt_log htpos.ne').div (hasDerivAt_id t) htpos.ne'
    have hfun : Real.log / id = fun x : ℝ => Real.log x / x := by funext x; rfl
    rw [hfun] at h
    convert h using 1
    simp only [id_eq]
    field_simp [htpos.ne']
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2999)
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : (2999 : ℝ) ≤ t := Set.mem_Ici.mp (interior_subset ht)
    rw [(hderiv t ht').deriv]
    have h8 : (8 : ℝ) < Real.log t := log_gt_8 ht'
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)

/-- `L(t, Zt) / t` is antitone on `[2999, ∞)` for `Zt ≥ 0` (in particular `Zt ≥ 1`). -/
theorem L_div_t_antitoneOn {Zt : ℝ} (hZ : 0 ≤ Zt) :
    AntitoneOn
      (fun t : ℝ =>
        (Zt * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) +
          (1366 / 100) * Real.log t + (3755 / 100)) / t)
      (Set.Ici 2999) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  have ht₁pos : 0 < t₁ := lt_of_lt_of_le (by norm_num) ht₁
  have ht₂pos : 0 < t₂ := lt_of_lt_of_le (by norm_num) ht₂
  have hA : 0 ≤ Zt * (325 / 100 : ℝ) + (1366 / 100) := by linarith
  have hB : 0 ≤ Zt * (782 / 100 : ℝ) + (3755 / 100) := by linarith
  have h1 : Real.log t₂ / t₂ ≤ Real.log t₁ / t₁ := log_div_self_antitoneOn ht₁ ht₂ hle
  have h2 : 1 / t₂ ≤ 1 / t₁ := one_div_le_one_div_of_le ht₁pos hle
  have hmul1 := mul_le_mul_of_nonneg_left h1 hA
  have hmul2 := mul_le_mul_of_nonneg_left h2 hB
  have hrew : ∀ t : ℝ, t ≠ 0 →
      (Zt * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) +
        (1366 / 100) * Real.log t + (3755 / 100)) / t =
      (Zt * (325 / 100 : ℝ) + (1366 / 100)) * (Real.log t / t) +
      (Zt * (782 / 100 : ℝ) + (3755 / 100)) * (1 / t) := by
    intro t ht; field_simp [ht]; ring
  rw [hrew t₁ ht₁pos.ne', hrew t₂ ht₂pos.ne']
  linarith

/-- Main calculus theorem: for fixed `logXlo` and `Zt ≥ 1`, `pointBoundConstZ logXlo · Zt`
is antitone on `t ≥ 2999`. -/
theorem pointBoundConstZ_antitoneOn_t (logXlo : ℝ) {Zt : ℝ} (hZ : 1 ≤ Zt) :
    AntitoneOn (fun t => pointBoundConstZ logXlo t Zt) (Set.Ici 2999) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  have ht₁pos : 0 < t₁ := lt_of_lt_of_le (by norm_num) ht₁
  have hZ0 : 0 ≤ Zt := by linarith
  have hrew : ∀ t : ℝ, pointBoundConstZ logXlo t Zt =
      Real.sqrt Zt * mainTerm (dFull logXlo) t +
      ((8764 / 10000 : ℝ) * Real.sqrt Zt + (2526 / 1000)) / Real.sqrt t +
      2 * ((Zt * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) +
        (1366 / 100) * Real.log t + (3755 / 100)) / t) := by
    intro t
    unfold pointBoundConstZ mainTerm ROf dFull
    ring
  rw [hrew t₁, hrew t₂]
  have hT1 : Real.sqrt Zt * mainTerm (dFull logXlo) t₂ ≤
      Real.sqrt Zt * mainTerm (dFull logXlo) t₁ :=
    mul_le_mul_of_nonneg_left (mainTerm_full_antitoneOn logXlo ht₁ ht₂ hle) (Real.sqrt_nonneg Zt)
  have hT2 : ((8764 / 10000 : ℝ) * Real.sqrt Zt + (2526 / 1000)) / Real.sqrt t₂ ≤
      ((8764 / 10000 : ℝ) * Real.sqrt Zt + (2526 / 1000)) / Real.sqrt t₁ :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr ht₁pos) (Real.sqrt_le_sqrt hle)
  have hT3 := L_div_t_antitoneOn hZ0 ht₁ ht₂ hle
  linarith

/-! ## 5. Antitonicity in `logXlo` and Monotonicity in `Zt` -/

/-- Larger `logXlo` gives no greater `pointBoundConstZ` for fixed `Zt` and `t ≥ 2999`. -/
theorem pointBoundConstZ_antitone_logXlo {logXlo₁ logXlo₂ t Zt : ℝ}
    (hlog : logXlo₁ ≤ logXlo₂) (ht : 2999 ≤ t) (_hZ : 1 ≤ Zt) :
    pointBoundConstZ logXlo₂ t Zt ≤ pointBoundConstZ logXlo₁ t Zt := by
  have hlt : 0 < Real.log t := lt_trans (by norm_num) (log_gt_8 ht)
  have hu : 0 < LO4 + Real.log t := lt_trans (by norm_num) (u_gt_939 ht)
  have hd_le : dFull logXlo₁ t ≤ dFull logXlo₂ t := by
    unfold dFull
    exact max_le_max_left DFLOOR (by linarith)
  have hd1_pos : 0 < dFull logXlo₁ t := lt_of_lt_of_le DFLOOR_pos (le_max_left _ _)
  have hq_le : (LO4 + Real.log t) / (2 * dFull logXlo₂ t) ≤
      (LO4 + Real.log t) / (2 * dFull logXlo₁ t) :=
    div_le_div_of_nonneg_left hu.le (by linarith) (by linarith)
  have harg2_pos : 0 < 1 + (LO4 + Real.log t) / (2 * dFull logXlo₂ t) := by
    have hd2_pos : 0 < dFull logXlo₂ t := lt_of_lt_of_le hd1_pos hd_le
    positivity
  have hR_le : ROf (dFull logXlo₂) t ≤ ROf (dFull logXlo₁) t := by
    unfold ROf
    have hlog_le := Real.log_le_log harg2_pos (by linarith : 1 + (LO4 + Real.log t) / (2 * dFull logXlo₂ t) ≤
      1 + (LO4 + Real.log t) / (2 * dFull logXlo₁ t))
    linarith [mul_le_mul_of_nonneg_left hlog_le (show (0 : ℝ) ≤ 27125 / 100000 by norm_num)]
  unfold pointBoundConstZ
  change ((ROf (dFull logXlo₂) t * Real.log t + (8764 / 10000)) * Real.sqrt Zt + (2526 / 1000)) /
      Real.sqrt t +
    2 * (Zt * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) + (1366 / 100) * Real.log t + (3755 / 100)) / t ≤
    ((ROf (dFull logXlo₁) t * Real.log t + (8764 / 10000)) * Real.sqrt Zt + (2526 / 1000)) /
      Real.sqrt t +
    2 * (Zt * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) + (1366 / 100) * Real.log t + (3755 / 100)) / t
  have h1 : ROf (dFull logXlo₂) t * Real.log t ≤ ROf (dFull logXlo₁) t * Real.log t :=
    mul_le_mul_of_nonneg_right hR_le hlt.le
  have h2 : (ROf (dFull logXlo₂) t * Real.log t + (8764 / 10000)) * Real.sqrt Zt ≤
      (ROf (dFull logXlo₁) t * Real.log t + (8764 / 10000)) * Real.sqrt Zt :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg Zt)
  have h3 := div_le_div_of_nonneg_right (by linarith :
    (ROf (dFull logXlo₂) t * Real.log t + (8764 / 10000)) * Real.sqrt Zt + (2526 / 1000) ≤
    (ROf (dFull logXlo₁) t * Real.log t + (8764 / 10000)) * Real.sqrt Zt + (2526 / 1000))
    (Real.sqrt_nonneg t)
  linarith

/-- Monotonicity of `pointBoundConstZ` in `Zt ≥ 1` for fixed `logXlo` and `t ≥ 2999`. -/
theorem pointBoundConstZ_mono_z {logXlo t Z₁ Z₂ : ℝ}
    (ht : 2999 ≤ t) (_hZ₁ : 1 ≤ Z₁) (hZle : Z₁ ≤ Z₂) :
    pointBoundConstZ logXlo t Z₁ ≤ pointBoundConstZ logXlo t Z₂ := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hlt : 0 < Real.log t := lt_trans (by norm_num) (log_gt_8 ht)
  have hdpos : 0 < dFull logXlo t := lt_of_lt_of_le DFLOOR_pos (le_max_left _ _)
  have hR : 0 < ROf (dFull logXlo) t := lt_trans (by norm_num) (ROf_gt_c2 ht hdpos)
  have hcoeff1 : 0 ≤ ROf (dFull logXlo) t * Real.log t + (8764 / 10000) := by positivity
  have hcoeff2 : 0 ≤ (325 / 100 : ℝ) * Real.log t + (782 / 100) := by linarith
  have hsqrt : Real.sqrt Z₁ ≤ Real.sqrt Z₂ := Real.sqrt_le_sqrt hZle
  have h1 : (ROf (dFull logXlo) t * Real.log t + (8764 / 10000)) * Real.sqrt Z₁ ≤
      (ROf (dFull logXlo) t * Real.log t + (8764 / 10000)) * Real.sqrt Z₂ :=
    mul_le_mul_of_nonneg_left hsqrt hcoeff1
  have hdiv1 := div_le_div_of_nonneg_right (by linarith :
    (ROf (dFull logXlo) t * Real.log t + (8764 / 10000)) * Real.sqrt Z₁ + (2526 / 1000) ≤
    (ROf (dFull logXlo) t * Real.log t + (8764 / 10000)) * Real.sqrt Z₂ + (2526 / 1000))
    (Real.sqrt_nonneg t)
  have hL : Z₁ * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) + (1366 / 100) * Real.log t + (3755 / 100) ≤
      Z₂ * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) + (1366 / 100) * Real.log t + (3755 / 100) := by
    linarith [mul_le_mul_of_nonneg_right hZle hcoeff2]
  have hdiv2 := div_le_div_of_nonneg_right (by linarith :
    2 * (Z₁ * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) + (1366 / 100) * Real.log t + (3755 / 100)) ≤
    2 * (Z₂ * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) + (1366 / 100) * Real.log t + (3755 / 100)))
    htpos.le
  unfold pointBoundConstZ
  change ((ROf (dFull logXlo) t * Real.log t + (8764 / 10000)) * Real.sqrt Z₁ + (2526 / 1000)) /
      Real.sqrt t +
    2 * (Z₁ * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) + (1366 / 100) * Real.log t + (3755 / 100)) / t ≤
    ((ROf (dFull logXlo) t * Real.log t + (8764 / 10000)) * Real.sqrt Z₂ + (2526 / 1000)) /
      Real.sqrt t +
    2 * (Z₂ * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) + (1366 / 100) * Real.log t + (3755 / 100)) / t
  linarith

/-! ## 6. Finite-Maximum Seam via `G31.zAux` and `G31.P_strictMono` -/

/-- `1 ≤ G31.Z m` for all `m : Fin 18`. -/
lemma one_le_Z (m : Fin 18) : (1 : ℝ) ≤ Z m := by
  have h0 : Z ⟨0, by decide⟩ = 1 := by
    unfold Z ZNum ZDen
    norm_num
  rw [← h0]
  exact Z_mono (Nat.zero_le _)

/-- `1 ≤ G31.zAux t n` for all `t` and `n`. -/
lemma one_le_zAux (t : ℝ) (n : ℕ) : (1 : ℝ) ≤ zAux t n := by
  induction n with
  | zero => simpa [zAux] using one_le_Z ⟨0, by decide⟩
  | succ k ih =>
    simp only [zAux]
    split_ifs with h1 h2
    · exact one_le_Z ⟨k + 1, h1⟩
    · exact ih
    · exact ih

/-- `1 ≤ G31.z t` for all `t`. -/
theorem one_le_z (t : ℝ) : (1 : ℝ) ≤ z t := one_le_zAux t 17

/-- Corollary: `G31.pointBound` is antitone in `logXlo` for `t ≥ 2999`. -/
theorem pointBound_antitone_logXlo {logXlo₁ logXlo₂ t : ℝ}
    (hlog : logXlo₁ ≤ logXlo₂) (ht : 2999 ≤ t) :
    pointBound logXlo₂ t ≤ pointBound logXlo₁ t := by
  rw [pointBound_eq_constZ, pointBound_eq_constZ]
  exact pointBoundConstZ_antitone_logXlo hlog ht (one_le_z t)

/-- If there is no primorial jump `2 * P m` in `(t₁, t₂]`, then `zAux t₁ n = zAux t₂ n`. -/
lemma zAux_eq_of_no_jump {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hno : ∀ m : Fin 18, ¬ (t₁ < (2 * P m : ℝ) ∧ (2 * P m : ℝ) ≤ t₂)) :
    ∀ n : ℕ, zAux t₁ n = zAux t₂ n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [zAux]
    by_cases h1 : k + 1 < 18
    · simp only [h1, ↓reduceDIte]
      have hiff : (2 * P ⟨k + 1, h1⟩ : ℝ) ≤ t₁ ↔ (2 * P ⟨k + 1, h1⟩ : ℝ) ≤ t₂ := by
        constructor
        · exact fun h => le_trans h hle
        · intro h
          by_contra hnot
          exact hno ⟨k + 1, h1⟩ ⟨lt_of_not_ge hnot, h⟩
      simp only [hiff]
      split_ifs
      · rfl
      · exact ih
    · simp only [h1, ↓reduceDIte]
      exact ih

/-- If there is no primorial jump `2 * P m` in `(t₁, t₂]`, then `z t₁ = z t₂`. -/
theorem z_eq_of_no_jump {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hno : ∀ m : Fin 18, ¬ (t₁ < (2 * P m : ℝ) ∧ (2 * P m : ℝ) ≤ t₂)) :
    z t₁ = z t₂ :=
  zAux_eq_of_no_jump hle hno 17

/-- On `[tlo, tmax]` with `tlo ≥ 2999`, `G31.pointBound logXlo t` is bounded by its value at
`tlo` or at an actual primorial jump `2 * P m ∈ [tlo, tmax]`. -/
theorem pointBound_le_tlo_or_jump {logXlo tlo tmax t : ℝ}
    (htlo : 2999 ≤ tlo) (ht1 : tlo ≤ t) (ht2 : t ≤ tmax) :
    pointBound logXlo t ≤ pointBound logXlo tlo ∨
      ∃ m : Fin 18, tlo ≤ (2 * P m : ℝ) ∧ (2 * P m : ℝ) ≤ tmax ∧
        pointBound logXlo t ≤ pointBound logXlo (2 * P m : ℝ) := by
  classical
  let J : Finset (Fin 18) :=
    Finset.univ.filter fun m => tlo ≤ (2 * P m : ℝ) ∧ (2 * P m : ℝ) ≤ t
  by_cases hJ : J.Nonempty
  · right
    let m : Fin 18 := J.max' hJ
    have hm_mem : m ∈ J := Finset.max'_mem J hJ
    have hm_bounds : tlo ≤ (2 * P m : ℝ) ∧ (2 * P m : ℝ) ≤ t := (Finset.mem_filter.mp hm_mem).2
    refine ⟨m, hm_bounds.1, le_trans hm_bounds.2 ht2, ?_⟩
    have hno : ∀ k : Fin 18, ¬ ((2 * P m : ℝ) < (2 * P k : ℝ) ∧ (2 * P k : ℝ) ≤ t) := by
      intro k ⟨hk1, hk2⟩
      have hk_mem : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_trans hm_bounds.1 hk1.le, hk2⟩
      have hk_le : k ≤ m := Finset.le_max' J k hk_mem
      have hP_le : P k ≤ P m := by
        rcases eq_or_lt_of_le hk_le with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (P_strictMono hlt)
      have hP_le' : (2 * P k : ℝ) ≤ (2 * P m : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 hP_le
      linarith
    have hz_eq : z (2 * P m : ℝ) = z t := z_eq_of_no_jump hm_bounds.2 hno
    rw [pointBound_eq_constZ, pointBound_eq_constZ, ← hz_eq]
    exact pointBoundConstZ_antitoneOn_t logXlo (one_le_z (2 * P m : ℝ))
      (le_trans htlo hm_bounds.1) (le_trans htlo ht1) hm_bounds.2
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hJ
    have hno : ∀ k : Fin 18, ¬ (tlo < (2 * P k : ℝ) ∧ (2 * P k : ℝ) ≤ t) := by
      intro k ⟨hk1, hk2⟩
      have hk_mem : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1.le, hk2⟩
      rw [hJ] at hk_mem
      exact Finset.notMem_empty k hk_mem
    have hz_eq : z tlo = z t := z_eq_of_no_jump ht1 hno
    rw [pointBound_eq_constZ, pointBound_eq_constZ, ← hz_eq]
    exact pointBoundConstZ_antitoneOn_t logXlo (one_le_z tlo) htlo (le_trans htlo ht1) ht1

/-! ## 7. Direct Bridge to `G31.branchBinBound` -/

lemma le_fold_max_init {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) :
    init ≤ s.fold max init f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

lemma le_fold_max_mem {α : Type*} {s : Finset α} {a : α} (ha : a ∈ s) (init : ℝ) (f : α → ℝ) :
    f a ≤ s.fold max init f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_trans (ih has) (le_max_right _ _)

/-- Fold-max form matching the exact inner expression of `G31.branchBinBound`. -/
theorem pointBound_add_le_fold_max {logXlo tlo tmax t hv sm : ℝ}
    (htlo : 2999 ≤ tlo) (ht1 : tlo ≤ t) (ht2 : t ≤ tmax) :
    pointBound logXlo t + sm ≤
      (Finset.univ : Finset (Fin 18)).fold max (max hv (pointBound logXlo tlo + sm)) fun m =>
        let tp : ℝ := (2 * P m : ℝ)
        if tlo ≤ tp ∧ tp ≤ tmax then pointBound logXlo tp + sm
        else max hv (pointBound logXlo tlo + sm) := by
  rcases pointBound_le_tlo_or_jump htlo ht1 ht2 with hbase | ⟨m, hm1, hm2, hmb⟩
  · refine le_trans ?_ (le_fold_max_init Finset.univ _ _)
    exact le_trans (by linarith : pointBound logXlo t + sm ≤ pointBound logXlo tlo + sm)
      (le_max_right hv _)
  · have hmem := le_fold_max_mem (Finset.mem_univ m) (max hv (pointBound logXlo tlo + sm))
      (fun k : Fin 18 =>
        let tp : ℝ := (2 * P k : ℝ)
        if tlo ≤ tp ∧ tp ≤ tmax then pointBound logXlo tp + sm
        else max hv (pointBound logXlo tlo + sm))
    have hmem' : pointBound logXlo (2 * P m : ℝ) + sm ≤
        (Finset.univ : Finset (Fin 18)).fold max (max hv (pointBound logXlo tlo + sm)) fun k =>
          let tp : ℝ := (2 * P k : ℝ)
          if tlo ≤ tp ∧ tp ≤ tmax then pointBound logXlo tp + sm
          else max hv (pointBound logXlo tlo + sm) := by
      simpa only [hm1, hm2, and_self, ↓reduceIte] using hmem
    linarith

/-- Every `G31.tLower XL j i` satisfies `2999 ≤ tLower XL j i` on non-trivial bins
(`XL * vA j ≥ X0` and `vA j ≥ 1 / 100`). -/
theorem tLower_ge_2999 {XL : ℝ} {j : Fin 1000} (i : Fin 3)
    (hX : X0 ≤ XL * vA j) (ha : (1 / 100 : ℝ) ≤ vA j) :
    2999 ≤ tLower XL j i := by
  fin_cases i
  · -- i = 0: R0 = 300000
    unfold tLower R0; norm_num
  · -- i = 1: R0 * vA j ≥ 300000 / 100 = 3000 ≥ 2999
    unfold tLower R0; linarith
  · -- i = 2: min R0 (c0Of XL * vA j)
    unfold tLower R0 c0Of
    refine le_min (by norm_num) ?_
    have ha_pos : 0 < vA j := lt_of_lt_of_le (by norm_num) ha
    have hXL_pos : 0 < XL := by
      have hX0_pos : (0 : ℝ) < X0 := by unfold X0; norm_num
      nlinarith
    have hpow_eq : XL ^ ((1 : ℝ) / 3) * vA j =
        (XL * vA j) ^ ((1 : ℝ) / 3) * (vA j) ^ ((2 : ℝ) / 3) := by
      rw [Real.mul_rpow hXL_pos.le ha_pos.le, mul_assoc, ← Real.rpow_add ha_pos]
      norm_num
    have h1 : (6 * (10 : ℝ) ^ 6) ≤ (XL * vA j) ^ ((1 : ℝ) / 3) := by
      have hcube : (6 * (10 : ℝ) ^ 6) ^ (3 : ℝ) = X0 := by
        unfold X0
        norm_cast
      rw [← Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 6 * (10 : ℝ) ^ 6)
        (Real.rpow_nonneg (by unfold X0 at hX; linarith) _) (by norm_num : (0 : ℝ) < 3)]
      rw [hcube, ← Real.rpow_mul (by unfold X0 at hX; linarith)]
      norm_num
      exact hX
    have h2 : ((1 / 100 : ℝ) ^ ((2 : ℝ) / 3)) ≤ (vA j) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) ha (by norm_num)
    have hden_pos : 0 < 3 * (10 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    rw [div_mul_eq_mul_div, hpow_eq, le_div_iff₀ hden_pos]
    have hmul : (6 * (10 : ℝ) ^ 6) * (1 / 100 : ℝ) ^ ((2 : ℝ) / 3) ≤
        (XL * vA j) ^ ((1 : ℝ) / 3) * (vA j) ^ ((2 : ℝ) / 3) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h1000 : ((100 : ℝ) * (10 : ℝ)) ^ ((2 : ℝ) / 3) = (100 : ℝ) := by
      have h1000' : (100 : ℝ) * 10 = (10 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h1000', ← Real.rpow_mul (by norm_num)]
      norm_num
    have hbound : 2999 * (3 * (10 : ℝ) ^ ((2 : ℝ) / 3)) ≤
        (6 * (10 : ℝ) ^ 6) * (1 / 100 : ℝ) ^ ((2 : ℝ) / 3) := by
      have hpos100 : (0 : ℝ) < (100 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      rw [← mul_le_mul_iff_left₀ hpos100]
      have hL : 2999 * (3 * (10 : ℝ) ^ ((2 : ℝ) / 3)) * (100 : ℝ) ^ ((2 : ℝ) / 3) =
          2999 * 3 * ((100 : ℝ) * 10) ^ ((2 : ℝ) / 3) := by
        rw [Real.mul_rpow (by norm_num) (by norm_num)]
        ring
      have hR : (6 * (10 : ℝ) ^ 6) * (1 / 100 : ℝ) ^ ((2 : ℝ) / 3) * (100 : ℝ) ^ ((2 : ℝ) / 3) =
          6 * (10 : ℝ) ^ 6 := by
        have hinv : (1 / 100 : ℝ) ^ ((2 : ℝ) / 3) * (100 : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
        rw [mul_assoc, hinv, mul_one]
      rw [hL, h1000, hR]
      norm_num
    exact le_trans hbound hmul

/-- Direct bridge to `G31.branchBinBound`: on any bin `(XL, XH, j, i)`, for any
`t ∈ [tLower XL j i, (XH * vB j)^(1/3) / 3]`, the capped small-`q` bound is at most
`G31.branchBinBound XL XH j i`. -/
theorem min_pointBound_le_branchBinBound {XL XH t : ℝ} {j : Fin 1000} {i : Fin 3}
    (ht1 : tLower XL j i ≤ t)
    (ht2 : t ≤ (XH * vB j) ^ ((1 : ℝ) / 3) / 3) :
    min (pointBound (Real.log (XL * vA j)) t + smallQ (XL * vA j)) TRIV ≤
      branchBinBound XL XH j i := by
  unfold branchBinBound
  by_cases htriv : XL * vA j < X0 ∨ vA j < 1 / 100
  · simp only [htriv, ↓reduceIte]
    exact min_le_right _ _
  · simp only [htriv, ↓reduceIte]
    push Not at htriv
    have htlo_le_tmax : tLower XL j i ≤ (XH * vB j) ^ ((1 : ℝ) / 3) / 3 := le_trans ht1 ht2
    simp only [htlo_le_tmax, ↓reduceIte]
    apply min_le_min_right TRIV
    exact pointBound_add_le_fold_max (tLower_ge_2999 i htriv.1 htriv.2) ht1 ht2

/-- Combined downstream seam for `G31.branchBinBound`: for any `x` with `XL * vA j ≤ x`,
any `t ∈ [tLower XL j i, (XH * vB j)^(1/3) / 3]`, and any `Zt` with `1 ≤ Zt ≤ G31.z t`
(the exact interface where G39's `q / φ(q) ≤ z t` plugs in), the capped constant-`z`
pointwise bound is at most `G31.branchBinBound XL XH j i`. -/
theorem min_pointBoundConstZ_le_branchBinBound {XL XH x t Zt : ℝ} {j : Fin 1000} {i : Fin 3}
    (hx : XL * vA j ≤ x)
    (ht1 : tLower XL j i ≤ t)
    (ht2 : t ≤ (XH * vB j) ^ ((1 : ℝ) / 3) / 3)
    (hZ1 : 1 ≤ Zt) (hZle : Zt ≤ z t) :
    min (pointBoundConstZ (Real.log x) t Zt + smallQ (XL * vA j)) TRIV ≤
      branchBinBound XL XH j i := by
  by_cases htriv : XL * vA j < X0 ∨ vA j < 1 / 100
  · unfold branchBinBound
    simp only [htriv, ↓reduceIte]
    exact min_le_right _ _
  · push Not at htriv
    have ht2999 : 2999 ≤ t := le_trans (tLower_ge_2999 i htriv.1 htriv.2) ht1
    have hXpos : 0 < XL * vA j := lt_of_lt_of_le (by unfold X0; norm_num) htriv.1
    have hlog_le : Real.log (XL * vA j) ≤ Real.log x := Real.log_le_log hXpos hx
    have hstep1 : pointBoundConstZ (Real.log x) t Zt ≤
        pointBoundConstZ (Real.log (XL * vA j)) t Zt :=
      pointBoundConstZ_antitone_logXlo hlog_le ht2999 hZ1
    have hstep2 : pointBoundConstZ (Real.log (XL * vA j)) t Zt ≤
        pointBound (Real.log (XL * vA j)) t := by
      rw [pointBound_eq_constZ]
      exact pointBoundConstZ_mono_z ht2999 hZ1 hZle
    have hmin : min (pointBoundConstZ (Real.log x) t Zt + smallQ (XL * vA j)) TRIV ≤
        min (pointBound (Real.log (XL * vA j)) t + smallQ (XL * vA j)) TRIV :=
      min_le_min_right TRIV (by linarith)
    exact le_trans hmin (min_pointBound_le_branchBinBound ht1 ht2)

end G40