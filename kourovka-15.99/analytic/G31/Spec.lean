import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# G31 Exact Real Specification

Exact real (`ℝ`) formalization of the finite minor-arc scalar envelope
underlying R12b §4 and `r12_finite_interval_lean_certificate.py`.
This file contains NO generated rational arithmetic tables or approximations.
-/

namespace G31

open Real BigOperators

/-- Trivial cap `4 * log 2 * 1.03883`. -/
noncomputable def TRIV : ℝ := 4 * Real.log 2 * (103883 / 100000)

/-- Lower bound on `L1 = sqrt(pi / 2)` used in the script (`1.253314`). -/
noncomputable def L1 : ℝ := 1253314 / 1000000

/-- Base `t` threshold (`300000`). -/
def R0 : ℝ := 300000

/-- Lower `x` threshold (`2.16e20`). -/
def X0 : ℝ := 216 * (10 : ℝ) ^ 18

/-- Floor on `d = max(DFLOOR, CLOG + log(xlo)/3 - log(t))`, `log(27 / 2.004)`. -/
noncomputable def DFLOOR : ℝ := Real.log (27 / (2004 / 1000))

/-- Offset constant `log(9 / 2.004)`. -/
noncomputable def CLOG : ℝ := Real.log (9 / (2004 / 1000))

/-- `log 4`. -/
noncomputable def LO4 : ℝ := Real.log 4

/-- The 17 primes generating the 18 primorials in `r12_finite_interval_lean_certificate.py`. -/
def primorialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

/-- Recursive primorial table `P(0) = 1, P(m+1) = P(m) * p_m`. -/
def PNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => PNat n * (primorialPrimes.getD n 1)

/-- Primorials indexed by `Fin 18`. -/
def P (m : Fin 18) : ℕ := PNat m.val

/-- Numerator of primorial Euler ratio `Z(m) = ∏_{i<m} p_i / (p_i - 1)`. -/
def ZNum : ℕ → ℕ
  | 0 => 1
  | n + 1 => ZNum n * (primorialPrimes.getD n 2)

/-- Denominator of primorial Euler ratio `Z(m) = ∏_{i<m} p_i / (p_i - 1)`. -/
def ZDen : ℕ → ℕ
  | 0 => 1
  | n + 1 => ZDen n * (primorialPrimes.getD n 2 - 1)

/-- Primorial ratio table `Z` indexed by `Fin 18` as an exact real. -/
noncomputable def Z (m : Fin 18) : ℝ := (ZNum m.val : ℝ) / (ZDen m.val : ℝ)

/-- Auxiliary descending scan implementing `Z[bisect_right(P, t/2) - 1]`. -/
noncomputable def zAux (t : ℝ) : ℕ → ℝ
  | 0 => Z ⟨0, by decide⟩
  | n + 1 =>
    if h : n + 1 < 18 then
      if (2 * P ⟨n + 1, h⟩ : ℝ) ≤ t then Z ⟨n + 1, h⟩ else zAux t n
    else zAux t n

/-- Exact primorial ratio bound `z(t) = Z[bisect_right(P, t/2) - 1]` for `t ≥ 2`. -/
noncomputable def z (t : ℝ) : ℝ := zAux t 17

/-- Exact pointwise minor-arc small-`q` bound `point_bound(logXlo, t)`. -/
noncomputable def pointBound (logXlo t : ℝ) : ℝ :=
  let lt := Real.log t
  let st := Real.sqrt t
  let Zt := z t
  let d := max DFLOOR (CLOG + logXlo / 3 - lt)
  let R := (27125 / 100000 : ℝ) * Real.log (1 + (LO4 + lt) / (2 * d)) + (41415 / 100000)
  let L := Zt * ((325 / 100 : ℝ) * lt + (782 / 100)) + (1366 / 100) * lt + (3755 / 100)
  ((R * lt + (8764 / 10000)) * Real.sqrt Zt + (2526 / 1000)) / st + 2 * L / t

/-- Left endpoint `a = j / 100` of the `j`-th `v`-mesh bin (`j ∈ Fin 1000`). -/
noncomputable def vA (j : Fin 1000) : ℝ := (j.val : ℝ) / 100

/-- Right endpoint `b = (j + 1) / 100` of the `j`-th `v`-mesh bin (`j ∈ Fin 1000`). -/
noncomputable def vB (j : Fin 1000) : ℝ := ((j.val + 1 : ℕ) : ℝ) / 100

/-- Normalized density `b(v) / L1 = v^2 * exp(-v^2 / 2) / L1`. -/
noncomputable def dens (v : ℝ) : ℝ :=
  v * v * Real.exp (-(v * v) / 2) / L1

/-- Unimodal upper bound on the mass of bin `[a, b]` (`b(v)/L1` peaks at `sqrt 2`). -/
noncomputable def mass (j : Fin 1000) : ℝ :=
  let a := vA j
  let b := vB j
  let ma0 := max (dens a) (dens b)
  let ma :=
    if a ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ b then
      max ma0 (2 * Real.exp (-1) / L1)
    else
      ma0
  ma * (b - a)

/-- `c0 = XL^(1/3) / (3 * 10^(2/3))`. -/
noncomputable def c0Of (XL : ℝ) : ℝ :=
  XL ^ ((1 : ℝ) / 3) / (3 * (10 : ℝ) ^ ((2 : ℝ) / 3))

/-- The three `t` lower endpoints: `300000`, `300000 * a`, `min(300000, c0 * a)`. -/
noncomputable def tLower (XL : ℝ) (j : Fin 1000) : Fin 3 → ℝ
  | ⟨0, _⟩ => R0
  | ⟨1, _⟩ => R0 * vA j
  | ⟨2, _⟩ => min R0 (c0Of XL * vA j)

/-- Large-`q` bound `h(lx) = 0.276 * lx^(-1/6) * log(lx)^(3/2) + 1234 * lx^(-1/3) * log(lx)`. -/
noncomputable def hLargeQ (lx : ℝ) : ℝ :=
  let logX := Real.log lx
  let xsmall := lx ^ (-(1 : ℝ) / 6)
  (276 / 1000 : ℝ) * xsmall * logX ^ ((3 : ℝ) / 2) + 1234 * xsmall * xsmall * logX

/-- Small-`q` additive term `3.8 * lx^(-1/6)`. -/
noncomputable def smallQ (lx : ℝ) : ℝ :=
  (38 / 10 : ℝ) * lx ^ (-(1 : ℝ) / 6)

/-- Per-bin, per-branch scalar upper bound in `calc(XL, XH)`. -/
noncomputable def branchBinBound (XL XH : ℝ) (j : Fin 1000) (i : Fin 3) : ℝ :=
  let a := vA j
  let b := vB j
  let lx := XL * a
  let ux := XH * b
  if lx < X0 ∨ a < 1 / 100 then
    TRIV
  else
    let logX := Real.log lx
    let tmax := ux ^ ((1 : ℝ) / 3) / 3
    let sm := smallQ lx
    let hv := hLargeQ lx
    let t := tLower XL j i
    let candBase := if t ≤ tmax then max hv (pointBound logX t + sm) else hv
    let candAll :=
      if t ≤ tmax then
        (Finset.univ : Finset (Fin 18)).fold max candBase fun m =>
          let tp : ℝ := (2 * P m : ℝ)
          if t ≤ tp ∧ tp ≤ tmax then pointBound logX tp + sm else candBase
      else
        candBase
    min candAll TRIV

/-- Branch `i` Riemann sum over the 1000 `v`-mesh bins. -/
noncomputable def calcBranch (XL XH : ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 1000, mass j * branchBinBound XL XH j i

/-- Exact scalar envelope `calc(XL, XH)` with `+ 2e-18` and `max 0.032`. -/
noncomputable def calcEnv (XL XH : ℝ) : ℝ :=
  max (max (max (calcBranch XL XH 0) (calcBranch XL XH 1)) (calcBranch XL XH 2) + 2 / (10 : ℝ) ^ 18)
    (32 / 1000)

/-- The 19 exact `k` endpoints defining the 18 consecutive intervals in the script. -/
def kEndpoints : Fin 19 → ℕ :=
  ![ 2 * 10 ^ 24, 25 * 10 ^ 23, 3 * 10 ^ 24, 5 * 10 ^ 24, 7 * 10 ^ 24,
     10 ^ 25, 3 * 10 ^ 25, 10 ^ 26, 10 ^ 27, 10 ^ 28,
     10 ^ 29, 10 ^ 30, 10 ^ 31, 10 ^ 32, 10 ^ 33,
     10 ^ 34, 10 ^ 35, 2 * 10 ^ 35, 3 * 10 ^ 35 ]

/-- Exact `N(k) = 12 * (k - 9410) + 1499`. -/
def NOfNat (k : ℕ) : ℕ := 12 * (k - 9410) + 1499

/-- Exact real `N(k)`. -/
def NOf (k : ℕ) : ℝ := (NOfNat k : ℝ)

/-- The three `X` scales: `0.12 / 969`, `0.07 / 152`, `0.07 / 204`. -/
noncomputable def xScales : Fin 3 → ℝ
  | ⟨0, _⟩ => (12 / 100 : ℝ) / 969
  | ⟨1, _⟩ => (7 / 100 : ℝ) / 152
  | ⟨2, _⟩ => (7 / 100 : ℝ) / 204

/-- Exact L2 log factor product `(log(X3^H) + 0.4 - 6.6) * (log(X4^H) + 0.4 - 6.2)`. -/
noncomputable def l2Factor (NH : ℝ) : ℝ :=
  (Real.log (NH * (25 / 100) / 38) + 4 / 10 - 66 / 10) *
    (Real.log (NH * (25 / 100) / 136) + 4 / 10 - 62 / 10)

/-- Exact interval scalar ratio for `idx ∈ Fin 18`. -/
noncomputable def intervalRatio (idx : Fin 18) : ℝ :=
  let NL := NOf (kEndpoints ⟨idx.val, by omega⟩)
  let NH := NOf (kEndpoints ⟨idx.val + 1, by omega⟩)
  let e0 := calcEnv (NL * xScales 0) (NH * xScales 0)
  let e1 := calcEnv (NL * xScales 1) (NH * xScales 1)
  let e2 := calcEnv (NL * xScales 2) (NH * xScales 2)
  (213221 / 1000 : ℝ) * e0 * e1 * e2 * Real.sqrt (l2Factor NH)

theorem ZDen_pos (m : Fin 18) : 0 < ZDen m.val := by
  revert m; decide

theorem ZNum_pos (m : Fin 18) : 0 < ZNum m.val := by
  revert m; decide

theorem Z_mono {m₁ m₂ : Fin 18} (h : m₁ ≤ m₂) : Z m₁ ≤ Z m₂ := by
  unfold Z
  have hd1 : (0 : ℝ) < (ZDen m₁.val : ℝ) := by exact_mod_cast ZDen_pos m₁
  have hd2 : (0 : ℝ) < (ZDen m₂.val : ℝ) := by exact_mod_cast ZDen_pos m₂
  rw [div_le_div_iff₀ hd1 hd2]
  have hnat : ∀ a b : Fin 18, a ≤ b → ZNum a.val * ZDen b.val ≤ ZNum b.val * ZDen a.val := by
    decide
  exact_mod_cast hnat m₁ m₂ h

theorem P_strictMono {m₁ m₂ : Fin 18} (h : m₁ < m₂) : P m₁ < P m₂ := by
  revert m₁ m₂ h; decide

theorem Z_pos (m : Fin 18) : 0 < Z m := by
  unfold Z
  have hn : (0 : ℝ) < (ZNum m.val : ℝ) := by exact_mod_cast ZNum_pos m
  have hd : (0 : ℝ) < (ZDen m.val : ℝ) := by exact_mod_cast ZDen_pos m
  exact div_pos hn hd

theorem zAux_le_Z (t : ℝ) (n : ℕ) (m : Fin 18) (hn : n ≤ m.val) :
    zAux t n ≤ Z m := by
  induction n with
  | zero =>
    simp only [zAux]
    exact Z_mono (show (⟨0, by decide⟩ : Fin 18) ≤ m from Nat.zero_le _)
  | succ k ih =>
    simp only [zAux]
    have hk : k + 1 < 18 := lt_of_le_of_lt hn m.isLt
    simp only [hk, ↓reduceDIte]
    split_ifs
    · exact Z_mono (show (⟨k + 1, hk⟩ : Fin 18) ≤ m from hn)
    · exact ih (Nat.le_of_succ_le hn)

theorem zAux_eq_of_lt (t : ℝ) (n : ℕ) (m : Fin 18)
    (hm : m.val ≤ n)
    (hlt : ∀ k : Fin 18, m < k → t < (2 * P k : ℝ)) :
    zAux t n = zAux t m.val := by
  induction n with
  | zero =>
    have : m.val = 0 := Nat.eq_zero_of_le_zero hm
    rw [this]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hm with heq | hlt'
    · rw [heq]
    · simp only [zAux]
      split_ifs with h1 h2
      · exfalso
        have hgt : t < (2 * P ⟨k + 1, h1⟩ : ℝ) := hlt ⟨k + 1, h1⟩ hlt'
        linarith
      · exact ih (Nat.le_of_lt_succ hlt')
      · exact ih (Nat.le_of_lt_succ hlt')

theorem z_le_Z_of_lt {t : ℝ} {m : Fin 18}
    (h : ∀ hm : m.val + 1 < 18, t < (2 * P ⟨m.val + 1, hm⟩ : ℝ)) :
    z t ≤ Z m := by
  unfold z
  have hlt : ∀ k : Fin 18, m < k → t < (2 * P k : ℝ) := by
    intro k hk
    have hm1 : m.val + 1 < 18 := lt_of_le_of_lt hk k.isLt
    have h1 := h hm1
    have h2 : P ⟨m.val + 1, hm1⟩ ≤ P k := by
      rcases Nat.eq_or_lt_of_le (show m.val + 1 ≤ k.val from hk) with heq | hlt2
      · have : (⟨m.val + 1, hm1⟩ : Fin 18) = k := Fin.ext heq
        rw [this]
      · exact le_of_lt (P_strictMono hlt2)
    have h2' : (2 * P ⟨m.val + 1, hm1⟩ : ℝ) ≤ (2 * P k : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 h2
    linarith
  rw [zAux_eq_of_lt t 17 m (Nat.le_of_lt_succ m.isLt) hlt]
  exact zAux_le_Z t m.val m le_rfl

theorem z_pos (t : ℝ) : 0 < z t := by
  suffices ∀ n, 0 < zAux t n from this 17
  intro n
  induction n with
  | zero => simpa [zAux] using Z_pos ⟨0, by decide⟩
  | succ k ih =>
    simp only [zAux]
    split_ifs with h1 h2
    · exact Z_pos ⟨k + 1, h1⟩
    · exact ih
    · exact ih

theorem mass_nonneg (j : Fin 1000) : 0 ≤ mass j := by
  unfold mass dens vA vB L1
  have hba : (0 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / 100 - (j.val : ℝ) / 100 := by
    push_cast; linarith
  have hdens : ∀ v : ℝ, 0 ≤ v * v * Real.exp (-(v * v) / 2) / (1253314 / 1000000) := by
    intro v
    exact div_nonneg (mul_nonneg (mul_self_nonneg v) (Real.exp_pos _).le) (by norm_num)
  apply mul_nonneg _ hba
  split_ifs
  · exact le_trans (hdens _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (hdens _) (le_max_left _ _)

end G31
