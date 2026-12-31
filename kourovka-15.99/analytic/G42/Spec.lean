import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# G42 Exact Real Specification

Exact real (`ℝ`) formalization of the infinite-range scalar bound in
`r12_large_range_cor1225.py` (W1599-17, pin `05b25b3fa77a77811e17fb9e58403eef8f43c83f`).
This file contains NO generated rational arithmetic tables or approximations.
-/

namespace G42

open Real BigOperators

/-- Leading multiplier `K = 213.221`. -/
noncomputable def K : ℝ := 213221 / 1000

/-- Base radius `r0 = 300000`. -/
def r0 : ℝ := 300000

/-- Exact integer threshold `N0 = 12 * (2 * 10^35 - 9410) + 1499`. -/
def N0Nat : ℕ := 12 * (2 * 10 ^ 35 - 9410) + 1499

/-- Exact real `N0`. -/
def N0 : ℝ := (N0Nat : ℝ)

/-- `L0 = log N0`. -/
noncomputable def L0 : ℝ := Real.log N0

/-- `R0 = L0 ^ 3.5`. -/
noncomputable def R0 : ℝ := L0 ^ ((7 : ℝ) / 2)

/-- `X0 = 0.12 * N0 / 969`. -/
noncomputable def X0 : ℝ := (12 / 100 : ℝ) * N0 / 969

/-- `X4 = 0.25 * N0 / 136`. -/
noncomputable def X4 : ℝ := (25 / 100 : ℝ) * N0 / 136

/-- Large-sieve inner parameter `Q0 = 205 * R0`. -/
noncomputable def Q0 : ℝ := 205 * R0

/-- Large-sieve outer parameter `Q = sqrt(X4 / 60)`. -/
noncomputable def Q : ℝ := Real.sqrt (X4 / 60)

/-- Cutoff `V = 0.01`. -/
noncomputable def V : ℝ := 1 / 100

/-- Lower bound on `L1 = sqrt(pi / 2)` used in the script (`1.253314`). -/
noncomputable def L1 : ℝ := 1253314 / 1000000

/-- Trivial cap `tr = 4 * log 2 * 1.03883`. -/
noncomputable def tr : ℝ := 4 * Real.log 2 * (103883 / 100000)

/-- Floor threshold `Xfloor = 2.16e20`. -/
def Xfloor : ℝ := 216 * (10 : ℝ) ^ 18

/-- Moment upper bound `Mhalf = 1.054`. -/
noncomputable def Mhalf : ℝ := 1054 / 1000

/-- Moment upper bound `Mone = 1.134`. -/
noncomputable def Mone : ℝ := 1134 / 1000

/-- Small-`v` half-moment `mhalf = V^2.5 / (2.5 * L1)`. -/
noncomputable def mhalf : ℝ := V ^ ((5 : ℝ) / 2) / (((5 : ℝ) / 2) * L1)

/-- Small-`v` first-moment `mone = V^2 / (2 * L1)`. -/
noncomputable def mone : ℝ := V * V / (2 * L1)

/-- Rosser–Schoenfeld Euler-ratio bound `Z(t) = 1.782 * log(log(t/2)) + 2.507 / log(log(t/2))`. -/
noncomputable def Z (t : ℝ) : ℝ :=
  (1782 / 1000 : ℝ) * Real.log (Real.log (t / 2)) +
    (2507 / 1000 : ℝ) / Real.log (Real.log (t / 2))

/-- Uniform `R_U(t) = 0.27125 * log(1 + log(4t) / (2 * log(27 / 2.004))) + 0.41415`. -/
noncomputable def Ru (t : ℝ) : ℝ :=
  (27125 / 100000 : ℝ) *
    Real.log (1 + Real.log (4 * t) / (2 * Real.log (27 / (2004 / 1000)))) +
    (41415 / 100000 : ℝ)

/-- Leading pointwise coefficient `A(t, R) = (R * log t + 0.8764) * sqrt(Z(t)) + 2.526`. -/
noncomputable def A (t R : ℝ) : ℝ :=
  (R * Real.log t + 8764 / 10000) * Real.sqrt (Z t) + 2526 / 1000

/-- Secondary pointwise coefficient `B(t) = 2 * (Z(t) * (3.25 * log t + 7.82) + 13.66 * log t + 37.55)`. -/
noncomputable def B (t : ℝ) : ℝ :=
  2 * (Z t * ((325 / 100 : ℝ) * Real.log t + 782 / 100) +
    (1366 / 100 : ℝ) * Real.log t + 3755 / 100)

/-- Large-`q` bound `h(x) = 0.276 * x^(-1/6) * log(x)^1.5 + 1234 * x^(-1/3) * log(x)`. -/
noncomputable def h (x : ℝ) : ℝ :=
  (276 / 1000 : ℝ) * x ^ (-(1 : ℝ) / 6) * (Real.log x) ^ ((3 : ℝ) / 2) +
    1234 * x ^ (-(1 : ℝ) / 3) * Real.log x

/-- Additive `x`-error numerator `H0 = (3.8 * (V * X0)^(-1/6) + h(V * X0)) * R0`. -/
noncomputable def H0 : ℝ :=
  ((38 / 10 : ℝ) * (V * X0) ^ (-(1 : ℝ) / 6) + h (V * X0)) * R0

/-- Small-`v` `h`-error numerator `small_h`. -/
noncomputable def small_h : ℝ :=
  R0 *
    (((276 / 1000 : ℝ) * (Real.log X0) ^ ((3 : ℝ) / 2) + 38 / 10) *
        X0 ^ (-(1 : ℝ) / 6) * V ^ ((3 : ℝ) - 1 / 6) / (((3 : ℝ) - 1 / 6) * L1) +
      1234 * Real.log X0 * X0 ^ (-(1 : ℝ) / 3) * V ^ ((3 : ℝ) - 1 / 3) /
        (((3 : ℝ) - 1 / 3) * L1))

/-- Trivial-mass cubic numerator `small_cub = tr * (300^3 + (Xfloor * R0 / X0)^3) / (3 * L1)`. -/
noncomputable def small_cub : ℝ :=
  tr * ((300 : ℝ) ^ 3 + (Xfloor * R0 / X0) ^ 3) / (3 * L1)

/-- Capped `R`-parameter `cap(r)` with `t = 10 * min(r, R0)`. -/
noncomputable def cap (r : ℝ) : ℝ :=
  let t := 10 * min r R0
  (27125 / 100000 : ℝ) *
    Real.log (1 + Real.log (4 * t) /
      (2 * Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / ((2004 / 1000 : ℝ) * t)))) +
    (41415 / 100000 : ℝ) + (1 / 1000 : ℝ)

/-- Uniform minor-arc envelope `eps(r)`. -/
noncomputable def eps (r : ℝ) : ℝ :=
  let a := max (A r (cap r)) (A (10 * r) (Ru (10 * r)) / Real.sqrt 10)
  let b := max (B r) (B (10 * r) / 10)
  Mhalf * a / Real.sqrt r + Mone * b / r + H0 / max r R0 +
    mhalf * A r (Ru r) / Real.sqrt r + mone * B r / r +
    small_h / r + small_cub / r ^ 3 + (1 / (10 : ℝ) ^ 12) / r

/-- Cumulative large-sieve constant `kappa`. -/
noncomputable def kappa : ℝ :=
  (Real.log X4 + 4 / 10) / (Real.log X4 / 2 - Real.log 15 / 2 + 133258 / 100000) *
    (100001 / 100000)

/-- Cumulative large-sieve function `Lc(r) = (log(410 * r) + 2) * kappa`. -/
noncomputable def Lc (r : ℝ) : ℝ :=
  (Real.log (410 * r) + 2) * kappa

/-- Cubic envelope `E(r) = eps(r)^3`. -/
noncomputable def E (r : ℝ) : ℝ := (eps r) ^ 3

/-- Exact rational geometric mesh `r_i = 300000 * (51 / 50)^i`. -/
noncomputable def rMesh (i : ℕ) : ℝ := r0 * (51 / 50 : ℝ) ^ i

/-- Exact mesh sum `∑_{i=0}^{999} E(r_i) * (Lc(r_{i+1}) - Lc(r_i))`. -/
noncomputable def meshSum : ℝ :=
  ∑ i ∈ Finset.range 1000, E (rMesh i) * (Lc (rMesh (i + 1)) - Lc (rMesh i))

/-- Exact total infinite-range scalar bound. -/
noncomputable def totalBound : ℝ :=
  K * (E (rMesh 0) * Lc (rMesh 0) + meshSum +
    E (rMesh 1000) * kappa / (6 / 10) + E R0 * (L0 + 4 / 10))

theorem rMesh_zero : rMesh 0 = 300000 := by
  simp [rMesh, r0]

theorem rMesh_pos (i : ℕ) : 0 < rMesh i := by
  unfold rMesh r0
  positivity

theorem rMesh_succ (i : ℕ) : rMesh (i + 1) = (51 / 50 : ℝ) * rMesh i := by
  unfold rMesh
  rw [pow_succ']
  ring

theorem rMesh_mono {i j : ℕ} (h : i ≤ j) : rMesh i ≤ rMesh j := by
  unfold rMesh r0
  have h1 : (1 : ℝ) ≤ 51 / 50 := by norm_num
  have hp : (51 / 50 : ℝ) ^ i ≤ (51 / 50 : ℝ) ^ j := pow_le_pow_right₀ h1 h
  linarith

/-- Exact algebraic simplification: `Lc(r_{i+1}) - Lc(r_i) = kappa * log(51 / 50)`. -/
theorem Lc_mesh_step (i : ℕ) :
    Lc (rMesh (i + 1)) - Lc (rMesh i) = kappa * Real.log (51 / 50) := by
  unfold Lc
  rw [rMesh_succ]
  have h1 : (410 : ℝ) * ((51 / 50 : ℝ) * rMesh i) = (51 / 50 : ℝ) * (410 * rMesh i) := by ring
  rw [h1, Real.log_mul (by norm_num) (by linarith [rMesh_pos i])]
  ring

/-- Factored form of the 1000-step mesh sum. -/
theorem meshSum_eq :
    meshSum = kappa * Real.log (51 / 50) * ∑ i ∈ Finset.range 1000, E (rMesh i) := by
  unfold meshSum
  have h : ∀ i ∈ Finset.range 1000,
      E (rMesh i) * (Lc (rMesh (i + 1)) - Lc (rMesh i)) =
        kappa * Real.log (51 / 50) * E (rMesh i) := by
    intro i _
    rw [Lc_mesh_step, mul_comm]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]

end G42
