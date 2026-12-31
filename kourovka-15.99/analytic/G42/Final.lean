import G42.Cert.C0
import G42.Cert.C1
import G42.Cert.C2
import G42.Cert.C3
import G42.Cert.C4
import G42.Cert.C5
import G42.Cert.C6
import G42.Cert.C7
import G42.Cert.C8
import G42.Cert.C9

/-!
# G42 Infinite-Range Numerical Certificate Master Theorem

Combines the 10 independently kernel-checked 100-row mesh certificates
`G42.Cert.C0` .. `G42.Cert.C9` with the endpoint certificates at `r_0 = 300000`,
`r_1000 = 300000 * (51/50)^1000`, and `R_0 = L_0^3.5` to kernel-prove:

1. `G42.eps_r0_gt_0032 : (32 / 1000 : ℝ) < eps (rMesh 0)`
2. `G42.R0_lt_rMesh_1000 : R0 < rMesh 1000`
3. `G42.g42_infinite_range_bound : totalBound < 975020 / 1000000`
4. `G42.g42_infinite_range_bound_0976 : totalBound < 976 / 1000`
-/

namespace G42

open Real BigOperators

/-- Certified upper bound on `E(r_0)` at scale `S_E = 10^14`. -/
def e0Hi : ℕ := 9989775568

theorem E_rMesh_0_le : E (rMesh 0) ≤ (e0Hi : ℝ) / S_E := by
  have hok : epsInputOk (meshInput 0) = true := by decide
  have h1 := evalMeshE_sound 0 (by decide) hok
  have hle : evalMeshE 0 ≤ e0Hi := by decide
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  exact le_trans h1 (div_le_div_of_nonneg_right (by exact_mod_cast hle) hSE.le)

/-- Certified upper bound on `E(r_1000)` at scale `S_E = 10^14`. -/
def e1000Hi : ℕ := 1

theorem E_rMesh_1000_le : E (rMesh 1000) ≤ (e1000Hi : ℝ) / S_E := by
  have hok : epsInputOk (meshInput 1000) = true := by decide
  have h1 := evalMeshE_sound 1000 (by decide) hok
  have hle : evalMeshE 1000 ≤ e1000Hi := by decide
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  exact le_trans h1 (div_le_div_of_nonneg_right (by exact_mod_cast hle) hSE.le)

/-- `EpsInput` specialized to `R0 = L0^(7/2)`. -/
def r0LoSR : ℕ := 53800110549980218
def sqrtR0Lo : ℕ := 2319485084021456

def R0Input : EpsInput where
  rLo := r0LoSR
  sqrtRLo := sqrtR0Lo
  logRHi := logR0Hi
  logRHalfLo := logR0HalfLo
  logRHalfHi := logR0HalfHi
  log4RHi := log4R0Hi
  log10RHi := log10R0Hi
  log5RLo := log5R0Lo
  log5RHi := log5R0Hi
  log40RHi := log40R0Hi
  belowR0 := true

/-- Certified upper bound on `E(R0)` at scale `S_E = 10^14`. -/
def eR0Hi : ℕ := 314543572

theorem E_R0_le : E R0 ≤ (eR0Hi : ℝ) / S_E := by
  have hok : epsInputOk R0Input = true := by decide
  have hr1 : 1 ≤ R0 := by have := R0_bounds.1; unfold R0Lo S at this; linarith
  have hrLo : (r0LoSR : ℝ) / S_R ≤ R0 := by
    refine le_trans ?_ R0_bounds.1
    unfold r0LoSR S_R R0Lo S; norm_num
  have hsqrt : (sqrtR0Lo : ℝ) / S ≤ Real.sqrt R0 := by
    apply le_sqrt_of_sq (by positivity)
    refine le_trans ?_ R0_bounds.1
    unfold sqrtR0Lo R0Lo S; norm_num
  have heps := epsUpperNat_sound hr1 hok hrLo hsqrt
    logR0_bounds.2 logR0Half_bounds.1 logR0Half_bounds.2
    log4R0_bounds.2 log10R0_bounds.2 log5R0_bounds.1 log5R0_bounds.2
    log40R0_bounds.2 le_rfl
  have h1 := eUpperNat_sound heps.2 heps.1
  have hle : eUpperNat (epsUpperNat R0Input) ≤ eR0Hi := by decide
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  exact le_trans h1 (div_le_div_of_nonneg_right (by exact_mod_cast hle) hSE.le)

/-- Combined upper bound on `∑_{i=0}^{999} E(rMesh i)` across all 10 chunks. -/
def meshSumEHi : ℕ := 409535747556

theorem sum_mesh_E_le :
    ∑ i ∈ Finset.range 1000, E (rMesh i) ≤ (meshSumEHi : ℝ) / S_E := by
  have hrange : Finset.range 1000 =
      Finset.Ico 0 100 ∪ Finset.Ico 100 200 ∪ Finset.Ico 200 300 ∪ Finset.Ico 300 400 ∪
      Finset.Ico 400 500 ∪ Finset.Ico 500 600 ∪ Finset.Ico 600 700 ∪ Finset.Ico 700 800 ∪
      Finset.Ico 800 900 ∪ Finset.Ico 900 1000 := by
    ext x; simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_union]; omega
  rw [hrange]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have h0 := G42.Cert.C0.sum_le
  have h1 := G42.Cert.C1.sum_le
  have h2 := G42.Cert.C2.sum_le
  have h3 := G42.Cert.C3.sum_le
  have h4 := G42.Cert.C4.sum_le
  have h5 := G42.Cert.C5.sum_le
  have h6 := G42.Cert.C6.sum_le
  have h7 := G42.Cert.C7.sum_le
  have h8 := G42.Cert.C8.sum_le
  have h9 := G42.Cert.C9.sum_le
  have htot : (G42.Cert.C0.sumHi : ℝ) / S_E + (G42.Cert.C1.sumHi : ℝ) / S_E +
      (G42.Cert.C2.sumHi : ℝ) / S_E + (G42.Cert.C3.sumHi : ℝ) / S_E +
      (G42.Cert.C4.sumHi : ℝ) / S_E + (G42.Cert.C5.sumHi : ℝ) / S_E +
      (G42.Cert.C6.sumHi : ℝ) / S_E + (G42.Cert.C7.sumHi : ℝ) / S_E +
      (G42.Cert.C8.sumHi : ℝ) / S_E + (G42.Cert.C9.sumHi : ℝ) / S_E =
      (meshSumEHi : ℝ) / S_E := by
    unfold G42.Cert.C0.sumHi G42.Cert.C1.sumHi G42.Cert.C2.sumHi G42.Cert.C3.sumHi
      G42.Cert.C4.sumHi G42.Cert.C5.sumHi G42.Cert.C6.sumHi G42.Cert.C7.sumHi
      G42.Cert.C8.sumHi G42.Cert.C9.sumHi meshSumEHi S_E
    norm_num
  linarith

/-- Main G42 theorem: exact infinite-range scalar bound `< 0.975020`. -/
theorem g42_infinite_range_bound :
    totalBound < 975020 / 1000000 := by
  unfold totalBound
  rw [meshSum_eq]
  have hLc_pos : 0 ≤ Lc (rMesh 0) := by
    unfold Lc; rw [rMesh_zero]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 410 * 300000)
    have := kappa_pos; positivity
  have hkap_nn : 0 ≤ kappa := kappa_pos.le
  have hln5150_nn : 0 ≤ Real.log (51 / 50) := Real.log_nonneg (by norm_num)
  have hL04_nn : 0 ≤ L0 + 4 / 10 := by have := L0_bounds.1; unfold L0Lo S at this; linarith
  -- Term 1: E(r0) * Lc(r0)
  have ht1 : E (rMesh 0) * Lc (rMesh 0) ≤ ((e0Hi : ℝ) / S_E) * ((LcR0Hi : ℝ) / S) :=
    mul_le_mul E_rMesh_0_le Lc_r0_le hLc_pos (by positivity)
  -- Term 2: kappa * log(51/50) * sum_{i=0}^{999} E(r_i)
  have hkl : kappa * Real.log (51 / 50) ≤ ((kappaHi : ℝ) / S) * ((ln5150Hi : ℝ) / S) :=
    mul_le_mul kappa_le ln5150_rat_bounds.2 hln5150_nn (by positivity)
  have hkl_nn : 0 ≤ kappa * Real.log (51 / 50) := mul_nonneg hkap_nn hln5150_nn
  have ht2 : kappa * Real.log (51 / 50) * ∑ i ∈ Finset.range 1000, E (rMesh i) ≤
      (((kappaHi : ℝ) / S) * ((ln5150Hi : ℝ) / S)) * ((meshSumEHi : ℝ) / S_E) :=
    le_trans (mul_le_mul_of_nonneg_left sum_mesh_E_le hkl_nn)
      (mul_le_mul_of_nonneg_right hkl (by positivity))
  -- Term 3: E(r_1000) * kappa / (6/10)
  have ht3 : E (rMesh 1000) * kappa / (6 / 10) ≤ ((e1000Hi : ℝ) / S_E) * ((kappaHi : ℝ) / S) / (6 / 10) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right E_rMesh_1000_le hkap_nn)
      (mul_le_mul_of_nonneg_left kappa_le (by positivity))
  -- Term 4: E(R0) * (L0 + 4/10)
  have ht4 : E R0 * (L0 + 4 / 10) ≤ ((eR0Hi : ℝ) / S_E) * ((L0Hi : ℝ) / S + 4 / 10) :=
    le_trans (mul_le_mul_of_nonneg_right E_R0_le hL04_nn)
      (mul_le_mul_of_nonneg_left (by linarith [L0_bounds.2]) (by positivity))
  have hK_nn : (0 : ℝ) ≤ K := by unfold K; norm_num
  have htot : K * (E (rMesh 0) * Lc (rMesh 0) +
      kappa * Real.log (51 / 50) * ∑ i ∈ Finset.range 1000, E (rMesh i) +
      E (rMesh 1000) * kappa / (6 / 10) + E R0 * (L0 + 4 / 10)) ≤
      K * (((e0Hi : ℝ) / S_E) * ((LcR0Hi : ℝ) / S) +
      (((kappaHi : ℝ) / S) * ((ln5150Hi : ℝ) / S)) * ((meshSumEHi : ℝ) / S_E) +
      ((e1000Hi : ℝ) / S_E) * ((kappaHi : ℝ) / S) / (6 / 10) +
      ((eR0Hi : ℝ) / S_E) * ((L0Hi : ℝ) / S + 4 / 10)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK_nn
  refine lt_of_le_of_lt htot ?_
  unfold K e0Hi LcR0Hi kappaHi ln5150Hi meshSumEHi e1000Hi eR0Hi L0Hi S S_E
  norm_num

/-- Corollary: strict margin below the required `0.976` threshold. -/
theorem g42_infinite_range_bound_0976 :
    totalBound < 976 / 1000 :=
  lt_trans g42_infinite_range_bound (by norm_num)

end G42
