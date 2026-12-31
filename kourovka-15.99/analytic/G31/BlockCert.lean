import G31.Spec
import G31.SoundArith
import G31.Constants
import G31.MassCert
import G31.JTables

/-!
# G31 Certified Block & Interval Verifier

Pure `Nat` computable upper-bound evaluator for `pointBound`, `branchBinBound`,
`calcEnv`, and `intervalRatio`, together with kernel-verified soundness theorems
linking them directly to the exact real specification in `G31.Spec`.
-/

namespace G31

open Real BigOperators

private theorem min_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

/-- One AM-GM upper-bound Newton step: for any `x > 0`, `n ≤ (newtonStep n x)^2`. -/
def newtonStep (n x : ℕ) : ℕ := cdiv (x + cdiv n x) 2

theorem le_sq_newtonStep (n x : ℕ) (hx : 0 < x) :
    n ≤ newtonStep n x * newtonStep n x := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h1 : ((x : ℝ) + (n : ℝ) / (x : ℝ)) / 2 ≤ (newtonStep n x : ℝ) := by
    unfold newtonStep
    have hc1 := div_le_cdiv n x hx
    have hc2 := div_le_cdiv (x + cdiv n x) 2 (by decide)
    have h2 : ((x : ℝ) + (n : ℝ) / (x : ℝ)) / 2 ≤ (((x + cdiv n x : ℕ) : ℝ) / (2 : ℕ)) := by
      push_cast; linarith
    exact le_trans h2 hc2
  have hsq : (n : ℝ) ≤ ((newtonStep n x : ℝ)) ^ 2 := by
    have hamgm : (n : ℝ) ≤ (((x : ℝ) + (n : ℝ) / (x : ℝ)) / 2) ^ 2 := by
      have hdiff : 0 ≤ ((x : ℝ) - (n : ℝ) / (x : ℝ)) ^ 2 := sq_nonneg _
      have hmul : (x : ℝ) * ((n : ℝ) / (x : ℝ)) = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hxR.ne'
      nlinarith
    have hnn : 0 ≤ ((x : ℝ) + (n : ℝ) / (x : ℝ)) / 2 := by positivity
    exact le_trans hamgm (pow_le_pow_left₀ hnn h1 2)
  have hcast : (n : ℝ) ≤ ((newtonStep n x * newtonStep n x : ℕ) : ℝ) := by
    push_cast; nlinarith
  exact_mod_cast hcast

/-- Five-step AM-GM Newton upper bound on `√n` starting from `10^13`. -/
def sqrtUp5 (n : ℕ) : ℕ :=
  let x1 := newtonStep n 10000000000000
  let x2 := newtonStep n (max 1 x1)
  let x3 := newtonStep n (max 1 x2)
  let x4 := newtonStep n (max 1 x3)
  newtonStep n (max 1 x4)

theorem le_sq_sqrtUp5 (n : ℕ) : n ≤ sqrtUp5 n * sqrtUp5 n :=
  le_sq_newtonStep n _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _))

/-- Unconditional trivial cap on `branchBinBound`. -/
theorem branchBinBound_le_triv (XL XH : ℝ) (j : Fin 1000) (i : Fin 3) :
    branchBinBound XL XH j i ≤ TRIV := by
  unfold branchBinBound
  dsimp only
  split_ifs <;> first | exact le_rfl | exact min_le_right _ _

/-- Pure `Nat` upper bound on `pointBound logX t` at scale `S = 10^10`. -/
def pbNat (logXLo tLoS ltHi stLo m : ℕ) : ℕ :=
  let dLo := max dfloorLo (clogLo + logXLo / 3 - ltHi)
  let yHi := S + cdiv ((lo4Hi + ltHi) * S) (2 * dLo)
  let logYHi := logPadeUpper yHi
  let RHi := cdiv (27125 * logYHi) 100000 + 41415 * (S / 100000)
  let LHi := cdiv (ZNum m * (325 * ltHi + 782 * S)) (100 * ZDen m) +
             cdiv (1366 * ltHi + 3755 * S) 100
  let rlHi := cdiv (RHi * ltHi) S + 8764 * (S / 10000)
  let num1 := cdiv (rlHi * get64 primSqrtZHi m) S + 2526 * (S / 1000)
  let term1 := cdiv (num1 * S) stLo
  let term2 := cdiv (2 * LHi * S) tLoS
  term1 + term2

/-- Soundness of `pbNat` for any `logX` and `t ≥ 1` in the enclosed box. -/
theorem pbNat_sound (logX t : ℝ) (logXLo tLoS ltHi stLo m : ℕ)
    (hm : m < 12) (htLo : 0 < tLoS) (hstLo : 0 < stLo)
    (hlogX : (logXLo : ℝ) / S ≤ logX)
    (ht1 : 1 ≤ t)
    (ht_ge : (tLoS : ℝ) / S ≤ t)
    (hlt_le : Real.log t ≤ (ltHi : ℝ) / S)
    (hst_ge : (stLo : ℝ) / S ≤ Real.sqrt t)
    (ht_prim : t < (2 * P ⟨m + 1, by omega⟩ : ℝ)) :
    pointBound logX t ≤ (pbNat logXLo tLoS ltHi stLo m : ℝ) / S := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast S_pos
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hlt_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hz_le : z t ≤ Z ⟨m, by omega⟩ := by
    apply z_le_Z_of_lt
    intro _
    exact ht_prim
  have hsqrtZ_le : Real.sqrt (z t) ≤ (get64 primSqrtZHi m : ℝ) / S :=
    le_trans (Real.sqrt_le_sqrt hz_le) (prim_bounds ⟨m, by omega⟩ hm).2.2
  -- d lower bound
  set dLo := max dfloorLo (clogLo + logXLo / 3 - ltHi)
  have hdLo_pos : 0 < dLo := lt_of_lt_of_le (by unfold dfloorLo; decide) (Nat.le_max_left _ _)
  have hdLoR_pos : (0 : ℝ) < (dLo : ℝ) := by exact_mod_cast hdLo_pos
  have hd_ge : (dLo : ℝ) / S ≤ max DFLOOR (CLOG + logX / 3 - Real.log t) := by
    by_cases hcmp : dfloorLo ≤ clogLo + logXLo / 3 - ltHi
    · have hdLo_eq : dLo = clogLo + logXLo / 3 - ltHi := Nat.max_eq_right hcmp
      have hsub_le : ltHi ≤ clogLo + logXLo / 3 := by
        have hpos : 0 < clogLo + logXLo / 3 - ltHi := lt_of_lt_of_le (by unfold dfloorLo; decide) hcmp
        omega
      rw [hdLo_eq]
      apply le_trans _ (le_max_right _ _)
      rw [Nat.cast_sub hsub_le, Nat.cast_add]
      have hfl3 : ((logXLo / 3 : ℕ) : ℝ) / S ≤ logX / 3 := by
        have h1 : ((logXLo / 3 : ℕ) : ℝ) ≤ (logXLo : ℝ) / 3 := floor_le logXLo 3 (by decide)
        calc
          ((logXLo / 3 : ℕ) : ℝ) / S ≤ ((logXLo : ℝ) / 3) / S := div_le_div_of_nonneg_right h1 hSR.le
          _ = ((logXLo : ℝ) / S) / 3 := by ring
          _ ≤ logX / 3 := div_le_div_of_nonneg_right hlogX (by norm_num)
      have hcl := clogLo_le
      have hrew : ((clogLo : ℝ) + ((logXLo / 3 : ℕ) : ℝ) - (ltHi : ℝ)) / S =
          (clogLo : ℝ) / S + ((logXLo / 3 : ℕ) : ℝ) / S - (ltHi : ℝ) / S := by ring
      rw [hrew]
      linarith
    · have hdLo_eq : dLo = dfloorLo := Nat.max_eq_left (le_of_not_ge hcmp)
      rw [hdLo_eq]
      exact le_trans dfloorLo_le (le_max_left _ _)
  set d := max DFLOOR (CLOG + logX / 3 - Real.log t)
  have hd_pos : 0 < d := lt_of_lt_of_le (div_pos hdLoR_pos hSR) hd_ge
  -- y = 1 + (LO4 + log t) / (2 * d)
  set y := 1 + (LO4 + Real.log t) / (2 * d)
  have hLO4_pos : 0 < LO4 := by unfold LO4; exact Real.log_pos (by norm_num)
  have hy_ge1 : 1 ≤ y := by
    have : 0 ≤ (LO4 + Real.log t) / (2 * d) := div_nonneg (by linarith) (by linarith)
    linarith
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
  set yHi := S + cdiv ((lo4Hi + ltHi) * S) (2 * dLo)
  have hy_le : y ≤ (yHi : ℝ) / S := by
    have hnum_le : LO4 + Real.log t ≤ ((lo4Hi + ltHi : ℕ) : ℝ) / S := by
      have := lo4_le
      push_cast; rw [add_div]; linarith
    have hden_ge : 2 * ((dLo : ℝ) / S) ≤ 2 * d := by linarith
    have hfrac : (LO4 + Real.log t) / (2 * d) ≤ (((lo4Hi + ltHi : ℕ) : ℝ) / S) / (2 * ((dLo : ℝ) / S)) := by
      exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    have hsimp : (((lo4Hi + ltHi : ℕ) : ℝ) / S) / (2 * ((dLo : ℝ) / S)) =
        (((lo4Hi + ltHi) * S : ℕ) : ℝ) / ((2 * dLo : ℕ) : ℝ) / S := by
      push_cast; field_simp [hSR.ne', hdLoR_pos.ne']
    have hceil := div_le_cdiv ((lo4Hi + ltHi) * S) (2 * dLo) (by omega)
    have hyHi_eq : ((yHi : ℕ) : ℝ) / S = 1 + (cdiv ((lo4Hi + ltHi) * S) (2 * dLo) : ℝ) / S := by
      dsimp [yHi]; push_cast; rw [add_div, div_self hSR.ne']
    rw [hyHi_eq]
    dsimp [y]
    have hstep : (LO4 + Real.log t) / (2 * d) ≤ (cdiv ((lo4Hi + ltHi) * S) (2 * dLo) : ℝ) / S := by
      calc
        (LO4 + Real.log t) / (2 * d) ≤ (((lo4Hi + ltHi) * S : ℕ) : ℝ) / ((2 * dLo : ℕ) : ℝ) / S := by
          rwa [← hsimp]
        _ ≤ (cdiv ((lo4Hi + ltHi) * S) (2 * dLo) : ℝ) / S := div_le_div_of_nonneg_right hceil hSR.le
    linarith
  have hlogY : Real.log y ≤ (logPadeUpper yHi : ℝ) / S :=
    logPadeUpper_sound y yHi hy_pos (Nat.le_add_right S _) hy_le
  -- R upper bound
  set R := (27125 / 100000 : ℝ) * Real.log y + (41415 / 100000)
  set RHi := cdiv (27125 * logPadeUpper yHi) 100000 + 41415 * (S / 100000)
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ Real.log y := Real.log_nonneg hy_ge1
    dsimp [R]; positivity
  have hR_le : R ≤ (RHi : ℝ) / S := by
    have hceil := div_le_cdiv (27125 * logPadeUpper yHi) 100000 (by decide)
    have h41415 : (41415 / 100000 : ℝ) = ((41415 * (S / 100000) : ℕ) : ℝ) / S := by
      unfold S; norm_num
    have hRHi_eq : (RHi : ℝ) / S = (cdiv (27125 * logPadeUpper yHi) 100000 : ℝ) / S + (41415 / 100000 : ℝ) := by
      dsimp [RHi]; rw [Nat.cast_add, add_div, ← h41415]
    rw [hRHi_eq]
    dsimp [R]
    apply add_le_add _ le_rfl
    calc
      (27125 / 100000 : ℝ) * Real.log y
        ≤ (27125 / 100000 : ℝ) * ((logPadeUpper yHi : ℝ) / S) :=
          mul_le_mul_of_nonneg_left hlogY (by norm_num)
      _ = (((27125 * logPadeUpper yHi : ℕ) : ℝ) / (100000 : ℕ)) / S := by push_cast; ring
      _ ≤ (cdiv (27125 * logPadeUpper yHi) 100000 : ℝ) / S := div_le_div_of_nonneg_right hceil hSR.le
  -- L upper bound
  set L := z t * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) + (1366 / 100) * Real.log t + (3755 / 100)
  set LHi := cdiv (ZNum m * (325 * ltHi + 782 * S)) (100 * ZDen m) + cdiv (1366 * ltHi + 3755 * S) 100
  have hZDen_pos : 0 < ZDen m := ZDen_pos ⟨m, by omega⟩
  have hZDenR : (0 : ℝ) < (ZDen m : ℝ) := by exact_mod_cast hZDen_pos
  have hL_le : L ≤ (LHi : ℝ) / S := by
    have h1 : z t * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) ≤
        (cdiv (ZNum m * (325 * ltHi + 782 * S)) (100 * ZDen m) : ℝ) / S := by
      have ha : (325 / 100 : ℝ) * Real.log t + (782 / 100) ≤
          ((325 * ltHi + 782 * S : ℕ) : ℝ) / (100 * S) := by
        have hlt' : Real.log t * S ≤ (ltHi : ℝ) := (le_div_iff₀ hSR).mp hlt_le
        push_cast; rw [le_div_iff₀ (by positivity)]; linarith
      have hb : z t * ((325 / 100 : ℝ) * Real.log t + (782 / 100)) ≤
          Z ⟨m, by omega⟩ * (((325 * ltHi + 782 * S : ℕ) : ℝ) / (100 * S)) :=
        mul_le_mul hz_le ha (by positivity) (Z_pos ⟨m, by omega⟩).le
      have hceil := div_le_cdiv (ZNum m * (325 * ltHi + 782 * S)) (100 * ZDen m) (by positivity)
      apply le_trans hb
      unfold Z
      have hrew : (ZNum m : ℝ) / (ZDen m : ℝ) * (((325 * ltHi + 782 * S : ℕ) : ℝ) / (100 * S)) =
          (((ZNum m * (325 * ltHi + 782 * S) : ℕ) : ℝ) / ((100 * ZDen m : ℕ) : ℝ)) / S := by
        push_cast; field_simp [hZDenR.ne', hSR.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hceil hSR.le
    have h2 : (1366 / 100 : ℝ) * Real.log t + (3755 / 100) ≤
        (cdiv (1366 * ltHi + 3755 * S) 100 : ℝ) / S := by
      have ha : (1366 / 100 : ℝ) * Real.log t + (3755 / 100) ≤
          (((1366 * ltHi + 3755 * S : ℕ) : ℝ) / (100 : ℕ)) / S := by
        have hlt' : Real.log t * S ≤ (ltHi : ℝ) := (le_div_iff₀ hSR).mp hlt_le
        push_cast; rw [div_div, le_div_iff₀ (by positivity)]; linarith
      have hceil := div_le_cdiv (1366 * ltHi + 3755 * S) 100 (by decide)
      exact le_trans ha (div_le_div_of_nonneg_right hceil hSR.le)
    dsimp [L, LHi]
    push_cast
    rw [add_div]
    linarith
  -- term1 upper bound
  set rlHi := cdiv (RHi * ltHi) S + 8764 * (S / 10000)
  have hrl_le : R * Real.log t + (8764 / 10000 : ℝ) ≤ (rlHi : ℝ) / S := by
    have hprod : R * Real.log t ≤ ((RHi * ltHi : ℕ) : ℝ) / S / S := by
      have h1 := mul_le_mul hR_le hlt_le hlt_nonneg (by positivity)
      have h2 : (RHi : ℝ) / S * ((ltHi : ℝ) / S) = ((RHi * ltHi : ℕ) : ℝ) / S / S := by push_cast; ring
      linarith
    have hceil := div_le_cdiv (RHi * ltHi) S S_pos
    have h8764 : (8764 / 10000 : ℝ) = ((8764 * (S / 10000) : ℕ) : ℝ) / S := by unfold S; norm_num
    have hrlHi_eq : (rlHi : ℝ) / S = (cdiv (RHi * ltHi) S : ℝ) / S + (8764 / 10000 : ℝ) := by
      dsimp [rlHi]; rw [Nat.cast_add, add_div, ← h8764]
    rw [hrlHi_eq]
    have : R * Real.log t ≤ (cdiv (RHi * ltHi) S : ℝ) / S :=
      le_trans hprod (div_le_div_of_nonneg_right hceil hSR.le)
    linarith
  set num1 := cdiv (rlHi * get64 primSqrtZHi m) S + 2526 * (S / 1000)
  have hnum1_le : (R * Real.log t + (8764 / 10000 : ℝ)) * Real.sqrt (z t) + (2526 / 1000) ≤
      (num1 : ℝ) / S := by
    have hprod : (R * Real.log t + (8764 / 10000 : ℝ)) * Real.sqrt (z t) ≤
        ((rlHi * get64 primSqrtZHi m : ℕ) : ℝ) / S / S := by
      have h1 := mul_le_mul hrl_le hsqrtZ_le (Real.sqrt_nonneg _) (by positivity)
      have h2 : (rlHi : ℝ) / S * ((get64 primSqrtZHi m : ℝ) / S) = ((rlHi * get64 primSqrtZHi m : ℕ) : ℝ) / S / S := by
        push_cast; ring
      linarith
    have hceil := div_le_cdiv (rlHi * get64 primSqrtZHi m) S S_pos
    have h2526 : (2526 / 1000 : ℝ) = ((2526 * (S / 1000) : ℕ) : ℝ) / S := by unfold S; norm_num
    have hnum1_eq : (num1 : ℝ) / S = (cdiv (rlHi * get64 primSqrtZHi m) S : ℝ) / S + (2526 / 1000 : ℝ) := by
      dsimp [num1]; rw [Nat.cast_add, add_div, ← h2526]
    rw [hnum1_eq]
    have : (R * Real.log t + (8764 / 10000 : ℝ)) * Real.sqrt (z t) ≤
        (cdiv (rlHi * get64 primSqrtZHi m) S : ℝ) / S :=
      le_trans hprod (div_le_div_of_nonneg_right hceil hSR.le)
    linarith
  have hterm1 : ((R * Real.log t + (8764 / 10000 : ℝ)) * Real.sqrt (z t) + (2526 / 1000)) / Real.sqrt t ≤
      (cdiv (num1 * S) stLo : ℝ) / S := by
    have hstLoR : (0 : ℝ) < (stLo : ℝ) := by exact_mod_cast hstLo
    have hdiv := div_le_div₀ (by positivity) hnum1_le (div_pos hstLoR hSR) hst_ge
    have hrew : ((num1 : ℝ) / S) / ((stLo : ℝ) / S) = (((num1 * S : ℕ) : ℝ) / (stLo : ℝ)) / S := by
      push_cast; field_simp [hSR.ne', hstLoR.ne']
    have hceil := div_le_cdiv (num1 * S) stLo hstLo
    calc
      _ ≤ ((num1 : ℝ) / S) / ((stLo : ℝ) / S) := hdiv
      _ = (((num1 * S : ℕ) : ℝ) / (stLo : ℝ)) / S := hrew
      _ ≤ (cdiv (num1 * S) stLo : ℝ) / S := div_le_div_of_nonneg_right hceil hSR.le
  -- term2 upper bound
  have hterm2 : 2 * L / t ≤ (cdiv (2 * LHi * S) tLoS : ℝ) / S := by
    have htLoR : (0 : ℝ) < (tLoS : ℝ) := by exact_mod_cast htLo
    have h2L : 2 * L ≤ ((2 * LHi : ℕ) : ℝ) / S := by
      have hrew : ((2 * LHi : ℕ) : ℝ) / S = 2 * ((LHi : ℝ) / S) := by push_cast; ring
      rw [hrew]; linarith
    have hdiv := div_le_div₀ (by positivity) h2L (div_pos htLoR hSR) ht_ge
    have hrew : (((2 * LHi : ℕ) : ℝ) / S) / ((tLoS : ℝ) / S) =
        (((2 * LHi * S : ℕ) : ℝ) / (tLoS : ℝ)) / S := by
      push_cast; field_simp [hSR.ne', htLoR.ne']
    have hceil := div_le_cdiv (2 * LHi * S) tLoS htLo
    calc
      2 * L / t ≤ (((2 * LHi : ℕ) : ℝ) / S) / ((tLoS : ℝ) / S) := hdiv
      _ = (((2 * LHi * S : ℕ) : ℝ) / (tLoS : ℝ)) / S := hrew
      _ ≤ (cdiv (2 * LHi * S) tLoS : ℝ) / S := div_le_div_of_nonneg_right hceil hSR.le
  -- Combine
  have hpb_eq : (pbNat logXLo tLoS ltHi stLo m : ℝ) / S =
      (cdiv (num1 * S) stLo : ℝ) / S + (cdiv (2 * LHi * S) tLoS : ℝ) / S := by
    unfold pbNat; dsimp only; rw [Nat.cast_add, add_div]
  rw [hpb_eq]
  have hspec_eq : pointBound logX t =
      ((R * Real.log t + (8764 / 10000 : ℝ)) * Real.sqrt (z t) + (2526 / 1000)) / Real.sqrt t + 2 * L / t := by
    unfold pointBound; dsimp only [R, L, y, d]
  rw [hspec_eq]
  exact add_le_add hterm1 hterm2

/-- Find smallest `m < 12` with `tHiS < 2 * PNat (m + 1) * S`. -/
def zIdxNatAux (tHiS : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let m := zIdxNatAux tHiS k
    if tHiS < 2 * PNat (m + 1) * S then m else k + 1

def zIdxNat (tHiS : ℕ) : ℕ := zIdxNatAux tHiS 11

/-- Precomputed per-scale bounds for an X-interval `[XL, XH]`. -/
structure ScaleParams where
  xlNum : ℕ
  xlDen : ℕ
  xhNum : ℕ
  xhDen : ℕ
  logXLLo : ℕ
  logXLHi : ℕ
  xlNegSixthHi : ℕ
  c0Lo : ℕ
  c0Hi : ℕ
  sqrtC0Lo : ℕ
  logC0Hi : ℕ
  xhThirdHi : ℕ

/-- Soundness predicate for `ScaleParams`. -/
structure ScaleValid (sp : ScaleParams) (XL XH : ℝ) : Prop where
  xl_eq : XL = (sp.xlNum : ℝ) / sp.xlDen
  xh_eq : XH = (sp.xhNum : ℝ) / sp.xhDen
  xlNum_pos : 0 < sp.xlNum
  xlDen_pos : 0 < sp.xlDen
  xhNum_pos : 0 < sp.xhNum
  xhDen_pos : 0 < sp.xhDen
  logXL_lo : (sp.logXLLo : ℝ) / S ≤ Real.log XL
  logXL_hi : Real.log XL ≤ (sp.logXLHi : ℝ) / S
  xlNegSixth_le : XL ^ (-(1 : ℝ) / 6) ≤ (sp.xlNegSixthHi : ℝ) / S
  c0_lo : (sp.c0Lo : ℝ) / S ≤ c0Of XL
  c0_hi : c0Of XL ≤ (sp.c0Hi : ℝ) / S
  sqrtC0_lo : (sp.sqrtC0Lo : ℝ) / S ≤ Real.sqrt (c0Of XL)
  logC0_hi : Real.log (c0Of XL) ≤ (sp.logC0Hi : ℝ) / S
  xhThird_le : XH ^ ((1 : ℝ) / 3) ≤ (sp.xhThirdHi : ℝ) / S

/-- Helper to evaluate all eligible primorial jumps `m = 0..10` for a branch. -/
def jumpMax (logXLo smallHi tLoS tmaxHi : ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | k + 1 =>
    let acc := jumpMax logXLo smallHi tLoS tmaxHi base k
    let tpS := 2 * PNat k * S
    if tLoS ≤ tpS && tpS ≤ tmaxHi then
      max acc (pbNat logXLo tpS (get64 primLogHi k) (get64 primSqrtLo k) k + smallHi)
    else acc

theorem jumpMax_ge_base (logXLo smallHi tLoS tmaxHi base n : ℕ) :
    base ≤ jumpMax logXLo smallHi tLoS tmaxHi base n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    unfold jumpMax
    dsimp only
    split_ifs
    · exact le_trans ih (le_max_left _ _)
    · exact ih

theorem jumpMax_ge_at (logXLo smallHi tLoS tmaxHi base n k : ℕ)
    (hk : k < n) (ht1 : tLoS ≤ 2 * PNat k * S) (ht2 : 2 * PNat k * S ≤ tmaxHi) :
    pbNat logXLo (2 * PNat k * S) (get64 primLogHi k) (get64 primSqrtLo k) k + smallHi ≤
      jumpMax logXLo smallHi tLoS tmaxHi base n := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold jumpMax
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · have hcond : (decide (tLoS ≤ 2 * PNat k * S) && decide (2 * PNat k * S ≤ tmaxHi)) = true := by
        simp [ht1, ht2]
      rw [if_pos hcond]
      exact le_max_right _ _
    · have h1 := ih hlt
      split_ifs
      · exact le_trans h1 (le_max_left _ _)
      · exact h1

/-- Evaluate a single branch `(tLoS, tHiS, ltHi, stLo)` on a non-trivial block. -/
def evalBranch (logXLo smallHi hHi tmaxHi tLoS tHiS ltHi stLo : ℕ) : ℕ :=
  if tmaxHi < tLoS then
    min hHi trivHi
  else
    let m := zIdxNat tHiS
    if m < 12 && 0 < tLoS && 0 < stLo && S ≤ tLoS && tHiS < 2 * PNat (m + 1) * S then
      let b0 := max hHi (pbNat logXLo tLoS ltHi stLo m + smallHi)
      let bAll := jumpMax logXLo smallHi tLoS tmaxHi b0 11
      min bAll trivHi
    else
      trivHi

/-- Computable `(b0, b1, b2)` upper bounds for block `[j0, j1)` at scale `sp`. -/
def blockBounds (sp : ScaleParams) (j0 j1 : ℕ) : ℕ × ℕ × ℕ :=
  if j0 == 0 || 700 < j1 || j1 ≤ j0 || sp.xlNum * j0 < 216 * 10 ^ 20 * sp.xlDen then
    (trivHi, trivHi, trivHi)
  else
    let jMax := j1 - 1
    let logXLoSum := sp.logXLLo + get64 logJLoTbl j0
    let logXHiSum := sp.logXLHi + get64 logJHiTbl jMax
    let tmaxHi := cdiv (sp.xhThirdHi * get64 vBThirdHiTbl j1) (3 * S)
    if logXLoSum < log100Hi || logXHiSum < log100Lo || 2 * PNat 11 * S ≤ tmaxHi then
      (trivHi, trivHi, trivHi)
    else
      let logXLo := logXLoSum - log100Hi
      let logXHi := logXHiSum - log100Lo
      let xsmallHi := cdiv (sp.xlNegSixthHi * get64 vNegSixthHiTbl j0) S
      let smallHi := cdiv (38 * xsmallHi) 10
      let lx32 := sqrtUp5 (cdiv (logXHi ^ 3) S)
      let hHi := cdiv (276 * xsmallHi * lx32) (1000 * S) +
                 cdiv (1234 * xsmallHi * xsmallHi * logXHi) (S * S)
      -- Branch 0: t = 300000
      let b0 := evalBranch logXLo smallHi hHi tmaxHi (300000 * S) (300000 * S) log300kHi sqrt300kLo
      -- Branch 1: t = 3000 * j
      let b1 := evalBranch logXLo smallHi hHi tmaxHi
        (3000 * j0 * S) (3000 * jMax * S) (log3000Hi + get64 logJHiTbl jMax) (get64 sqrt3000JLoTbl j0)
      -- Branch 2: t = min(300000, c0 * j / 100)
      let b2 :=
        if 300000 * 100 * S ≤ sp.c0Lo * j0 then
          b0
        else if sp.logC0Hi + get64 logJHiTbl jMax < log100Lo then
          trivHi
        else
          let t2Lo := min (300000 * S) (sp.c0Lo * j0 / 100)
          let t2Hi := min (300000 * S) (cdiv (sp.c0Hi * jMax) 100)
          let lt2Hi := min log300kHi (sp.logC0Hi + get64 logJHiTbl jMax - log100Lo)
          let st2Lo := min sqrt300kLo (sp.sqrtC0Lo * get64 sqrtJLoTbl j0 / (10 * S))
          evalBranch logXLo smallHi hHi tmaxHi t2Lo t2Hi lt2Hi st2Lo
      (b0, b1, b2)

/-- Soundness of `evalBranch` for a single bin `j` and branch `i`. -/
theorem evalBranch_sound {XL XH : ℝ} {j : Fin 1000} {i : Fin 3}
    {logXLo smallHi hHi tmaxHi tLoS tHiS ltHi stLo : ℕ}
    (hnotTriv : ¬(XL * vA j < X0 ∨ vA j < 1 / 100))
    (hlogX : (logXLo : ℝ) / S ≤ Real.log (XL * vA j))
    (hsmall : smallQ (XL * vA j) ≤ (smallHi : ℝ) / S)
    (hh : hLargeQ (XL * vA j) ≤ (hHi : ℝ) / S)
    (htmax : (XH * vB j) ^ ((1 : ℝ) / 3) / 3 ≤ (tmaxHi : ℝ) / S)
    (htmax_prim : tmaxHi < 2 * PNat 11 * S)
    (ht_lo : (tLoS : ℝ) / S ≤ tLower XL j i)
    (ht_hi : tLower XL j i ≤ (tHiS : ℝ) / S)
    (hlt_hi : Real.log (tLower XL j i) ≤ (ltHi : ℝ) / S)
    (hst_lo : (stLo : ℝ) / S ≤ Real.sqrt (tLower XL j i)) :
    branchBinBound XL XH j i ≤ (evalBranch logXLo smallHi hHi tmaxHi tLoS tHiS ltHi stLo : ℝ) / S := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast S_pos
  unfold evalBranch
  dsimp only
  by_cases hlt_tmax : tmaxHi < tLoS
  · rw [if_pos hlt_tmax]
    have hnot_tle : ¬(tLower XL j i ≤ (XH * vB j) ^ ((1 : ℝ) / 3) / 3) := by
      have h1 : (tmaxHi : ℝ) / S < (tLoS : ℝ) / S :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt_tmax) hSR
      linarith
    unfold branchBinBound
    rw [if_neg hnotTriv]
    dsimp only
    rw [if_neg hnot_tle, if_neg hnot_tle, Nat.cast_min, min_div_of_nonneg _ _ hSR.le]
    apply le_min
    · exact le_trans (min_le_left _ _) hh
    · exact le_trans (min_le_right _ _) triv_le
  · rw [if_neg hlt_tmax]
    generalize zIdxNat tHiS = m
    split_ifs with hcond
    swap
    · exact le_trans (branchBinBound_le_triv XL XH j i) triv_le
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨hm, htLoPos⟩, hstLoPos⟩, htGe1⟩, htPrim⟩ := hcond
    have hle_triv : branchBinBound XL XH j i ≤ (trivHi : ℝ) / S :=
      le_trans (branchBinBound_le_triv XL XH j i) triv_le
    rw [Nat.cast_min, min_div_of_nonneg _ _ hSR.le]
    apply le_min _ hle_triv
    -- Now prove `branchBinBound XL XH j i ≤ bAll / S`
    unfold branchBinBound
    rw [if_neg hnotTriv]
    dsimp only
    apply le_trans (min_le_left _ _)
    set b0 := max hHi (pbNat logXLo tLoS ltHi stLo m + smallHi)
    set bAll := jumpMax logXLo smallHi tLoS tmaxHi b0 11
    have hb0_le : b0 ≤ bAll := jumpMax_ge_base logXLo smallHi tLoS tmaxHi b0 11
    have hh_le_bAll : hLargeQ (XL * vA j) ≤ (bAll : ℝ) / S := by
      have : hHi ≤ bAll := le_trans (le_max_left _ _) hb0_le
      exact le_trans hh (div_le_div_of_nonneg_right (by exact_mod_cast this) hSR.le)
    split_ifs with htle
    · -- `t ≤ tmax`, prove `Finset.fold max candBase ... ≤ bAll / S`
      have ht1 : 1 ≤ tLower XL j i := by
        have : (1 : ℝ) ≤ (tLoS : ℝ) / S := by
          rw [one_le_div hSR]; exact_mod_cast htGe1
        linarith
      have htPrimR : tLower XL j i < (2 * P ⟨m + 1, by omega⟩ : ℝ) := by
        have h1 : (tHiS : ℝ) / S < (2 * PNat (m + 1) : ℝ) := by
          rw [div_lt_iff₀ hSR]
          have : ((tHiS : ℕ) : ℝ) < ((2 * PNat (m + 1) * S : ℕ) : ℝ) := by exact_mod_cast htPrim
          push_cast at this; linarith
        simpa [P] using lt_of_le_of_lt ht_hi h1
      have hpb_t : pointBound (Real.log (XL * vA j)) (tLower XL j i) + smallQ (XL * vA j) ≤
          (bAll : ℝ) / S := by
        have h1 := pbNat_sound (Real.log (XL * vA j)) (tLower XL j i) logXLo tLoS ltHi stLo m
          hm htLoPos hstLoPos hlogX ht1 ht_lo hlt_hi hst_lo htPrimR
        have h2 : pbNat logXLo tLoS ltHi stLo m + smallHi ≤ bAll :=
          le_trans (le_max_right _ _) hb0_le
        have h3 : (pbNat logXLo tLoS ltHi stLo m : ℝ) / S + (smallHi : ℝ) / S ≤ (bAll : ℝ) / S := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hSR.le
        linarith
      have hbase_le : max (hLargeQ (XL * vA j))
          (pointBound (Real.log (XL * vA j)) (tLower XL j i) + smallQ (XL * vA j)) ≤ (bAll : ℝ) / S :=
        max_le hh_le_bAll hpb_t
      rw [Finset.fold_max_le]
      refine ⟨hbase_le, fun k _ => ?_⟩
      split_ifs with hjk
      · -- `t ≤ 2 * P k ∧ 2 * P k ≤ tmax`
        have hk_lt11 : k.val < 11 := by
          by_contra hge
          push_neg at hge
          have hP11 : P ⟨11, by decide⟩ ≤ P k := by
            rcases Nat.eq_or_lt_of_le hge with heq | hlt
            · have : (⟨11, by decide⟩ : Fin 18) = k := Fin.ext heq
              rw [this]
            · exact le_of_lt (P_strictMono hlt)
          have h1 : (2 * PNat 11 : ℝ) ≤ (2 * P k : ℝ) := by
            simpa [P] using (show (2 * P ⟨11, by decide⟩ : ℝ) ≤ (2 * P k : ℝ) from by exact_mod_cast Nat.mul_le_mul_left 2 hP11)
          have h2 : (tmaxHi : ℝ) / S < (2 * PNat 11 : ℝ) := by
            rw [div_lt_iff₀ hSR]
            have : ((tmaxHi : ℕ) : ℝ) < ((2 * PNat 11 * S : ℕ) : ℝ) := by exact_mod_cast htmax_prim
            push_cast at this; linarith
          linarith [hjk.2]
        have htp_ge : tLoS ≤ 2 * PNat k.val * S := by
          have : (tLoS : ℝ) / S ≤ (2 * P k : ℝ) := le_trans ht_lo hjk.1
          rw [div_le_iff₀ hSR] at this
          have hcast : (tLoS : ℝ) ≤ ((2 * PNat k.val * S : ℕ) : ℝ) := by
            simpa [P, Nat.cast_mul] using this
          exact_mod_cast hcast
        have htp_le : 2 * PNat k.val * S ≤ tmaxHi := by
          have : (2 * P k : ℝ) ≤ (tmaxHi : ℝ) / S := le_trans hjk.2 htmax
          rw [le_div_iff₀ hSR] at this
          have hcast : ((2 * PNat k.val * S : ℕ) : ℝ) ≤ (tmaxHi : ℝ) := by
            simpa [P, Nat.cast_mul] using this
          exact_mod_cast hcast
        have htp_pos : 0 < 2 * PNat k.val * S := by
          have hPpos : 0 < PNat k.val := by
            have : ∀ n : Fin 12, 0 < PNat n.val := by decide
            exact this ⟨k.val, by omega⟩
          exact Nat.mul_pos (Nat.mul_pos (by decide) hPpos) S_pos
        have hst_pos : 0 < get64 primSqrtLo k.val := by
          have : ∀ n : Fin 11, 0 < get64 primSqrtLo n.val := by decide
          exact this ⟨k.val, hk_lt11⟩
        have hprim := prim_bounds k (by omega)
        have htp_ge1 : (1 : ℝ) ≤ (2 * P k : ℝ) := by
          have hPpos : 1 ≤ PNat k.val := by
            have : ∀ n : Fin 12, 1 ≤ PNat n.val := by decide
            exact this ⟨k.val, by omega⟩
          have : (1 : ℕ) ≤ 2 * P k := by unfold P; omega
          exact_mod_cast this
        have htp_lt_next : (2 * P k : ℝ) < (2 * P ⟨k.val + 1, by omega⟩ : ℝ) := by
          have := P_strictMono (show k < ⟨k.val + 1, by omega⟩ from Nat.lt_succ_self k.val)
          exact_mod_cast Nat.mul_lt_mul_of_pos_left this (by decide : 0 < 2)
        have hpb_k := pbNat_sound (Real.log (XL * vA j)) (2 * P k : ℝ)
          logXLo (2 * PNat k.val * S) (get64 primLogHi k.val) (get64 primSqrtLo k.val) k.val
          (by omega) htp_pos hst_pos hlogX htp_ge1
          (by unfold P; push_cast; rw [mul_div_cancel_right₀ _ hSR.ne'])
          (by simpa [Nat.cast_mul] using hprim.1)
          (by simpa [Nat.cast_mul] using hprim.2.1)
          htp_lt_next
        have hjm := jumpMax_ge_at logXLo smallHi tLoS tmaxHi b0 11 k.val hk_lt11 htp_ge htp_le
        have h3 : (pbNat logXLo (2 * PNat k.val * S) (get64 primLogHi k.val) (get64 primSqrtLo k.val) k.val : ℝ) / S +
            (smallHi : ℝ) / S ≤ (bAll : ℝ) / S := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hjm) hSR.le
        linarith
      · exact hbase_le
    · exact hh_le_bAll

set_option maxHeartbeats 800000 in
/-- Soundness of `blockBounds` for all `j ∈ [j0, j1)` and all 3 branches. -/
theorem blockBounds_sound {sp : ScaleParams} {XL XH : ℝ} (hsp : ScaleValid sp XL XH)
    (j0 j1 : ℕ) (j : Fin 1000) (hj0 : j0 ≤ j.val) (hj1 : j.val < j1) :
    let b := blockBounds sp j0 j1
    branchBinBound XL XH j 0 ≤ (b.1 : ℝ) / S ∧
    branchBinBound XL XH j 1 ≤ (b.2.1 : ℝ) / S ∧
    branchBinBound XL XH j 2 ≤ (b.2.2 : ℝ) / S := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast S_pos
  have htriv : ∀ i : Fin 3, branchBinBound XL XH j i ≤ (trivHi : ℝ) / S :=
    fun i => le_trans (branchBinBound_le_triv XL XH j i) triv_le
  unfold blockBounds
  dsimp only
  by_cases hguard1 : (j0 == 0 || decide (700 < j1) || decide (j1 ≤ j0) || decide (sp.xlNum * j0 < 216 * 10 ^ 20 * sp.xlDen)) = true
  · rw [if_pos hguard1]; exact ⟨htriv 0, htriv 1, htriv 2⟩
  rw [if_neg hguard1]
  by_cases hguard2 : (decide (sp.logXLLo + get64 logJLoTbl j0 < log100Hi) ||
      decide (sp.logXLHi + get64 logJHiTbl (j1 - 1) < log100Lo) ||
      decide (2 * PNat 11 * S ≤ cdiv (sp.xhThirdHi * get64 vBThirdHiTbl j1) (3 * S))) = true
  · rw [if_pos hguard2]; exact ⟨htriv 0, htriv 1, htriv 2⟩
  rw [if_neg hguard2]
  · -- Non-trivial block: extract all guards
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hguard1 hguard2
    obtain ⟨⟨⟨hj0_ne0, hj1_le700⟩, hj0_lt_j1⟩, hx0_nat⟩ := hguard1
    obtain ⟨⟨hlogLo_ge, hlogHi_ge⟩, htmax_prim⟩ := hguard2
    have hj0_pos : 1 ≤ j0 := by omega
    have hj_pos : 1 ≤ j.val := by omega
    have hjMax_pos : 1 ≤ j1 - 1 := by omega
    have hj_le_jMax : j.val ≤ j1 - 1 := by omega
    have hj_le700 : j.val ≤ 700 := by omega
    have hj1_le700' : j1 ≤ 700 := by omega
    have hXL_pos : 0 < XL := by
      rw [hsp.xl_eq]; exact div_pos (by exact_mod_cast hsp.xlNum_pos) (by exact_mod_cast hsp.xlDen_pos)
    have hXH_pos : 0 < XH := by
      rw [hsp.xh_eq]; exact div_pos (by exact_mod_cast hsp.xhNum_pos) (by exact_mod_cast hsp.xhDen_pos)
    have hva_ge : (j0 : ℝ) / 100 ≤ vA j := by
      unfold vA; exact div_le_div_of_nonneg_right (by exact_mod_cast hj0) (by norm_num)
    have hva_le : vA j ≤ ((j1 - 1 : ℕ) : ℝ) / 100 := by
      unfold vA; exact div_le_div_of_nonneg_right (by exact_mod_cast hj_le_jMax) (by norm_num)
    have hvb_le : vB j ≤ (j1 : ℝ) / 100 := by
      unfold vB; exact div_le_div_of_nonneg_right (by exact_mod_cast hj1) (by norm_num)
    have hva_pos : 0 < vA j := by
      unfold vA; exact div_pos (by exact_mod_cast hj_pos) (by norm_num)
    have hlx_pos : 0 < XL * vA j := mul_pos hXL_pos hva_pos
    have hnotTriv : ¬(XL * vA j < X0 ∨ vA j < 1 / 100) := by
      push_neg
      constructor
      · have hxlj0 : X0 ≤ XL * ((j0 : ℝ) / 100) := by
          rw [hsp.xl_eq]
          unfold X0
          have hdenR : (0 : ℝ) < (sp.xlDen : ℝ) := by exact_mod_cast hsp.xlDen_pos
          have hcast : ((216 * 10 ^ 20 * sp.xlDen : ℕ) : ℝ) ≤ ((sp.xlNum * j0 : ℕ) : ℝ) := by
            exact_mod_cast hx0_nat
          push_cast at hcast
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
          linarith
        exact le_trans hxlj0 (mul_le_mul_of_nonneg_left hva_ge hXL_pos.le)
      · unfold vA
        exact div_le_div_of_nonneg_right (by exact_mod_cast hj_pos) (by norm_num)
    -- J-table bounds at j0, jMax, j1
    have hj0_tbl := jTable_bounds j0 hj0_pos (by omega)
    have hjMax_tbl := jTable_bounds (j1 - 1) hjMax_pos (by omega)
    have hj1_tbl := jTable_bounds j1 (by omega) hj1_le700'
    -- log(XL * vA j) bounds
    set logXLo := sp.logXLLo + get64 logJLoTbl j0 - log100Hi
    set logXHi := sp.logXLHi + get64 logJHiTbl (j1 - 1) - log100Lo
    have hlogX_lo : (logXLo : ℝ) / S ≤ Real.log (XL * vA j) := by
      have h1 : Real.log (XL * ((j0 : ℝ) / 100)) ≤ Real.log (XL * vA j) :=
        Real.log_le_log (mul_pos hXL_pos (by positivity)) (mul_le_mul_of_nonneg_left hva_ge hXL_pos.le)
      have hsplit : Real.log (XL * ((j0 : ℝ) / 100)) = Real.log XL + Real.log (j0 : ℝ) - Real.log 100 := by
        rw [Real.log_mul hXL_pos.ne' (by positivity), Real.log_div (by positivity) (by norm_num)]
        ring
      rw [hsplit] at h1
      have hsub : (logXLo : ℝ) / S = (sp.logXLLo : ℝ) / S + (get64 logJLoTbl j0 : ℝ) / S - (log100Hi : ℝ) / S := by
        dsimp [logXLo]; rw [Nat.cast_sub hlogLo_ge, Nat.cast_add]; ring
      rw [hsub]
      linarith [hsp.logXL_lo, hj0_tbl.1, log100_bounds.2]
    have hlogX_hi : Real.log (XL * vA j) ≤ (logXHi : ℝ) / S := by
      have h1 : Real.log (XL * vA j) ≤ Real.log (XL * (((j1 - 1 : ℕ) : ℝ) / 100)) :=
        Real.log_le_log hlx_pos (mul_le_mul_of_nonneg_left hva_le hXL_pos.le)
      have hsplit : Real.log (XL * (((j1 - 1 : ℕ) : ℝ) / 100)) =
          Real.log XL + Real.log ((j1 - 1 : ℕ) : ℝ) - Real.log 100 := by
        rw [Real.log_mul hXL_pos.ne' (by positivity), Real.log_div (by positivity) (by norm_num)]
        ring
      rw [hsplit] at h1
      have hsub : (logXHi : ℝ) / S = (sp.logXLHi : ℝ) / S + (get64 logJHiTbl (j1 - 1) : ℝ) / S - (log100Lo : ℝ) / S := by
        dsimp [logXHi]; rw [Nat.cast_sub hlogHi_ge, Nat.cast_add]; ring
      rw [hsub]
      linarith [hsp.logXL_hi, hjMax_tbl.2.1, log100_bounds.1]
    have hlogX_nonneg : 0 ≤ Real.log (XL * vA j) := by
      have : (1 : ℝ) ≤ XL * vA j := by
        have hX0 : (1 : ℝ) ≤ X0 := by unfold X0; norm_num
        have := (not_or.mp hnotTriv).1
        linarith
      exact Real.log_nonneg this
    -- xsmall and smallQ bounds
    set xsmallHi := cdiv (sp.xlNegSixthHi * get64 vNegSixthHiTbl j0) S
    have hxsmall_le : (XL * vA j) ^ (-(1 : ℝ) / 6) ≤ (xsmallHi : ℝ) / S := by
      have h1 : (XL * vA j) ^ (-(1 : ℝ) / 6) ≤ (XL * ((j0 : ℝ) / 100)) ^ (-(1 : ℝ) / 6) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hXL_pos (by positivity))
          (mul_le_mul_of_nonneg_left hva_ge hXL_pos.le) (by norm_num)
      have h2 : (XL * ((j0 : ℝ) / 100)) ^ (-(1 : ℝ) / 6) =
          XL ^ (-(1 : ℝ) / 6) * ((j0 : ℝ) / 100) ^ (-(1 : ℝ) / 6) :=
        Real.mul_rpow hXL_pos.le (by positivity)
      have h3 : XL ^ (-(1 : ℝ) / 6) * ((j0 : ℝ) / 100) ^ (-(1 : ℝ) / 6) ≤
          ((sp.xlNegSixthHi * get64 vNegSixthHiTbl j0 : ℕ) : ℝ) / S / S := by
        have hmul := mul_le_mul hsp.xlNegSixth_le hj0_tbl.2.2.1 (Real.rpow_nonneg (by positivity) _) (by positivity)
        have hrew : (sp.xlNegSixthHi : ℝ) / S * ((get64 vNegSixthHiTbl j0 : ℝ) / S) =
            ((sp.xlNegSixthHi * get64 vNegSixthHiTbl j0 : ℕ) : ℝ) / S / S := by push_cast; ring
        linarith
      have hceil := div_le_cdiv (sp.xlNegSixthHi * get64 vNegSixthHiTbl j0) S S_pos
      calc
        (XL * vA j) ^ (-(1 : ℝ) / 6) ≤ ((sp.xlNegSixthHi * get64 vNegSixthHiTbl j0 : ℕ) : ℝ) / S / S := by
          linarith [h1, h2, h3]
        _ ≤ (xsmallHi : ℝ) / S := div_le_div_of_nonneg_right hceil hSR.le
    set smallHi := cdiv (38 * xsmallHi) 10
    have hsmall_le : smallQ (XL * vA j) ≤ (smallHi : ℝ) / S := by
      unfold smallQ
      have h1 : (38 / 10 : ℝ) * (XL * vA j) ^ (-(1 : ℝ) / 6) ≤ (((38 * xsmallHi : ℕ) : ℝ) / (10 : ℕ)) / S := by
        have hmul := mul_le_mul_of_nonneg_left hxsmall_le (by norm_num : (0 : ℝ) ≤ 38 / 10)
        have hrew : (38 / 10 : ℝ) * ((xsmallHi : ℝ) / S) = (((38 * xsmallHi : ℕ) : ℝ) / (10 : ℕ)) / S := by
          push_cast; ring
        linarith
      have hceil := div_le_cdiv (38 * xsmallHi) 10 (by decide)
      exact le_trans h1 (div_le_div_of_nonneg_right hceil hSR.le)
    -- hLargeQ bound
    set lx32 := sqrtUp5 (cdiv (logXHi ^ 3) S)
    have hlx32_le : (Real.log (XL * vA j)) ^ ((3 : ℝ) / 2) ≤ (lx32 : ℝ) / S := by
      apply rpow_three_halves_le hlogX_nonneg (by positivity)
      have h1 : (Real.log (XL * vA j)) ^ 3 ≤ ((logXHi : ℝ) / S) ^ 3 :=
        pow_le_pow_left₀ hlogX_nonneg hlogX_hi 3
      apply le_trans h1
      rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hSR 3) (pow_pos hSR 2)]
      have hsq : cdiv (logXHi ^ 3) S ≤ lx32 * lx32 :=
        le_sq_sqrtUp5 (cdiv (logXHi ^ 3) S)
      have hceil := div_le_cdiv (logXHi ^ 3) S S_pos
      have h2 : ((logXHi ^ 3 : ℕ) : ℝ) / S ≤ ((lx32 * lx32 : ℕ) : ℝ) :=
        le_trans hceil (by exact_mod_cast hsq)
      rw [div_le_iff₀ hSR] at h2
      push_cast at h2 ⊢
      nlinarith [sq_pos_of_pos hSR]
    set hHi := cdiv (276 * xsmallHi * lx32) (1000 * S) + cdiv (1234 * xsmallHi * xsmallHi * logXHi) (S * S)
    have hh_le : hLargeQ (XL * vA j) ≤ (hHi : ℝ) / S := by
      unfold hLargeQ
      dsimp only
      have hxs_nn : 0 ≤ (XL * vA j) ^ (-(1 : ℝ) / 6) := Real.rpow_nonneg hlx_pos.le _
      have ht1 : (276 / 1000 : ℝ) * (XL * vA j) ^ (-(1 : ℝ) / 6) * (Real.log (XL * vA j)) ^ ((3 : ℝ) / 2) ≤
          (cdiv (276 * xsmallHi * lx32) (1000 * S) : ℝ) / S := by
        have hp1 := mul_le_mul hxsmall_le hlx32_le (Real.rpow_nonneg hlogX_nonneg _) (by positivity)
        have hp2 := mul_le_mul_of_nonneg_left hp1 (by norm_num : (0 : ℝ) ≤ 276 / 1000)
        have hrew : (276 / 1000 : ℝ) * ((xsmallHi : ℝ) / S * ((lx32 : ℝ) / S)) =
            (((276 * xsmallHi * lx32 : ℕ) : ℝ) / ((1000 * S : ℕ) : ℝ)) / S := by
          push_cast; field_simp [hSR.ne']
        have hceil := div_le_cdiv (276 * xsmallHi * lx32) (1000 * S) (Nat.mul_pos (by decide) S_pos)
        calc
          _ ≤ (276 / 1000 : ℝ) * ((xsmallHi : ℝ) / S * ((lx32 : ℝ) / S)) := by linarith
          _ = (((276 * xsmallHi * lx32 : ℕ) : ℝ) / ((1000 * S : ℕ) : ℝ)) / S := hrew
          _ ≤ (cdiv (276 * xsmallHi * lx32) (1000 * S) : ℝ) / S := div_le_div_of_nonneg_right hceil hSR.le
      have ht2 : 1234 * (XL * vA j) ^ (-(1 : ℝ) / 6) * (XL * vA j) ^ (-(1 : ℝ) / 6) * Real.log (XL * vA j) ≤
          (cdiv (1234 * xsmallHi * xsmallHi * logXHi) (S * S) : ℝ) / S := by
        have hp1 := mul_le_mul hxsmall_le hxsmall_le hxs_nn (by positivity)
        have hp2 := mul_le_mul hp1 hlogX_hi hlogX_nonneg (by positivity)
        have hp3 := mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 1234)
        have hrew : (1234 : ℝ) * (((xsmallHi : ℝ) / S * ((xsmallHi : ℝ) / S)) * ((logXHi : ℝ) / S)) =
            (((1234 * xsmallHi * xsmallHi * logXHi : ℕ) : ℝ) / ((S * S : ℕ) : ℝ)) / S := by
          push_cast; field_simp [hSR.ne']
        have hceil := div_le_cdiv (1234 * xsmallHi * xsmallHi * logXHi) (S * S) (Nat.mul_pos S_pos S_pos)
        calc
          _ ≤ (1234 : ℝ) * (((xsmallHi : ℝ) / S * ((xsmallHi : ℝ) / S)) * ((logXHi : ℝ) / S)) := by linarith
          _ = (((1234 * xsmallHi * xsmallHi * logXHi : ℕ) : ℝ) / ((S * S : ℕ) : ℝ)) / S := hrew
          _ ≤ (cdiv (1234 * xsmallHi * xsmallHi * logXHi) (S * S) : ℝ) / S := div_le_div_of_nonneg_right hceil hSR.le
      dsimp [hHi]; push_cast; rw [add_div]; exact add_le_add ht1 ht2
    -- tmax bound
    set tmaxHi := cdiv (sp.xhThirdHi * get64 vBThirdHiTbl j1) (3 * S)
    have htmax_le : (XH * vB j) ^ ((1 : ℝ) / 3) / 3 ≤ (tmaxHi : ℝ) / S := by
      have h1 : (XH * vB j) ^ ((1 : ℝ) / 3) ≤ (XH * ((j1 : ℝ) / 100)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (mul_nonneg hXH_pos.le (by unfold vB; positivity))
          (mul_le_mul_of_nonneg_left hvb_le hXH_pos.le) (by norm_num)
      have h2 : (XH * ((j1 : ℝ) / 100)) ^ ((1 : ℝ) / 3) =
          XH ^ ((1 : ℝ) / 3) * ((j1 : ℝ) / 100) ^ ((1 : ℝ) / 3) :=
        Real.mul_rpow hXH_pos.le (by positivity)
      have h3 : XH ^ ((1 : ℝ) / 3) * ((j1 : ℝ) / 100) ^ ((1 : ℝ) / 3) / 3 ≤
          (((sp.xhThirdHi * get64 vBThirdHiTbl j1 : ℕ) : ℝ) / ((3 * S : ℕ) : ℝ)) / S := by
        have hp := mul_le_mul hsp.xhThird_le hj1_tbl.2.2.2.1 (Real.rpow_nonneg (by positivity) _) (by positivity)
        have hrew : ((sp.xhThirdHi : ℝ) / S * ((get64 vBThirdHiTbl j1 : ℝ) / S)) / 3 =
            (((sp.xhThirdHi * get64 vBThirdHiTbl j1 : ℕ) : ℝ) / ((3 * S : ℕ) : ℝ)) / S := by
          push_cast; field_simp [hSR.ne']
        rw [← hrew]; exact div_le_div_of_nonneg_right hp (by norm_num)
      have hceil := div_le_cdiv (sp.xhThirdHi * get64 vBThirdHiTbl j1) (3 * S) (Nat.mul_pos (by decide) S_pos)
      calc
        (XH * vB j) ^ ((1 : ℝ) / 3) / 3 ≤ (((sp.xhThirdHi * get64 vBThirdHiTbl j1 : ℕ) : ℝ) / ((3 * S : ℕ) : ℝ)) / S := by
          linarith [div_le_div_of_nonneg_right (h1.trans_eq h2) (by norm_num : (0 : ℝ) ≤ 3), h3]
        _ ≤ (tmaxHi : ℝ) / S := div_le_div_of_nonneg_right hceil hSR.le
    -- Branch 0: t = 300000
    set b0 := evalBranch logXLo smallHi hHi tmaxHi (300000 * S) (300000 * S) log300kHi sqrt300kLo
    have hb0 : branchBinBound XL XH j 0 ≤ (b0 : ℝ) / S := by
      apply evalBranch_sound hnotTriv hlogX_lo hsmall_le hh_le htmax_le htmax_prim
      · simp [tLower, R0, mul_div_cancel_right₀ _ hSR.ne']
      · simp [tLower, R0, mul_div_cancel_right₀ _ hSR.ne']
      · simpa [tLower, R0] using log300k_le
      · simpa [tLower, R0] using sqrt300k_ge
    -- Branch 1: t = 3000 * j
    set b1 := evalBranch logXLo smallHi hHi tmaxHi (3000 * j0 * S) (3000 * (j1 - 1) * S)
      (log3000Hi + get64 logJHiTbl (j1 - 1)) (get64 sqrt3000JLoTbl j0)
    have hb1 : branchBinBound XL XH j 1 ≤ (b1 : ℝ) / S := by
      have ht1_eq : tLower XL j 1 = 3000 * (j.val : ℝ) := by
        simp [tLower, R0, vA]; ring
      apply evalBranch_sound hnotTriv hlogX_lo hsmall_le hh_le htmax_le htmax_prim
      · rw [ht1_eq]; push_cast; rw [mul_div_cancel_right₀ _ hSR.ne']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj0) (by norm_num)
      · rw [ht1_eq]; push_cast; rw [mul_div_cancel_right₀ _ hSR.ne']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj_le_jMax) (by norm_num)
      · rw [ht1_eq, Real.log_mul (by norm_num) (by positivity)]
        have hle : Real.log (j.val : ℝ) ≤ Real.log ((j1 - 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hj_le_jMax)
        push_cast; rw [add_div]
        linarith [hle, log3000_le, hjMax_tbl.2.1]
      · rw [ht1_eq]
        exact le_trans hj0_tbl.2.2.2.2.2
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj0) (by norm_num)))
    -- Branch 2: t = min(300000, c0 * a)
    dsimp only
    refine ⟨hb0, hb1, ?_⟩
    split_ifs with hc0_ge hc0_log
    · -- `300000 ≤ c0 * a`, so `tLower XL j 2 = 300000 = tLower XL j 0`!
      have hc0a : R0 ≤ c0Of XL * vA j := by
        unfold R0
        have h1 : (300000 : ℝ) ≤ ((sp.c0Lo : ℝ) / S) * ((j0 : ℝ) / 100) := by
          have hcast : ((300000 * 100 * S : ℕ) : ℝ) ≤ ((sp.c0Lo * j0 : ℕ) : ℝ) := by exact_mod_cast hc0_ge
          push_cast at hcast
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
          linarith
        have h2 : ((sp.c0Lo : ℝ) / S) * ((j0 : ℝ) / 100) ≤ c0Of XL * vA j :=
          mul_le_mul hsp.c0_lo hva_ge (by positivity) (le_trans (by positivity) hsp.c0_lo)
        linarith
      have hteq : tLower XL j 2 = tLower XL j 0 := by
        simp [tLower, min_eq_left hc0a]
      have hbeq : branchBinBound XL XH j 2 = branchBinBound XL XH j 0 := by
        unfold branchBinBound; simp only [hteq]
      rw [hbeq]; exact hb0
    · exact htriv 2
    · -- General branch 2
      push_neg at hc0_log
      have hc0_pos : 0 < c0Of XL := by
        unfold c0Of; positivity
      have ht2_eq : tLower XL j 2 = min 300000 (c0Of XL * vA j) := rfl
      apply evalBranch_sound hnotTriv hlogX_lo hsmall_le hh_le htmax_le htmax_prim
      · rw [ht2_eq, Nat.cast_min, min_div_of_nonneg _ _ hSR.le]
        apply le_min
        · exact le_trans (min_le_left _ _) (by push_cast; rw [mul_div_cancel_right₀ _ hSR.ne'])
        · apply le_trans (min_le_right _ _)
          have hfl := floor_le (sp.c0Lo * j0) 100 (by decide)
          have h1 : ((sp.c0Lo * j0 / 100 : ℕ) : ℝ) / S ≤ ((sp.c0Lo : ℝ) / S) * ((j0 : ℝ) / 100) := by
            calc
              ((sp.c0Lo * j0 / 100 : ℕ) : ℝ) / S ≤ (((sp.c0Lo * j0 : ℕ) : ℝ) / 100) / S :=
                div_le_div_of_nonneg_right hfl hSR.le
              _ = ((sp.c0Lo : ℝ) / S) * ((j0 : ℝ) / 100) := by push_cast; ring
          exact le_trans h1 (mul_le_mul hsp.c0_lo hva_ge (by positivity) hc0_pos.le)
      · rw [ht2_eq, Nat.cast_min, min_div_of_nonneg _ _ hSR.le]
        apply le_min
        · exact le_trans (min_le_left _ _) (by push_cast; rw [mul_div_cancel_right₀ _ hSR.ne'])
        · apply le_trans (min_le_right _ _)
          have h1 : c0Of XL * vA j ≤ ((sp.c0Hi : ℝ) / S) * (((j1 - 1 : ℕ) : ℝ) / 100) :=
            mul_le_mul hsp.c0_hi hva_le hva_pos.le (by positivity)
          have hceil := div_le_cdiv (sp.c0Hi * (j1 - 1)) 100 (by decide)
          have hrew : (sp.c0Hi : ℝ) / S * (((j1 - 1 : ℕ) : ℝ) / 100) =
              (((sp.c0Hi * (j1 - 1) : ℕ) : ℝ) / 100) / S := by push_cast; ring
          calc
            c0Of XL * vA j ≤ (((sp.c0Hi * (j1 - 1) : ℕ) : ℝ) / 100) / S := by linarith
            _ ≤ (cdiv (sp.c0Hi * (j1 - 1)) 100 : ℝ) / S := div_le_div_of_nonneg_right hceil hSR.le
      · rw [ht2_eq, Nat.cast_min, min_div_of_nonneg _ _ hSR.le]
        apply le_min
        · exact le_trans (Real.log_le_log (lt_min (by norm_num) (mul_pos hc0_pos hva_pos)) (min_le_left _ _))
            log300k_le
        · have h1 : Real.log (min 300000 (c0Of XL * vA j)) ≤ Real.log (c0Of XL * (((j1 - 1 : ℕ) : ℝ) / 100)) :=
            Real.log_le_log (lt_min (by norm_num) (mul_pos hc0_pos hva_pos))
              (le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hva_le hc0_pos.le))
          rw [Real.log_mul hc0_pos.ne' (by positivity), Real.log_div (by positivity) (by norm_num)] at h1
          have hsub : ((sp.logC0Hi + get64 logJHiTbl (j1 - 1) - log100Lo : ℕ) : ℝ) / S =
              (sp.logC0Hi : ℝ) / S + (get64 logJHiTbl (j1 - 1) : ℝ) / S - (log100Lo : ℝ) / S := by
            rw [Nat.cast_sub hc0_log, Nat.cast_add]; ring
          rw [hsub]
          linarith [h1, hsp.logC0_hi, hjMax_tbl.2.1, log100_bounds.1]
      · rw [ht2_eq, Nat.cast_min, min_div_of_nonneg _ _ hSR.le]
        have hmin_sq : min (Real.sqrt 300000) (Real.sqrt (c0Of XL * vA j)) ≤
            Real.sqrt (min 300000 (c0Of XL * vA j)) := by
          rcases le_total (300000 : ℝ) (c0Of XL * vA j) with hle | hle
          · rw [min_eq_left hle]; exact min_le_left _ _
          · rw [min_eq_right hle]; exact min_le_right _ _
        apply le_trans _ hmin_sq
        apply le_min
        · exact le_trans (min_le_left _ _) sqrt300k_ge
        · apply le_trans (min_le_right _ _)
          have hfl := floor_le (sp.sqrtC0Lo * get64 sqrtJLoTbl j0) (10 * S) (Nat.mul_pos (by decide) S_pos)
          have h1 : ((sp.sqrtC0Lo * get64 sqrtJLoTbl j0 / (10 * S) : ℕ) : ℝ) / S ≤
              ((sp.sqrtC0Lo : ℝ) / S) * ((get64 sqrtJLoTbl j0 : ℝ) / S) / 10 := by
            calc
              ((sp.sqrtC0Lo * get64 sqrtJLoTbl j0 / (10 * S) : ℕ) : ℝ) / S
                ≤ (((sp.sqrtC0Lo * get64 sqrtJLoTbl j0 : ℕ) : ℝ) / ((10 * S : ℕ) : ℝ)) / S :=
                  div_le_div_of_nonneg_right hfl hSR.le
              _ = ((sp.sqrtC0Lo : ℝ) / S) * ((get64 sqrtJLoTbl j0 : ℝ) / S) / 10 := by
                  push_cast; field_simp [hSR.ne']
          have h2 : ((sp.sqrtC0Lo : ℝ) / S) * ((get64 sqrtJLoTbl j0 : ℝ) / S) / 10 ≤
              Real.sqrt (c0Of XL) * Real.sqrt (j0 : ℝ) / 10 :=
            div_le_div_of_nonneg_right
              (mul_le_mul hsp.sqrtC0_lo hj0_tbl.2.2.2.2.1 (by positivity) (Real.sqrt_nonneg _))
              (by norm_num)
          have h3 : Real.sqrt (c0Of XL) * Real.sqrt (j0 : ℝ) / 10 =
              Real.sqrt (c0Of XL * ((j0 : ℝ) / 100)) := by
            rw [Real.sqrt_mul hc0_pos.le, Real.sqrt_div (Nat.cast_nonneg j0)]
            have h100 : Real.sqrt 100 = 10 := by
              rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h100]; ring
          have h4 : Real.sqrt (c0Of XL * ((j0 : ℝ) / 100)) ≤ Real.sqrt (c0Of XL * vA j) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hva_ge hc0_pos.le)
          linarith

/-- Sum `mass_block * blockBounds` over a list of cutpoints `[j0, j1, ..., jk]`. -/
def sumCutpoints (sp : ScaleParams) : List ℕ → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | [_] => (0, 0, 0)
  | j0 :: j1 :: rest =>
    let m := get64 massPrefTbl j1 - get64 massPrefTbl j0
    let b := blockBounds sp j0 j1
    let r := sumCutpoints sp (j1 :: rest)
    (m * b.1 + r.1, m * b.2.1 + r.2.1, m * b.2.2 + r.2.2)

/-- Check that cutpoints are strictly increasing and end at `endVal`. -/
def validCutpoints : List ℕ → ℕ → Bool
  | [], _ => false
  | [x], endVal => x == endVal
  | x :: y :: rest, endVal => decide (x < y) && validCutpoints (y :: rest) endVal

theorem sumCutpoints_sound {sp : ScaleParams} {XL XH : ℝ} (hsp : ScaleValid sp XL XH) :
    ∀ (cuts : List ℕ) (start : ℕ),
      cuts.head? = some start →
      validCutpoints cuts 1000 = true →
      let s := sumCutpoints sp cuts
      (∑ j ∈ Finset.univ.filter (fun j : Fin 1000 => start ≤ j.val), mass j * branchBinBound XL XH j 0 ≤
        (s.1 : ℝ) / (S_M * S)) ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin 1000 => start ≤ j.val), mass j * branchBinBound XL XH j 1 ≤
        (s.2.1 : ℝ) / (S_M * S)) ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin 1000 => start ≤ j.val), mass j * branchBinBound XL XH j 2 ≤
        (s.2.2 : ℝ) / (S_M * S)) := by
  intro cuts
  induction cuts with
  | nil => intro start h; simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro start hhead hval
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [validCutpoints, beq_iff_eq] at hval
      subst hval
      have hemp : Finset.univ.filter (fun j : Fin 1000 => 1000 ≤ j.val) = ∅ := by
        ext j; simp
      simp [hemp, sumCutpoints]
    | cons y rest =>
      intro start hhead hval
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [validCutpoints, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hxy, hval_rest⟩ := hval
      have hih := ih y rfl hval_rest
      have hy_le : y ≤ 1000 := by
        -- From `validCutpoints (y :: rest) 1000 = true`, `y ≤ 1000`.
        clear ih hih hxy
        induction rest generalizing y with
        | nil => simp only [validCutpoints, beq_iff_eq] at hval_rest; omega
        | cons z zs ihz =>
          simp only [validCutpoints, Bool.and_eq_true, decide_eq_true_eq] at hval_rest
          have := ihz z hval_rest.2
          omega
      have hsplit : ∀ f : Fin 1000 → ℝ,
          ∑ j ∈ Finset.univ.filter (fun j : Fin 1000 => x ≤ j.val), f j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin 1000 => x ≤ j.val ∧ j.val < y), f j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin 1000 => y ≤ j.val), f j) := by
        intro f
        have hunion : Finset.univ.filter (fun j : Fin 1000 => x ≤ j.val) =
            Finset.univ.filter (fun j : Fin 1000 => x ≤ j.val ∧ j.val < y) ∪
            Finset.univ.filter (fun j : Fin 1000 => y ≤ j.val) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hunion, Finset.sum_union]
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hblock : ∀ (i : Fin 3) (bi : ℕ),
          (∀ j : Fin 1000, x ≤ j.val → j.val < y → branchBinBound XL XH j i ≤ (bi : ℝ) / S) →
          ∑ j ∈ Finset.univ.filter (fun j : Fin 1000 => x ≤ j.val ∧ j.val < y),
            mass j * branchBinBound XL XH j i ≤
          (((get64 massPrefTbl y - get64 massPrefTbl x) * bi : ℕ) : ℝ) / (S_M * S) := by
        intro i bi hbi
        have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin 1000 => x ≤ j.val ∧ j.val < y),
            mass j * branchBinBound XL XH j i ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin 1000 => x ≤ j.val ∧ j.val < y),
              mass j * ((bi : ℝ) / S) := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact mul_le_mul_of_nonneg_left (hbi j hj.1 hj.2) (mass_nonneg j)
        rw [← Finset.sum_mul] at h1
        have hm := sum_mass_Ico_le x y (le_of_lt hxy) hy_le
        have h2 := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ (bi : ℝ) / S)
        have hrew : (((get64 massPrefTbl y - get64 massPrefTbl x : ℕ) : ℝ) / S_M) * ((bi : ℝ) / S) =
            (((get64 massPrefTbl y - get64 massPrefTbl x) * bi : ℕ) : ℝ) / (S_M * S) := by
          push_cast; ring
        linarith
      simp only [sumCutpoints]
      refine ⟨?_, ?_, ?_⟩
      · rw [hsplit, Nat.cast_add, add_div]
        have hb := hblock 0 (blockBounds sp x y).1 (fun j h1 h2 => (blockBounds_sound hsp x y j h1 h2).1)
        exact add_le_add hb hih.1
      · rw [hsplit, Nat.cast_add, add_div]
        have hb := hblock 1 (blockBounds sp x y).2.1 (fun j h1 h2 => (blockBounds_sound hsp x y j h1 h2).2.1)
        exact add_le_add hb hih.2.1
      · rw [hsplit, Nat.cast_add, add_div]
        have hb := hblock 2 (blockBounds sp x y).2.2 (fun j h1 h2 => (blockBounds_sound hsp x y j h1 h2).2.2)
        exact add_le_add hb hih.2.2

/-- Full scale checker: proves `calcEnv XL XH ≤ eHi / S`. -/
def checkScale (sp : ScaleParams) (cuts : List ℕ) (eHi : ℕ) : Bool :=
  (cuts.head? == some 0) &&
  validCutpoints cuts 1000 &&
  decide (32 * (S / 1000) ≤ eHi) &&
  let s := sumCutpoints sp cuts
  decide (max s.1 (max s.2.1 s.2.2) + 2000000 ≤ eHi * S_M)

theorem checkScale_sound {sp : ScaleParams} {XL XH : ℝ} (hsp : ScaleValid sp XL XH)
    (cuts : List ℕ) (eHi : ℕ) (hchk : checkScale sp cuts eHi = true) :
    calcEnv XL XH ≤ (eHi : ℝ) / S := by
  simp only [checkScale, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hhead, hval⟩, h32⟩, hsum⟩ := hchk
  have hsc := sumCutpoints_sound hsp cuts 0 hhead hval
  have hfilt : Finset.univ.filter (fun j : Fin 1000 => 0 ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [hfilt] at hsc
  unfold calcEnv calcBranch
  apply max_le
  · set s := sumCutpoints sp cuts
    have hSM : (0 : ℝ) < S_M := by exact_mod_cast S_M_pos
    have hSR : (0 : ℝ) < S := by exact_mod_cast S_pos
    have hbr : max (max (∑ j : Fin 1000, mass j * branchBinBound XL XH j 0)
                        (∑ j : Fin 1000, mass j * branchBinBound XL XH j 1))
                   (∑ j : Fin 1000, mass j * branchBinBound XL XH j 2) ≤
        ((max s.1 (max s.2.1 s.2.2) : ℕ) : ℝ) / (S_M * S) := by
      apply max_le
      · apply max_le
        · exact le_trans hsc.1 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity))
        · exact le_trans hsc.2.1 (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity))
      · exact le_trans hsc.2.2 (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))
    have h2e18 : (2 : ℝ) / (10 : ℝ) ^ 18 = (2000000 : ℝ) / (S_M * S) := by
      unfold S_M S; norm_num
    have hcast : ((max s.1 (max s.2.1 s.2.2) : ℕ) : ℝ) + 2000000 ≤ (eHi : ℝ) * S_M := by
      have h0 : ((max s.1 (max s.2.1 s.2.2) + 2000000 : ℕ) : ℝ) ≤ ((eHi * S_M : ℕ) : ℝ) := by exact_mod_cast hsum
      rw [Nat.cast_add, Nat.cast_mul] at h0
      simpa using h0
    calc
      _ ≤ ((max s.1 (max s.2.1 s.2.2) : ℕ) : ℝ) / (S_M * S) + (2000000 : ℝ) / (S_M * S) := by
          rw [← h2e18]; linarith
      _ = (((max s.1 (max s.2.1 s.2.2) : ℕ) : ℝ) + 2000000) / (S_M * S) := by ring
      _ ≤ ((eHi : ℝ) * S_M) / (S_M * S) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (eHi : ℝ) / S := by field_simp [hSM.ne', hSR.ne']
  · have hcast : ((32 * (S / 1000) : ℕ) : ℝ) ≤ (eHi : ℝ) := by exact_mod_cast h32
    have h32eq : (32 / 1000 : ℝ) = ((32 * (S / 1000) : ℕ) : ℝ) / S := by unfold S; norm_num
    rw [h32eq]
    exact div_le_div_of_nonneg_right hcast (by positivity)

/-- Helper to construct `ScaleValid` from pure `Nat` checks. -/
theorem mkScaleValid (sp : ScaleParams) (XL XH : ℝ)
    (eXL rXLLo rXLHi xlThirdLo xlThirdHi eC0 rC0Hi : ℕ)
    (hxl_eq : XL = (sp.xlNum : ℝ) / sp.xlDen)
    (hxh_eq : XH = (sp.xhNum : ℝ) / sp.xhDen)
    (h1 : 0 < sp.xlNum) (h2 : 0 < sp.xlDen) (h3 : 0 < sp.xhNum) (h4 : 0 < sp.xhDen)
    (h5 : (sp.xlDen * 2 ^ eXL) * EXP_P ≤ expLowerNeg EXP_P rXLLo S_LN2 34 * sp.xlNum)
    (h6 : sp.logXLLo * 100 ≤ eXL * ln2Lo + rXLLo)
    (h7 : sp.xlNum * EXP_P ≤ expLowerPos EXP_P rXLHi S_LN2 34 * (sp.xlDen * 2 ^ eXL))
    (h8 : eXL * ln2Hi + rXLHi ≤ sp.logXLHi * 100)
    (h9 : 0 < sp.xlNegSixthHi)
    (h10 : sp.xlDen * S ^ 6 ≤ sp.xlNum * sp.xlNegSixthHi ^ 6)
    (h11 : xlThirdLo ^ 3 * sp.xlDen ≤ sp.xlNum * S ^ 3)
    (h12 : sp.xlNum * S ^ 3 ≤ xlThirdHi ^ 3 * sp.xlDen)
    (h13 : sp.c0Lo * (3 * c10_23_hi) ≤ xlThirdLo * S)
    (h14 : xlThirdHi * S ≤ sp.c0Hi * (3 * c10_23_lo))
    (h15 : sp.sqrtC0Lo * sp.sqrtC0Lo ≤ sp.c0Lo * S)
    (h16 : 0 < sp.c0Hi)
    (h17 : sp.c0Hi * EXP_P ≤ expLowerPos EXP_P rC0Hi S_LN2 34 * (S * 2 ^ eC0))
    (h18 : eC0 * ln2Hi + rC0Hi ≤ sp.logC0Hi * 100)
    (h19 : sp.xhNum * S ^ 3 ≤ sp.xhDen * sp.xhThirdHi ^ 3) :
    ScaleValid sp XL XH := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hxlDenR : (0 : ℝ) < sp.xlDen := by exact_mod_cast h2
  have hxhDenR : (0 : ℝ) < sp.xhDen := by exact_mod_cast h4
  have hXL_pos : 0 < XL := by rw [hxl_eq]; exact div_pos (by exact_mod_cast h1) hxlDenR
  have hXH_pos : 0 < XH := by rw [hxh_eq]; exact div_pos (by exact_mod_cast h3) hxhDenR
  have hxlThird_lo : (xlThirdLo : ℝ) / S ≤ XL ^ ((1 : ℝ) / 3) := by
    apply le_rpow_one_third (by positivity)
    rw [hxl_eq, div_pow, div_le_div_iff₀ (pow_pos hSR 3) hxlDenR]
    have hcast : ((xlThirdLo ^ 3 * sp.xlDen : ℕ) : ℝ) ≤ ((sp.xlNum * S ^ 3 : ℕ) : ℝ) := by exact_mod_cast h11
    push_cast at hcast; linarith
  have hxlThird_hi : XL ^ ((1 : ℝ) / 3) ≤ (xlThirdHi : ℝ) / S := by
    apply rpow_one_third_le hXL_pos.le (by positivity)
    rw [hxl_eq, div_pow, div_le_div_iff₀ hxlDenR (pow_pos hSR 3)]
    have hcast : ((sp.xlNum * S ^ 3 : ℕ) : ℝ) ≤ ((xlThirdHi ^ 3 * sp.xlDen : ℕ) : ℝ) := by exact_mod_cast h12
    push_cast at hcast; linarith
  have hc0_lo : (sp.c0Lo : ℝ) / S ≤ c0Of XL := by
    unfold c0Of
    have hc10 := c10_23_le
    have h1 : (sp.c0Lo : ℝ) / S ≤ ((xlThirdLo : ℝ) / S) / (3 * ((c10_23_hi : ℝ) / S)) := by
      have hc10_pos : (0 : ℝ) < (c10_23_hi : ℝ) := by unfold c10_23_hi; norm_num
      have hcast : ((sp.c0Lo * (3 * c10_23_hi) : ℕ) : ℝ) ≤ ((xlThirdLo * S : ℕ) : ℝ) := by exact_mod_cast h13
      push_cast at hcast
      rw [div_le_div_iff₀ hSR (by positivity)]
      field_simp [hSR.ne']; nlinarith
    exact le_trans h1 (div_le_div₀ (by positivity) hxlThird_lo (by positivity) (by linarith))
  have hc0_hi : c0Of XL ≤ (sp.c0Hi : ℝ) / S := by
    unfold c0Of
    have hc10 := c10_23_ge
    have hc10_pos : (0 : ℝ) < (c10_23_lo : ℝ) := by unfold c10_23_lo; norm_num
    have h1 : c0Of XL ≤ ((xlThirdHi : ℝ) / S) / (3 * ((c10_23_lo : ℝ) / S)) :=
      div_le_div₀ (by positivity) hxlThird_hi (by positivity) (by linarith)
    have h2 : ((xlThirdHi : ℝ) / S) / (3 * ((c10_23_lo : ℝ) / S)) ≤ (sp.c0Hi : ℝ) / S := by
      have hcast : ((xlThirdHi * S : ℕ) : ℝ) ≤ ((sp.c0Hi * (3 * c10_23_lo) : ℕ) : ℝ) := by exact_mod_cast h14
      push_cast at hcast
      rw [div_le_div_iff₀ (by positivity) hSR]
      field_simp [hSR.ne']; nlinarith
    exact le_trans h1 h2
  refine
    { xl_eq := hxl_eq
      xh_eq := hxh_eq
      xlNum_pos := h1
      xlDen_pos := h2
      xhNum_pos := h3
      xhDen_pos := h4
      logXL_lo := by rw [hxl_eq]; exact le_log_div_scaled sp.xlNum sp.xlDen eXL rXLLo sp.logXLLo 34 h1 h2 h5 h6
      logXL_hi := by rw [hxl_eq]; exact log_div_le_scaled sp.xlNum sp.xlDen eXL rXLHi sp.logXLHi 34 h1 h2 h7 h8
      xlNegSixth_le := by
        apply rpow_neg_one_sixth_le hXL_pos (div_pos (by exact_mod_cast h9) hSR)
        rw [hxl_eq, div_pow, div_mul_div_comm, one_le_div (by positivity)]
        have hcast : ((sp.xlDen * S ^ 6 : ℕ) : ℝ) ≤ ((sp.xlNum * sp.xlNegSixthHi ^ 6 : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at hcast; linarith
      c0_lo := hc0_lo
      c0_hi := hc0_hi
      sqrtC0_lo := by
        apply le_sqrt_of_sq (by positivity)
        apply le_trans _ hc0_lo
        rw [div_pow, div_le_div_iff₀ (pow_pos hSR 2) hSR]
        have hcast : ((sp.sqrtC0Lo * sp.sqrtC0Lo : ℕ) : ℝ) ≤ ((sp.c0Lo * S : ℕ) : ℝ) := by exact_mod_cast h15
        push_cast at hcast; nlinarith
      logC0_hi := by
        have hc0_pos : 0 < c0Of XL := by unfold c0Of; positivity
        have hlog1 : Real.log (c0Of XL) ≤ Real.log ((sp.c0Hi : ℝ) / S) := Real.log_le_log hc0_pos hc0_hi
        exact le_trans hlog1 (log_div_le_scaled sp.c0Hi S eC0 rC0Hi sp.logC0Hi 34 h16 S_pos h17 h18)
      xhThird_le := by
        apply rpow_one_third_le hXH_pos.le (by positivity)
        rw [hxh_eq, div_pow, div_le_div_iff₀ hxhDenR (pow_pos hSR 3)]
        have hcast : ((sp.xhNum * S ^ 3 : ℕ) : ℝ) ≤ ((sp.xhDen * sp.xhThirdHi ^ 3 : ℕ) : ℝ) := by exact_mod_cast h19
        push_cast at hcast; linarith }

theorem NOfNat_kEndpoints_ge (idx : Fin 18) :
    1000000000 ≤ NOfNat (kEndpoints ⟨idx.val + 1, by omega⟩) := by
  revert idx; decide

/-- Final interval assembly theorem: proves `intervalRatio idx < 962411 / 1000000`. -/
theorem intervalRatio_lt_of_bounds (idx : Fin 18)
    (e0Hi e1Hi e2Hi e3 r3 l3Hi e4 r4 l4Hi sqrtLfHi : ℕ)
    (he0 : calcEnv (NOf (kEndpoints ⟨idx.val, by omega⟩) * xScales 0)
                   (NOf (kEndpoints ⟨idx.val + 1, by omega⟩) * xScales 0) ≤ (e0Hi : ℝ) / S)
    (he1 : calcEnv (NOf (kEndpoints ⟨idx.val, by omega⟩) * xScales 1)
                   (NOf (kEndpoints ⟨idx.val + 1, by omega⟩) * xScales 1) ≤ (e1Hi : ℝ) / S)
    (he2 : calcEnv (NOf (kEndpoints ⟨idx.val, by omega⟩) * xScales 2)
                   (NOf (kEndpoints ⟨idx.val + 1, by omega⟩) * xScales 2) ≤ (e2Hi : ℝ) / S)
    (hNHpos : 0 < NOfNat (kEndpoints ⟨idx.val + 1, by omega⟩))
    (hl3_1 : NOfNat (kEndpoints ⟨idx.val + 1, by omega⟩) * EXP_P ≤
             expLowerPos EXP_P r3 S_LN2 34 * (152 * 2 ^ e3))
    (hl3_2 : e3 * ln2Hi + r3 ≤ l3Hi * 100)
    (hl4_1 : NOfNat (kEndpoints ⟨idx.val + 1, by omega⟩) * EXP_P ≤
             expLowerPos EXP_P r4 S_LN2 34 * (544 * 2 ^ e4))
    (hl4_2 : e4 * ln2Hi + r4 ≤ l4Hi * 100)
    (hf3_pos : 62 * (S / 10) ≤ l3Hi)
    (hf4_pos : 58 * (S / 10) ≤ l4Hi)
    (hsqrt : (l3Hi - 62 * (S / 10)) * (l4Hi - 58 * (S / 10)) ≤ sqrtLfHi * sqrtLfHi)
    (hfinal : 213221 * e0Hi * e1Hi * e2Hi * sqrtLfHi * 1000 < 962411 * S ^ 4) :
    intervalRatio idx < 962411 / 1000000 := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast S_pos
  set NH := NOf (kEndpoints ⟨idx.val + 1, by omega⟩)
  have h3eq : NH * (25 / 100 : ℝ) / 38 = (NOfNat (kEndpoints ⟨idx.val + 1, by omega⟩) : ℝ) / 152 := by
    unfold NH NOf; ring
  have h4eq : NH * (25 / 100 : ℝ) / 136 = (NOfNat (kEndpoints ⟨idx.val + 1, by omega⟩) : ℝ) / 544 := by
    unfold NH NOf; ring
  have hl3 : Real.log (NH * (25 / 100) / 38) ≤ (l3Hi : ℝ) / S := by
    rw [h3eq]
    exact log_div_le_scaled (NOfNat (kEndpoints ⟨idx.val + 1, by omega⟩)) 152 e3 r3 l3Hi 34
      hNHpos (by decide) hl3_1 hl3_2
  have hl4 : Real.log (NH * (25 / 100) / 136) ≤ (l4Hi : ℝ) / S := by
    rw [h4eq]
    exact log_div_le_scaled (NOfNat (kEndpoints ⟨idx.val + 1, by omega⟩)) 544 e4 r4 l4Hi 34
      hNHpos (by decide) hl4_1 hl4_2
  have hNH_ge : (1000000000 : ℝ) ≤ NH := by
    unfold NH NOf
    exact_mod_cast NOfNat_kEndpoints_ge idx
  have hf4_nn : 0 ≤ Real.log (NH * (25 / 100) / 136) + 4 / 10 - 62 / 10 := by
    have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by
      have h1 := ln2_bounds.1
      have h2 : (69 / 100 : ℝ) ≤ (ln2Lo : ℝ) / S_LN2 := by unfold ln2Lo S_LN2; norm_num
      linarith
    have hpow : ((2 : ℝ) ^ (11 : ℕ)) ≤ NH * (25 / 100) / 136 := by linarith
    have hlog : Real.log ((2 : ℝ) ^ (11 : ℕ)) ≤ Real.log (NH * (25 / 100) / 136) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlf_le : Real.sqrt (l2Factor NH) ≤ (sqrtLfHi : ℝ) / S := by
    apply sqrt_le_of_sq (by positivity)
    unfold l2Factor
    have ha : Real.log (NH * (25 / 100) / 38) + 4 / 10 - 66 / 10 ≤
        ((l3Hi - 62 * (S / 10) : ℕ) : ℝ) / S := by
      have hsub : ((l3Hi - 62 * (S / 10) : ℕ) : ℝ) = (l3Hi : ℝ) - ((62 * (S / 10) : ℕ) : ℝ) :=
        Nat.cast_sub hf3_pos
      have h62 : (62 / 10 : ℝ) = ((62 * (S / 10) : ℕ) : ℝ) / S := by unfold S; norm_num
      rw [hsub, sub_div, ← h62]; linarith
    have hb : Real.log (NH * (25 / 100) / 136) + 4 / 10 - 62 / 10 ≤
        ((l4Hi - 58 * (S / 10) : ℕ) : ℝ) / S := by
      have hsub : ((l4Hi - 58 * (S / 10) : ℕ) : ℝ) = (l4Hi : ℝ) - ((58 * (S / 10) : ℕ) : ℝ) :=
        Nat.cast_sub hf4_pos
      have h58 : (58 / 10 : ℝ) = ((58 * (S / 10) : ℕ) : ℝ) / S := by unfold S; norm_num
      rw [hsub, sub_div, ← h58]; linarith
    have hprod := mul_le_mul ha hb hf4_nn (by positivity)
    apply le_trans hprod
    rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : ((l3Hi - 62 * (S / 10) : ℕ) : ℝ) * ((l4Hi - 58 * (S / 10) : ℕ) : ℝ) ≤
        (sqrtLfHi : ℝ) * (sqrtLfHi : ℝ) := by exact_mod_cast hsqrt
    have hmul := mul_le_mul_of_nonneg_right hcast (sq_pos_of_pos hSR).le
    have hsq1 : (S : ℝ) * (S : ℝ) = (S : ℝ) ^ 2 := by ring
    have hsq2 : (sqrtLfHi : ℝ) ^ 2 = (sqrtLfHi : ℝ) * (sqrtLfHi : ℝ) := by ring
    rw [hsq1, hsq2]; exact hmul
  unfold intervalRatio
  dsimp only
  have he0_nn : 0 ≤ calcEnv (NOf (kEndpoints ⟨idx.val, by omega⟩) * xScales 0)
                            (NOf (kEndpoints ⟨idx.val + 1, by omega⟩) * xScales 0) :=
    le_trans (by norm_num) (le_max_right _ _)
  have he1_nn : 0 ≤ calcEnv (NOf (kEndpoints ⟨idx.val, by omega⟩) * xScales 1)
                            (NOf (kEndpoints ⟨idx.val + 1, by omega⟩) * xScales 1) :=
    le_trans (by norm_num) (le_max_right _ _)
  have he2_nn : 0 ≤ calcEnv (NOf (kEndpoints ⟨idx.val, by omega⟩) * xScales 2)
                            (NOf (kEndpoints ⟨idx.val + 1, by omega⟩) * xScales 2) :=
    le_trans (by norm_num) (le_max_right _ _)
  have h1 := mul_le_mul_of_nonneg_left he0 (by norm_num : (0 : ℝ) ≤ 213221 / 1000)
  have h2 := mul_le_mul h1 he1 he1_nn (by positivity)
  have h3 := mul_le_mul h2 he2 he2_nn (by positivity)
  have h4 := mul_le_mul h3 hlf_le (Real.sqrt_nonneg _) (by positivity)
  apply lt_of_le_of_lt h4
  have hcast : ((213221 * e0Hi * e1Hi * e2Hi * sqrtLfHi * 1000 : ℕ) : ℝ) <
      ((962411 * S ^ 4 : ℕ) : ℝ) := by exact_mod_cast hfinal
  push_cast at hcast
  have hrew : (213221 / 1000 : ℝ) * ((e0Hi : ℝ) / S) * ((e1Hi : ℝ) / S) * ((e2Hi : ℝ) / S) * ((sqrtLfHi : ℝ) / S) =
      (213221 * (e0Hi : ℝ) * (e1Hi : ℝ) * (e2Hi : ℝ) * (sqrtLfHi : ℝ)) / (1000 * (S : ℝ) ^ 4) := by
    ring
  rw [hrew, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

end G31
