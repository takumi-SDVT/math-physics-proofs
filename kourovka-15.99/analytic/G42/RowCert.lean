import G42.MeshTable

/-!
# G42 Certified Row & Chunk Evaluator (`epsUpperNat`, `evalMeshE`, `sumMeshE`)

Pure `Nat` kernel-reducible upper-bound evaluator for `eps(r)` and `E(r) = eps(r)^3`,
with full soundness proofs over `ℝ`, chunk summation theorem, and `eps (rMesh 0) > 0.032`.
-/

namespace G42

open Real BigOperators

/-- One AM-GM Newton upper-bound step for `sqrt(x / S)` at scale `S`. -/
def sqrtUpStep (x u : ℕ) : ℕ := cdiv (u * u + x * S) (2 * u)

theorem sqrtUpStep_pos {x u : ℕ} (hu : 0 < u) : 0 < sqrtUpStep x u := by
  unfold sqrtUpStep cdiv
  have h2 : 0 < u * u := Nat.mul_pos hu hu
  have h1 : 2 * u ≤ u * u + x * S + 2 * u - 1 := by omega
  exact Nat.div_pos h1 (by omega)

theorem sqrtUpStep_sound {r : ℝ} {x u : ℕ} (hu : 0 < u) (hr : r ≤ (x : ℝ) / S) :
    Real.sqrt r ≤ (sqrtUpStep x u : ℝ) / S := by
  apply sqrt_le_of_sq (by positivity)
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hcd := div_le_cdiv (u * u + x * S) (2 * u) (by omega)
  have hge : ((u : ℝ) ^ 2 + (x : ℝ) * S) / (2 * (u : ℝ)) ≤ (sqrtUpStep x u : ℝ) := by
    simpa [sqrtUpStep, sq] using hcd
  have h1 : (x : ℝ) / S ≤ (((u : ℝ) ^ 2 + (x : ℝ) * S) / (2 * (u : ℝ)) / S) ^ 2 := by
    have hdiff : (((u : ℝ) ^ 2 + (x : ℝ) * S) / (2 * (u : ℝ)) / S) ^ 2 - (x : ℝ) / S =
        (((u : ℝ) ^ 2 - (x : ℝ) * S) / (2 * (u : ℝ) * S)) ^ 2 := by
      field_simp [hS.ne', huR.ne']
      ring
    linarith [sq_nonneg (((u : ℝ) ^ 2 - (x : ℝ) * S) / (2 * (u : ℝ) * S))]
  have h2 : (((u : ℝ) ^ 2 + (x : ℝ) * S) / (2 * (u : ℝ)) / S) ^ 2 ≤
      ((sqrtUpStep x u : ℝ) / S) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right hge hS.le
  linarith

/-- 5-step Newton upper bound for `sqrt(x / S)` starting from `u0 = 3 * S`. -/
def sqrtUp5 (x : ℕ) : ℕ :=
  let u1 := sqrtUpStep x (3 * S)
  let u2 := sqrtUpStep x u1
  let u3 := sqrtUpStep x u2
  let u4 := sqrtUpStep x u3
  sqrtUpStep x u4

theorem sqrtUp5_sound {r : ℝ} {x : ℕ} (hr : r ≤ (x : ℝ) / S) :
    Real.sqrt r ≤ (sqrtUp5 x : ℝ) / S := by
  unfold sqrtUp5
  have h0 : 0 < 3 * S := Nat.mul_pos (by decide) S_pos
  have h1 := sqrtUpStep_pos (x := x) h0
  have h2 := sqrtUpStep_pos (x := x) h1
  have h3 := sqrtUpStep_pos (x := x) h2
  have h4 := sqrtUpStep_pos (x := x) h3
  exact sqrtUpStep_sound h4 hr

/-- Upper bound on `Z(t)` at scale `S` given bounds on `log(t/2)`. -/
def zUpperNat (logHalfLo logHalfHi : ℕ) : ℕ :=
  let yLo := logLowerNat logHalfLo
  let yHi := logUpperNat logHalfHi
  cdiv (1782 * yHi) 1000 + cdiv (2507 * S * S) (1000 * yLo)

theorem zUpperNat_sound {t : ℝ} {logHalfLo logHalfHi : ℕ}
    (hlo1 : S ≤ logHalfLo) (hhi1 : logHalfLo < 128 * S)
    (hlo2 : S ≤ logHalfHi) (hhi2 : logHalfHi < 128 * S)
    (hypos : 0 < logLowerNat logHalfLo)
    (hl : (logHalfLo : ℝ) / S ≤ Real.log (t / 2))
    (hu : Real.log (t / 2) ≤ (logHalfHi : ℝ) / S) :
    Z t ≤ (zUpperNat logHalfLo logHalfHi : ℝ) / S ∧ 0 < Z t := by
  unfold Z zUpperNat
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hltpos : 0 < Real.log (t / 2) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast lt_of_lt_of_le S_pos hlo1) hS) hl
  have hyLo : (logLowerNat logHalfLo : ℝ) / S ≤ Real.log (Real.log (t / 2)) :=
    logLowerNat_sound hlo1 hhi1 hl
  have hyHi : Real.log (Real.log (t / 2)) ≤ (logUpperNat logHalfHi : ℝ) / S :=
    logUpperNat_sound hltpos hlo2 hhi2 hu
  have hyLoPos : (0 : ℝ) < (logLowerNat logHalfLo : ℝ) / S :=
    div_pos (by exact_mod_cast hypos) hS
  have hyPos : 0 < Real.log (Real.log (t / 2)) := lt_of_lt_of_le hyLoPos hyLo
  constructor
  · have h1 : (1782 / 1000 : ℝ) * Real.log (Real.log (t / 2)) ≤
        (cdiv (1782 * logUpperNat logHalfHi) 1000 : ℝ) / S := by
      have hcd := div_le_cdiv (1782 * logUpperNat logHalfHi) 1000 (by decide)
      calc
        (1782 / 1000 : ℝ) * Real.log (Real.log (t / 2))
          ≤ (1782 / 1000 : ℝ) * ((logUpperNat logHalfHi : ℝ) / S) := by linarith
        _ = ((1782 * logUpperNat logHalfHi : ℕ) : ℝ) / 1000 / S := by push_cast; ring
        _ ≤ (cdiv (1782 * logUpperNat logHalfHi) 1000 : ℝ) / S :=
            div_le_div_of_nonneg_right hcd hS.le
    have h2 : (2507 / 1000 : ℝ) / Real.log (Real.log (t / 2)) ≤
        (cdiv (2507 * S * S) (1000 * logLowerNat logHalfLo) : ℝ) / S := by
      have hcd := div_le_cdiv (2507 * S * S) (1000 * logLowerNat logHalfLo) (by omega)
      have hinv : (2507 / 1000 : ℝ) / Real.log (Real.log (t / 2)) ≤
          (2507 / 1000 : ℝ) / ((logLowerNat logHalfLo : ℝ) / S) :=
        div_le_div_of_nonneg_left (by norm_num) hyLoPos hyLo
      have halg : (2507 / 1000 : ℝ) / ((logLowerNat logHalfLo : ℝ) / S) =
          (((2507 * S * S : ℕ) : ℝ) / ((1000 * logLowerNat logHalfLo : ℕ) : ℝ)) / S := by
        have hyR : (0 : ℝ) < logLowerNat logHalfLo := by exact_mod_cast hypos
        push_cast; field_simp [hS.ne', hyR.ne']
      calc
        (2507 / 1000 : ℝ) / Real.log (Real.log (t / 2))
          ≤ (((2507 * S * S : ℕ) : ℝ) / ((1000 * logLowerNat logHalfLo : ℕ) : ℝ)) / S := by
            linarith
        _ ≤ (cdiv (2507 * S * S) (1000 * logLowerNat logHalfLo) : ℝ) / S :=
            div_le_div_of_nonneg_right hcd hS.le
    push_cast
    rw [add_div]
    linarith
  · positivity

/-- Upper bound on `Ru(t)` at scale `S` given upper bound on `log(4*t)`. -/
def ruArgNat (log4tHi : ℕ) : ℕ := S + cdiv (log4tHi * S) (2 * dfloorLo)
def ruUpperNat (log4tHi : ℕ) : ℕ :=
  cdiv (27125 * logUpperNat (ruArgNat log4tHi)) 100000 + 41415 * 10 ^ 7

theorem ruUpperNat_sound {t : ℝ} {log4tHi : ℕ}
    (ht : 1 ≤ 4 * t)
    (harg_hi : ruArgNat log4tHi < 128 * S)
    (h4t : Real.log (4 * t) ≤ (log4tHi : ℝ) / S) :
    Ru t ≤ (ruUpperNat log4tHi : ℝ) / S ∧ 0 ≤ Ru t := by
  unfold Ru ruUpperNat
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hdf_pos : (0 : ℝ) < (dfloorLo : ℝ) / S := by unfold dfloorLo S; positivity
  have hdf := dfloor_ge
  have hl4_nn : 0 ≤ Real.log (4 * t) := Real.log_nonneg ht
  have hfrac_nn : 0 ≤ Real.log (4 * t) / (2 * Real.log (27 / (2004 / 1000))) :=
    div_nonneg hl4_nn (by linarith)
  have harg_le : 1 + Real.log (4 * t) / (2 * Real.log (27 / (2004 / 1000))) ≤
      (ruArgNat log4tHi : ℝ) / S := by
    unfold ruArgNat
    have h1 : Real.log (4 * t) / (2 * Real.log (27 / (2004 / 1000))) ≤
        ((log4tHi : ℝ) / S) / (2 * ((dfloorLo : ℝ) / S)) :=
      div_le_div₀ (by positivity) h4t (by positivity) (by linarith)
    have hcd := div_le_cdiv (log4tHi * S) (2 * dfloorLo) (by unfold dfloorLo; decide)
    have halg : ((log4tHi : ℝ) / S) / (2 * ((dfloorLo : ℝ) / S)) =
        (((log4tHi * S : ℕ) : ℝ) / ((2 * dfloorLo : ℕ) : ℝ)) / S := by
      have hdfR : (0 : ℝ) < dfloorLo := by unfold dfloorLo; norm_num
      push_cast; field_simp [hS.ne', hdfR.ne']
    push_cast
    rw [add_div, div_self hS.ne']
    have h2 : (((log4tHi * S : ℕ) : ℝ) / ((2 * dfloorLo : ℕ) : ℝ)) / S ≤
        (cdiv (log4tHi * S) (2 * dfloorLo) : ℝ) / S :=
      div_le_div_of_nonneg_right hcd hS.le
    linarith
  have harg_lo : S ≤ ruArgNat log4tHi := Nat.le_add_right S _
  have hlog_le : Real.log (1 + Real.log (4 * t) / (2 * Real.log (27 / (2004 / 1000)))) ≤
      (logUpperNat (ruArgNat log4tHi) : ℝ) / S :=
    logUpperNat_sound (by linarith) harg_lo harg_hi harg_le
  constructor
  · have hcd := div_le_cdiv (27125 * logUpperNat (ruArgNat log4tHi)) 100000 (by decide)
    have h1 : (27125 / 100000 : ℝ) *
        Real.log (1 + Real.log (4 * t) / (2 * Real.log (27 / (2004 / 1000)))) ≤
        (cdiv (27125 * logUpperNat (ruArgNat log4tHi)) 100000 : ℝ) / S := by
      calc
        (27125 / 100000 : ℝ) *
            Real.log (1 + Real.log (4 * t) / (2 * Real.log (27 / (2004 / 1000))))
          ≤ (27125 / 100000 : ℝ) * ((logUpperNat (ruArgNat log4tHi) : ℝ) / S) := by linarith
        _ = ((27125 * logUpperNat (ruArgNat log4tHi) : ℕ) : ℝ) / 100000 / S := by push_cast; ring
        _ ≤ (cdiv (27125 * logUpperNat (ruArgNat log4tHi)) 100000 : ℝ) / S :=
            div_le_div_of_nonneg_right hcd hS.le
    have h2 : (41415 / 100000 : ℝ) = ((41415 * 10 ^ 7 : ℕ) : ℝ) / S := by unfold S; norm_num
    push_cast
    rw [add_div]
    linarith
  · have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.log (4 * t) / (2 * Real.log (27 / (2004 / 1000))) by linarith)
    linarith

/-- Upper bound on `cap(r)` at scale `S` given upper bounds on `log(40*min(r,R0))` and `log(10*min(r,R0))`. -/
def capArgNat (log40tHi log10tHi : ℕ) : ℕ :=
  S + cdiv (log40tHi * S) (2 * (capBaseLo - log10tHi))

def capUpperNat (log40tHi log10tHi : ℕ) : ℕ :=
  cdiv (27125 * logUpperNat (capArgNat log40tHi log10tHi)) 100000 + 41515 * 10 ^ 7

theorem capUpperNat_sound {r : ℝ} {log40tHi log10tHi : ℕ}
    (ht : 1 ≤ 4 * (10 * min r R0))
    (hden : log10tHi < capBaseLo)
    (harg_hi : capArgNat log40tHi log10tHi < 128 * S)
    (h40 : Real.log (4 * (10 * min r R0)) ≤ (log40tHi : ℝ) / S)
    (h10 : Real.log (10 * min r R0) ≤ (log10tHi : ℝ) / S) :
    cap r ≤ (capUpperNat log40tHi log10tHi : ℝ) / S ∧ 0 ≤ cap r := by
  unfold cap capUpperNat
  dsimp only
  set t := 10 * min r R0
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have htpos : 0 < t := by linarith
  have hVX0 : 0 < V * X0 := by unfold V X0 N0 N0Nat; norm_num
  have hnum : 0 < 9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000) := by
    have := Real.rpow_pos_of_pos hVX0 ((1 : ℝ) / 3); positivity
  have hsplit : 9 * (V * X0) ^ ((1 : ℝ) / 3) / ((2004 / 1000 : ℝ) * t) =
      (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) / t := by ring
  rw [hsplit, Real.log_div hnum.ne' htpos.ne']
  have hd_ge : ((capBaseLo - log10tHi : ℕ) : ℝ) / S ≤
      Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log t := by
    rw [Nat.cast_sub (le_of_lt hden), sub_div]
    linarith [capBase_le, h10]
  have hd_pos : 0 < ((capBaseLo - log10tHi : ℕ) : ℝ) / S :=
    div_pos (by exact_mod_cast Nat.sub_pos_of_lt hden) hS
  have hl4_nn : 0 ≤ Real.log (4 * t) := Real.log_nonneg ht
  have hfrac_nn : 0 ≤ Real.log (4 * t) /
      (2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log t)) :=
    div_nonneg hl4_nn (by linarith)
  have harg_le : 1 + Real.log (4 * t) /
      (2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log t)) ≤
      (capArgNat log40tHi log10tHi : ℝ) / S := by
    unfold capArgNat
    have h1 : Real.log (4 * t) /
        (2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log t)) ≤
        ((log40tHi : ℝ) / S) / (2 * (((capBaseLo - log10tHi : ℕ) : ℝ) / S)) :=
      div_le_div₀ (by positivity) h40 (by positivity) (by linarith)
    have hcd := div_le_cdiv (log40tHi * S) (2 * (capBaseLo - log10tHi)) (by omega)
    have halg : ((log40tHi : ℝ) / S) / (2 * (((capBaseLo - log10tHi : ℕ) : ℝ) / S)) =
        (((log40tHi * S : ℕ) : ℝ) / ((2 * (capBaseLo - log10tHi) : ℕ) : ℝ)) / S := by
      have hdR : (0 : ℝ) < (capBaseLo - log10tHi : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hden
      push_cast; field_simp [hS.ne', hdR.ne']
    push_cast
    rw [add_div, div_self hS.ne']
    have h2 : (((log40tHi * S : ℕ) : ℝ) / ((2 * (capBaseLo - log10tHi) : ℕ) : ℝ)) / S ≤
        (cdiv (log40tHi * S) (2 * (capBaseLo - log10tHi)) : ℝ) / S :=
      div_le_div_of_nonneg_right hcd hS.le
    linarith
  have harg_lo : S ≤ capArgNat log40tHi log10tHi := Nat.le_add_right S _
  have hlog_le : Real.log (1 + Real.log (4 * t) /
      (2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log t))) ≤
      (logUpperNat (capArgNat log40tHi log10tHi) : ℝ) / S :=
    logUpperNat_sound (by linarith) harg_lo harg_hi harg_le
  constructor
  · have hcd := div_le_cdiv (27125 * logUpperNat (capArgNat log40tHi log10tHi)) 100000 (by decide)
    have h1 : (27125 / 100000 : ℝ) *
        Real.log (1 + Real.log (4 * t) /
          (2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log t))) ≤
        (cdiv (27125 * logUpperNat (capArgNat log40tHi log10tHi)) 100000 : ℝ) / S := by
      calc
        (27125 / 100000 : ℝ) *
            Real.log (1 + Real.log (4 * t) /
              (2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log t)))
          ≤ (27125 / 100000 : ℝ) * ((logUpperNat (capArgNat log40tHi log10tHi) : ℝ) / S) := by linarith
        _ = ((27125 * logUpperNat (capArgNat log40tHi log10tHi) : ℕ) : ℝ) / 100000 / S := by
            push_cast; ring
        _ ≤ (cdiv (27125 * logUpperNat (capArgNat log40tHi log10tHi)) 100000 : ℝ) / S :=
            div_le_div_of_nonneg_right hcd hS.le
    have h2 : (41415 / 100000 : ℝ) + (1 / 1000 : ℝ) = ((41515 * 10 ^ 7 : ℕ) : ℝ) / S := by
      unfold S; norm_num
    push_cast
    rw [add_div]
    linarith
  · have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.log (4 * t) /
        (2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log t)) by linarith)
    linarith

/-- Upper bound on `A(t, R)` at scale `S`. -/
def aUpperNat (logtHi RHi ZHi : ℕ) : ℕ :=
  cdiv ((cdiv (RHi * logtHi) S + 8764 * 10 ^ 8) * sqrtUp5 ZHi) S + 2526 * 10 ^ 9

theorem aUpperNat_sound {t R : ℝ} {logtHi RHi ZHi : ℕ}
    (ht : 1 ≤ t) (hRnn : 0 ≤ R) (hR : R ≤ (RHi : ℝ) / S)
    (hlog : Real.log t ≤ (logtHi : ℝ) / S) (hZ : Z t ≤ (ZHi : ℝ) / S) :
    A t R ≤ (aUpperNat logtHi RHi ZHi : ℝ) / S ∧ 0 ≤ A t R := by
  unfold A aUpperNat
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hlt_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have hsqZ : Real.sqrt (Z t) ≤ (sqrtUp5 ZHi : ℝ) / S := sqrtUp5_sound hZ
  have h1 : R * Real.log t ≤ (cdiv (RHi * logtHi) S : ℝ) / S := by
    have hcd := div_le_cdiv (RHi * logtHi) S S_pos
    have hm : R * Real.log t ≤ ((RHi : ℝ) / S) * ((logtHi : ℝ) / S) :=
      mul_le_mul hR hlog hlt_nn (by positivity)
    calc
      R * Real.log t ≤ ((RHi * logtHi : ℕ) : ℝ) / S / S := by
        push_cast; linarith [show (RHi : ℝ) / S * ((logtHi : ℝ) / S) = (RHi : ℝ) * (logtHi : ℝ) / S / S by ring]
      _ ≤ (cdiv (RHi * logtHi) S : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
  have h8764 : (8764 / 10000 : ℝ) = ((8764 * 10 ^ 8 : ℕ) : ℝ) / S := by unfold S; norm_num
  have h2526 : (2526 / 1000 : ℝ) = ((2526 * 10 ^ 9 : ℕ) : ℝ) / S := by unfold S; norm_num
  constructor
  · have hlin : R * Real.log t + 8764 / 10000 ≤
        ((cdiv (RHi * logtHi) S + 8764 * 10 ^ 8 : ℕ) : ℝ) / S := by
      push_cast; rw [add_div]; linarith
    have hm2 : (R * Real.log t + 8764 / 10000) * Real.sqrt (Z t) ≤
        (((cdiv (RHi * logtHi) S + 8764 * 10 ^ 8 : ℕ) : ℝ) / S) * ((sqrtUp5 ZHi : ℝ) / S) :=
      mul_le_mul hlin hsqZ (Real.sqrt_nonneg _) (by positivity)
    have hcd2 := div_le_cdiv ((cdiv (RHi * logtHi) S + 8764 * 10 ^ 8) * sqrtUp5 ZHi) S S_pos
    have h3 : (R * Real.log t + 8764 / 10000) * Real.sqrt (Z t) ≤
        (cdiv ((cdiv (RHi * logtHi) S + 8764 * 10 ^ 8) * sqrtUp5 ZHi) S : ℝ) / S := by
      calc
        (R * Real.log t + 8764 / 10000) * Real.sqrt (Z t)
          ≤ (((cdiv (RHi * logtHi) S + 8764 * 10 ^ 8) * sqrtUp5 ZHi : ℕ) : ℝ) / S / S := by
            push_cast at hm2 ⊢
            linarith [show ((cdiv (RHi * logtHi) S : ℝ) + 8764 * 10 ^ 8) / S * ((sqrtUp5 ZHi : ℝ) / S) =
              ((cdiv (RHi * logtHi) S : ℝ) + 8764 * 10 ^ 8) * (sqrtUp5 ZHi : ℝ) / S / S by ring]
        _ ≤ (cdiv ((cdiv (RHi * logtHi) S + 8764 * 10 ^ 8) * sqrtUp5 ZHi) S : ℝ) / S :=
            div_le_div_of_nonneg_right hcd2 hS.le
    push_cast; rw [add_div]; linarith
  · have := Real.sqrt_nonneg (Z t)
    have : 0 ≤ R * Real.log t + 8764 / 10000 := by positivity
    positivity

/-- Upper bound on `B(t)` at scale `S`. -/
def bUpperNat (logtHi ZHi : ℕ) : ℕ :=
  2 * (cdiv (ZHi * (cdiv (325 * logtHi) 100 + 782 * 10 ^ 10)) S +
    cdiv (1366 * logtHi) 100 + 3755 * 10 ^ 10)

theorem bUpperNat_sound {t : ℝ} {logtHi ZHi : ℕ}
    (ht : 1 ≤ t) (hZpos : 0 < Z t) (hZ : Z t ≤ (ZHi : ℝ) / S)
    (hlog : Real.log t ≤ (logtHi : ℝ) / S) :
    B t ≤ (bUpperNat logtHi ZHi : ℝ) / S ∧ 0 ≤ B t := by
  unfold B bUpperNat
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hlt_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have h325 : (325 / 100 : ℝ) * Real.log t ≤ (cdiv (325 * logtHi) 100 : ℝ) / S := by
    have hcd := div_le_cdiv (325 * logtHi) 100 (by decide)
    calc
      (325 / 100 : ℝ) * Real.log t ≤ (325 / 100 : ℝ) * ((logtHi : ℝ) / S) := by linarith
      _ = ((325 * logtHi : ℕ) : ℝ) / 100 / S := by push_cast; ring
      _ ≤ (cdiv (325 * logtHi) 100 : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
  have h782 : (782 / 100 : ℝ) = ((782 * 10 ^ 10 : ℕ) : ℝ) / S := by unfold S; norm_num
  have h1366 : (1366 / 100 : ℝ) * Real.log t ≤ (cdiv (1366 * logtHi) 100 : ℝ) / S := by
    have hcd := div_le_cdiv (1366 * logtHi) 100 (by decide)
    calc
      (1366 / 100 : ℝ) * Real.log t ≤ (1366 / 100 : ℝ) * ((logtHi : ℝ) / S) := by linarith
      _ = ((1366 * logtHi : ℕ) : ℝ) / 100 / S := by push_cast; ring
      _ ≤ (cdiv (1366 * logtHi) 100 : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
  have h3755 : (3755 / 100 : ℝ) = ((3755 * 10 ^ 10 : ℕ) : ℝ) / S := by unfold S; norm_num
  constructor
  · have hlin : (325 / 100 : ℝ) * Real.log t + 782 / 100 ≤
        ((cdiv (325 * logtHi) 100 + 782 * 10 ^ 10 : ℕ) : ℝ) / S := by
      push_cast; rw [add_div]; linarith
    have hm : Z t * ((325 / 100 : ℝ) * Real.log t + 782 / 100) ≤
        ((ZHi : ℝ) / S) * (((cdiv (325 * logtHi) 100 + 782 * 10 ^ 10 : ℕ) : ℝ) / S) :=
      mul_le_mul hZ hlin (by positivity) (by positivity)
    have hcd := div_le_cdiv (ZHi * (cdiv (325 * logtHi) 100 + 782 * 10 ^ 10)) S S_pos
    have hprod : Z t * ((325 / 100 : ℝ) * Real.log t + 782 / 100) ≤
        (cdiv (ZHi * (cdiv (325 * logtHi) 100 + 782 * 10 ^ 10)) S : ℝ) / S := by
      calc
        Z t * ((325 / 100 : ℝ) * Real.log t + 782 / 100)
          ≤ ((ZHi * (cdiv (325 * logtHi) 100 + 782 * 10 ^ 10) : ℕ) : ℝ) / S / S := by
            push_cast at hm ⊢
            linarith [show (ZHi : ℝ) / S * (((cdiv (325 * logtHi) 100 : ℝ) + 782 * 10 ^ 10) / S) =
              (ZHi : ℝ) * ((cdiv (325 * logtHi) 100 : ℝ) + 782 * 10 ^ 10) / S / S by ring]
        _ ≤ (cdiv (ZHi * (cdiv (325 * logtHi) 100 + 782 * 10 ^ 10)) S : ℝ) / S :=
            div_le_div_of_nonneg_right hcd hS.le
    push_cast
    rw [mul_div_assoc, add_div, add_div]
    linarith
  · positivity

/-- Input record for certifying `eps(r)` at an arbitrary point `r`. -/
structure EpsInput where
  rLo : ℕ
  sqrtRLo : ℕ
  logRHi : ℕ
  logRHalfLo : ℕ
  logRHalfHi : ℕ
  log4RHi : ℕ
  log10RHi : ℕ
  log5RLo : ℕ
  log5RHi : ℕ
  log40RHi : ℕ
  belowR0 : Bool

/-- Side-condition checker for `EpsInput` (all pure `Nat`, kernel-reducible). -/
def epsInputOk (inp : EpsInput) : Bool :=
  let capLog40 := if inp.belowR0 then inp.log40RHi else log40R0Hi
  let capLog10 := if inp.belowR0 then inp.log10RHi else log10R0Hi
  decide (0 < inp.rLo ∧ 0 < inp.sqrtRLo ∧
    S ≤ inp.logRHalfLo ∧ inp.logRHalfLo < 128 * S ∧
    S ≤ inp.logRHalfHi ∧ inp.logRHalfHi < 128 * S ∧
    0 < logLowerNat inp.logRHalfLo ∧
    S ≤ inp.log5RLo ∧ inp.log5RLo < 128 * S ∧
    S ≤ inp.log5RHi ∧ inp.log5RHi < 128 * S ∧
    0 < logLowerNat inp.log5RLo ∧
    ruArgNat inp.log4RHi < 128 * S ∧
    ruArgNat inp.log40RHi < 128 * S ∧
    capLog10 < capBaseLo ∧
    capArgNat capLog40 capLog10 < 128 * S)

/-- Computable sound upper bound on `S * eps(r)`. -/
def epsUpperNat (inp : EpsInput) : ℕ :=
  let Z1Hi := zUpperNat inp.logRHalfLo inp.logRHalfHi
  let Z2Hi := zUpperNat inp.log5RLo inp.log5RHi
  let capLog40 := if inp.belowR0 then inp.log40RHi else log40R0Hi
  let capLog10 := if inp.belowR0 then inp.log10RHi else log10R0Hi
  let capHi := capUpperNat capLog40 capLog10
  let ru1Hi := ruUpperNat inp.log4RHi
  let ru2Hi := ruUpperNat inp.log40RHi
  let A1Hi := aUpperNat inp.logRHi capHi Z1Hi
  let A2rawHi := aUpperNat inp.log10RHi ru2Hi Z2Hi
  let A2Hi := cdiv (A2rawHi * S) sqrt10Lo
  let aHi := max A1Hi A2Hi
  let AruHi := aUpperNat inp.logRHi ru1Hi Z1Hi
  let B1Hi := bUpperNat inp.logRHi Z1Hi
  let B2Hi := cdiv (bUpperNat inp.log10RHi Z2Hi) 10
  let bHi := max B1Hi B2Hi
  let t1 := cdiv (1054 * aHi * S) (1000 * inp.sqrtRLo)
  let t2 := cdiv (1134 * bHi * S_R) (1000 * inp.rLo)
  let t3 := if inp.belowR0 then cdiv (H0Hi * S) R0Lo else cdiv (H0Hi * S_R) inp.rLo
  let t4 := cdiv (mhalfHi * AruHi) inp.sqrtRLo
  let t5 := cdiv (moneHi * B1Hi * S_R) (S * inp.rLo)
  let t6 := cdiv (smallHHi * S_R) inp.rLo
  let t7 := cdiv (smallCubHi * S_R ^ 3) (inp.rLo ^ 3)
  let t8 := cdiv S_R inp.rLo
  t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8

/-- Soundness of `epsUpperNat` for any `r ≥ 1` satisfying the input bounds. -/
theorem epsUpperNat_sound {r : ℝ} {inp : EpsInput}
    (hr1 : 1 ≤ r)
    (hok : epsInputOk inp = true)
    (hrLo : (inp.rLo : ℝ) / S_R ≤ r)
    (hsqrt : (inp.sqrtRLo : ℝ) / S ≤ Real.sqrt r)
    (hlogR : Real.log r ≤ (inp.logRHi : ℝ) / S)
    (hlogHalfL : (inp.logRHalfLo : ℝ) / S ≤ Real.log (r / 2))
    (hlogHalfU : Real.log (r / 2) ≤ (inp.logRHalfHi : ℝ) / S)
    (hlog4 : Real.log (4 * r) ≤ (inp.log4RHi : ℝ) / S)
    (hlog10 : Real.log (10 * r) ≤ (inp.log10RHi : ℝ) / S)
    (hlog5L : (inp.log5RLo : ℝ) / S ≤ Real.log (5 * r))
    (hlog5U : Real.log (5 * r) ≤ (inp.log5RHi : ℝ) / S)
    (hlog40 : Real.log (40 * r) ≤ (inp.log40RHi : ℝ) / S)
    (hside : if inp.belowR0 then r ≤ R0 else R0 ≤ r) :
    eps r ≤ (epsUpperNat inp : ℝ) / S ∧ 0 ≤ eps r := by
  have hc := of_decide_eq_true hok
  rcases hc with ⟨hrLo_pos, hsqrt_pos, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hSR : (0 : ℝ) < S_R := by exact_mod_cast S_R_pos
  have hrpos : 0 < r := by linarith
  have hsqpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  have hrLoR : (0 : ℝ) < inp.rLo := by exact_mod_cast hrLo_pos
  have hsqrtR : (0 : ℝ) < inp.sqrtRLo := by exact_mod_cast hsqrt_pos
  have hZ1 := zUpperNat_sound h1 h2 h3 h4 h5 hlogHalfL hlogHalfU
  have hZ2 : Z (10 * r) ≤ (zUpperNat inp.log5RLo inp.log5RHi : ℝ) / S ∧ 0 < Z (10 * r) := by
    have h5eq : 10 * r / 2 = 5 * r := by ring
    exact zUpperNat_sound h6 h7 h8 h9 h10 (by rwa [h5eq]) (by rwa [h5eq])
  have hRu1 := ruUpperNat_sound (t := r) (by linarith) h11 hlog4
  have hRu2 : Ru (10 * r) ≤ (ruUpperNat inp.log40RHi : ℝ) / S ∧ 0 ≤ Ru (10 * r) :=
    ruUpperNat_sound (t := 10 * r) (by linarith) h12
      (by have h40 : 4 * (10 * r) = 40 * r := by { ring }; rw [h40]; exact hlog40)
  have hCap : cap r ≤
      (capUpperNat (if inp.belowR0 then inp.log40RHi else log40R0Hi)
        (if inp.belowR0 then inp.log10RHi else log10R0Hi) : ℝ) / S ∧ 0 ≤ cap r := by
    cases hbr : inp.belowR0
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at h13 h14 hside ⊢
      have hmin : min r R0 = R0 := min_eq_right hside
      refine capUpperNat_sound ?_ h13 h14 ?_ ?_
      · rw [hmin]; have := R0_bounds.1; unfold R0Lo S at this; linarith
      · rw [hmin]; have : 4 * (10 * R0) = 40 * R0 := by ring
        rw [this]; exact log40R0_bounds.2
      · rw [hmin]; exact log10R0_bounds.2
    · simp only [hbr, ↓reduceIte] at h13 h14 hside ⊢
      have hmin : min r R0 = r := min_eq_left hside
      refine capUpperNat_sound ?_ h13 h14 ?_ ?_
      · rw [hmin]; linarith
      · rw [hmin]; have : 4 * (10 * r) = 40 * r := by ring
        rw [this]; exact hlog40
      · rw [hmin]; exact hlog10
  have hA1 := aUpperNat_sound hr1 hCap.2 hCap.1 hlogR hZ1.1
  have hA2raw := aUpperNat_sound (t := 10 * r) (by linarith) hRu2.2 hRu2.1 hlog10 hZ2.1
  have hA2 : A (10 * r) (Ru (10 * r)) / Real.sqrt 10 ≤
      (cdiv (aUpperNat inp.log10RHi (ruUpperNat inp.log40RHi)
        (zUpperNat inp.log5RLo inp.log5RHi) * S) sqrt10Lo : ℝ) / S := by
    have hsq10pos : (0 : ℝ) < (sqrt10Lo : ℝ) / S := by unfold sqrt10Lo S; positivity
    have hdiv : A (10 * r) (Ru (10 * r)) / Real.sqrt 10 ≤
        ((aUpperNat inp.log10RHi (ruUpperNat inp.log40RHi)
          (zUpperNat inp.log5RLo inp.log5RHi) : ℝ) / S) / ((sqrt10Lo : ℝ) / S) :=
      div_le_div₀ (by positivity) hA2raw.1 hsq10pos sqrt10_ge
    have hcd := div_le_cdiv
      (aUpperNat inp.log10RHi (ruUpperNat inp.log40RHi) (zUpperNat inp.log5RLo inp.log5RHi) * S)
      sqrt10Lo (by unfold sqrt10Lo; decide)
    have halg : ((aUpperNat inp.log10RHi (ruUpperNat inp.log40RHi)
          (zUpperNat inp.log5RLo inp.log5RHi) : ℝ) / S) / ((sqrt10Lo : ℝ) / S) =
        (((aUpperNat inp.log10RHi (ruUpperNat inp.log40RHi)
          (zUpperNat inp.log5RLo inp.log5RHi) * S : ℕ) : ℝ) / (sqrt10Lo : ℝ)) / S := by
      have h10R : (0 : ℝ) < sqrt10Lo := by unfold sqrt10Lo; norm_num
      push_cast; field_simp [hS.ne', h10R.ne']
    calc
      A (10 * r) (Ru (10 * r)) / Real.sqrt 10
        ≤ (((aUpperNat inp.log10RHi (ruUpperNat inp.log40RHi)
            (zUpperNat inp.log5RLo inp.log5RHi) * S : ℕ) : ℝ) / (sqrt10Lo : ℝ)) / S := by linarith
      _ ≤ (cdiv (aUpperNat inp.log10RHi (ruUpperNat inp.log40RHi)
            (zUpperNat inp.log5RLo inp.log5RHi) * S) sqrt10Lo : ℝ) / S :=
          div_le_div_of_nonneg_right hcd hS.le
  have hAru := aUpperNat_sound hr1 hRu1.2 hRu1.1 hlogR hZ1.1
  have hB1 := bUpperNat_sound hr1 hZ1.2 hZ1.1 hlogR
  have hB2raw := bUpperNat_sound (t := 10 * r) (by linarith) hZ2.2 hZ2.1 hlog10
  have hB2 : B (10 * r) / 10 ≤
      (cdiv (bUpperNat inp.log10RHi (zUpperNat inp.log5RLo inp.log5RHi)) 10 : ℝ) / S := by
    have hcd := div_le_cdiv (bUpperNat inp.log10RHi (zUpperNat inp.log5RLo inp.log5RHi)) 10 (by decide)
    calc
      B (10 * r) / 10 ≤ ((bUpperNat inp.log10RHi (zUpperNat inp.log5RLo inp.log5RHi) : ℝ) / S) / 10 := by
        linarith [hB2raw.1]
      _ = ((bUpperNat inp.log10RHi (zUpperNat inp.log5RLo inp.log5RHi) : ℝ) / 10) / S := by ring
      _ ≤ (cdiv (bUpperNat inp.log10RHi (zUpperNat inp.log5RLo inp.log5RHi)) 10 : ℝ) / S :=
          div_le_div_of_nonneg_right hcd hS.le
  -- Combine into max a and max b
  set Z1Hi := zUpperNat inp.logRHalfLo inp.logRHalfHi
  set Z2Hi := zUpperNat inp.log5RLo inp.log5RHi
  set capHi := capUpperNat (if inp.belowR0 then inp.log40RHi else log40R0Hi)
    (if inp.belowR0 then inp.log10RHi else log10R0Hi)
  set ru1Hi := ruUpperNat inp.log4RHi
  set ru2Hi := ruUpperNat inp.log40RHi
  set A1Hi := aUpperNat inp.logRHi capHi Z1Hi
  set A2Hi := cdiv (aUpperNat inp.log10RHi ru2Hi Z2Hi * S) sqrt10Lo
  set aHi := max A1Hi A2Hi
  set AruHi := aUpperNat inp.logRHi ru1Hi Z1Hi
  set B1Hi := bUpperNat inp.logRHi Z1Hi
  set B2Hi := cdiv (bUpperNat inp.log10RHi Z2Hi) 10
  set bHi := max B1Hi B2Hi
  have ha_le : max (A r (cap r)) (A (10 * r) (Ru (10 * r)) / Real.sqrt 10) ≤ (aHi : ℝ) / S := by
    apply max_le
    · exact le_trans hA1.1 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left A1Hi A2Hi) hS.le)
    · exact le_trans hA2 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right A1Hi A2Hi) hS.le)
  have hb_le : max (B r) (B (10 * r) / 10) ≤ (bHi : ℝ) / S := by
    apply max_le
    · exact le_trans hB1.1 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left B1Hi B2Hi) hS.le)
    · exact le_trans hB2 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right B1Hi B2Hi) hS.le)
  -- Bound each of the 8 terms
  have ht1 : Mhalf * max (A r (cap r)) (A (10 * r) (Ru (10 * r)) / Real.sqrt 10) / Real.sqrt r ≤
      (cdiv (1054 * aHi * S) (1000 * inp.sqrtRLo) : ℝ) / S := by
    unfold Mhalf
    have hdiv : (1054 / 1000 : ℝ) * max (A r (cap r)) (A (10 * r) (Ru (10 * r)) / Real.sqrt 10) / Real.sqrt r ≤
        ((1054 / 1000 : ℝ) * ((aHi : ℝ) / S)) / ((inp.sqrtRLo : ℝ) / S) :=
      div_le_div₀ (by positivity) (by linarith) (div_pos hsqrtR hS) hsqrt
    have hcd := div_le_cdiv (1054 * aHi * S) (1000 * inp.sqrtRLo) (by omega)
    have halg : ((1054 / 1000 : ℝ) * ((aHi : ℝ) / S)) / ((inp.sqrtRLo : ℝ) / S) =
        (((1054 * aHi * S : ℕ) : ℝ) / ((1000 * inp.sqrtRLo : ℕ) : ℝ)) / S := by
      push_cast; field_simp [hS.ne', hsqrtR.ne']
    calc
      (1054 / 1000 : ℝ) * max (A r (cap r)) (A (10 * r) (Ru (10 * r)) / Real.sqrt 10) / Real.sqrt r
        ≤ (((1054 * aHi * S : ℕ) : ℝ) / ((1000 * inp.sqrtRLo : ℕ) : ℝ)) / S := by linarith
      _ ≤ (cdiv (1054 * aHi * S) (1000 * inp.sqrtRLo) : ℝ) / S :=
          div_le_div_of_nonneg_right hcd hS.le
  have ht2 : Mone * max (B r) (B (10 * r) / 10) / r ≤
      (cdiv (1134 * bHi * S_R) (1000 * inp.rLo) : ℝ) / S := by
    unfold Mone
    have hdiv : (1134 / 1000 : ℝ) * max (B r) (B (10 * r) / 10) / r ≤
        ((1134 / 1000 : ℝ) * ((bHi : ℝ) / S)) / ((inp.rLo : ℝ) / S_R) :=
      div_le_div₀ (by positivity) (by linarith) (div_pos hrLoR hSR) hrLo
    have hcd := div_le_cdiv (1134 * bHi * S_R) (1000 * inp.rLo) (by omega)
    have halg : ((1134 / 1000 : ℝ) * ((bHi : ℝ) / S)) / ((inp.rLo : ℝ) / S_R) =
        (((1134 * bHi * S_R : ℕ) : ℝ) / ((1000 * inp.rLo : ℕ) : ℝ)) / S := by
      push_cast; field_simp [hS.ne', hSR.ne', hrLoR.ne']
    calc
      (1134 / 1000 : ℝ) * max (B r) (B (10 * r) / 10) / r
        ≤ (((1134 * bHi * S_R : ℕ) : ℝ) / ((1000 * inp.rLo : ℕ) : ℝ)) / S := by linarith
      _ ≤ (cdiv (1134 * bHi * S_R) (1000 * inp.rLo) : ℝ) / S :=
          div_le_div_of_nonneg_right hcd hS.le
  have ht3 : H0 / max r R0 ≤
      ((if inp.belowR0 then cdiv (H0Hi * S) R0Lo else cdiv (H0Hi * S_R) inp.rLo : ℕ) : ℝ) / S := by
    cases hbr : inp.belowR0
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hside ⊢
      rw [max_eq_left hside]
      have hdiv : H0 / r ≤ ((H0Hi : ℝ) / S) / ((inp.rLo : ℝ) / S_R) :=
        div_le_div₀ (by positivity) H0_le (div_pos hrLoR hSR) hrLo
      have hcd := div_le_cdiv (H0Hi * S_R) inp.rLo hrLo_pos
      have halg : ((H0Hi : ℝ) / S) / ((inp.rLo : ℝ) / S_R) =
          (((H0Hi * S_R : ℕ) : ℝ) / (inp.rLo : ℝ)) / S := by
        push_cast; field_simp [hS.ne', hSR.ne', hrLoR.ne']
      calc H0 / r ≤ (((H0Hi * S_R : ℕ) : ℝ) / (inp.rLo : ℝ)) / S := by linarith
        _ ≤ (cdiv (H0Hi * S_R) inp.rLo : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
    · simp only [hbr, ↓reduceIte] at hside ⊢
      rw [max_eq_right hside]
      have hR0Lo_pos : (0 : ℝ) < R0Lo := by unfold R0Lo; norm_num
      have hdiv : H0 / R0 ≤ ((H0Hi : ℝ) / S) / ((R0Lo : ℝ) / S) :=
        div_le_div₀ (by positivity) H0_le (div_pos hR0Lo_pos hS) R0_bounds.1
      have hcd := div_le_cdiv (H0Hi * S) R0Lo (by unfold R0Lo; decide)
      have halg : ((H0Hi : ℝ) / S) / ((R0Lo : ℝ) / S) =
          (((H0Hi * S : ℕ) : ℝ) / (R0Lo : ℝ)) / S := by
        push_cast; field_simp [hS.ne', hR0Lo_pos.ne']
      calc H0 / R0 ≤ (((H0Hi * S : ℕ) : ℝ) / (R0Lo : ℝ)) / S := by linarith
        _ ≤ (cdiv (H0Hi * S) R0Lo : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
  have ht4 : mhalf * A r (Ru r) / Real.sqrt r ≤
      (cdiv (mhalfHi * AruHi) inp.sqrtRLo : ℝ) / S := by
    have hm : mhalf * A r (Ru r) ≤ ((mhalfHi : ℝ) / S) * ((AruHi : ℝ) / S) :=
      mul_le_mul mhalf_le hAru.1 hAru.2 (by positivity)
    have hdiv : mhalf * A r (Ru r) / Real.sqrt r ≤
        (((mhalfHi : ℝ) / S) * ((AruHi : ℝ) / S)) / ((inp.sqrtRLo : ℝ) / S) :=
      div_le_div₀ (by positivity) hm (div_pos hsqrtR hS) hsqrt
    have hcd := div_le_cdiv (mhalfHi * AruHi) inp.sqrtRLo hsqrt_pos
    have halg : (((mhalfHi : ℝ) / S) * ((AruHi : ℝ) / S)) / ((inp.sqrtRLo : ℝ) / S) =
        (((mhalfHi * AruHi : ℕ) : ℝ) / (inp.sqrtRLo : ℝ)) / S := by
      push_cast; field_simp [hS.ne', hsqrtR.ne']
    calc mhalf * A r (Ru r) / Real.sqrt r
        ≤ (((mhalfHi * AruHi : ℕ) : ℝ) / (inp.sqrtRLo : ℝ)) / S := by linarith
      _ ≤ (cdiv (mhalfHi * AruHi) inp.sqrtRLo : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
  have ht5 : mone * B r / r ≤
      (cdiv (moneHi * B1Hi * S_R) (S * inp.rLo) : ℝ) / S := by
    have hm : mone * B r ≤ ((moneHi : ℝ) / S) * ((B1Hi : ℝ) / S) :=
      mul_le_mul mone_le hB1.1 hB1.2 (by positivity)
    have hdiv : mone * B r / r ≤
        (((moneHi : ℝ) / S) * ((B1Hi : ℝ) / S)) / ((inp.rLo : ℝ) / S_R) :=
      div_le_div₀ (by positivity) hm (div_pos hrLoR hSR) hrLo
    have hcd := div_le_cdiv (moneHi * B1Hi * S_R) (S * inp.rLo) (Nat.mul_pos S_pos hrLo_pos)
    have halg : (((moneHi : ℝ) / S) * ((B1Hi : ℝ) / S)) / ((inp.rLo : ℝ) / S_R) =
        (((moneHi * B1Hi * S_R : ℕ) : ℝ) / ((S * inp.rLo : ℕ) : ℝ)) / S := by
      push_cast; field_simp [hS.ne', hSR.ne', hrLoR.ne']
    calc mone * B r / r
        ≤ (((moneHi * B1Hi * S_R : ℕ) : ℝ) / ((S * inp.rLo : ℕ) : ℝ)) / S := by linarith
      _ ≤ (cdiv (moneHi * B1Hi * S_R) (S * inp.rLo) : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
  have ht6 : small_h / r ≤ (cdiv (smallHHi * S_R) inp.rLo : ℝ) / S := by
    have hdiv : small_h / r ≤ ((smallHHi : ℝ) / S) / ((inp.rLo : ℝ) / S_R) :=
      div_le_div₀ (by positivity) small_h_le (div_pos hrLoR hSR) hrLo
    have hcd := div_le_cdiv (smallHHi * S_R) inp.rLo hrLo_pos
    have halg : ((smallHHi : ℝ) / S) / ((inp.rLo : ℝ) / S_R) =
        (((smallHHi * S_R : ℕ) : ℝ) / (inp.rLo : ℝ)) / S := by
      push_cast; field_simp [hS.ne', hSR.ne', hrLoR.ne']
    calc small_h / r ≤ (((smallHHi * S_R : ℕ) : ℝ) / (inp.rLo : ℝ)) / S := by linarith
      _ ≤ (cdiv (smallHHi * S_R) inp.rLo : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
  have ht7 : small_cub / r ^ 3 ≤ (cdiv (smallCubHi * S_R ^ 3) (inp.rLo ^ 3) : ℝ) / S := by
    have hr3 : ((inp.rLo : ℝ) / S_R) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hrLo 3
    have hdiv : small_cub / r ^ 3 ≤ ((smallCubHi : ℝ) / S) / ((inp.rLo : ℝ) / S_R) ^ 3 :=
      div_le_div₀ (by positivity) small_cub_le (by positivity) hr3
    have hcd := div_le_cdiv (smallCubHi * S_R ^ 3) (inp.rLo ^ 3) (pow_pos hrLo_pos 3)
    have halg : ((smallCubHi : ℝ) / S) / ((inp.rLo : ℝ) / S_R) ^ 3 =
        (((smallCubHi * S_R ^ 3 : ℕ) : ℝ) / ((inp.rLo ^ 3 : ℕ) : ℝ)) / S := by
      push_cast; field_simp [hS.ne', hSR.ne', hrLoR.ne']
    calc small_cub / r ^ 3 ≤ (((smallCubHi * S_R ^ 3 : ℕ) : ℝ) / ((inp.rLo ^ 3 : ℕ) : ℝ)) / S := by
          linarith
      _ ≤ (cdiv (smallCubHi * S_R ^ 3) (inp.rLo ^ 3) : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
  have ht8 : (1 / (10 : ℝ) ^ 12) / r ≤ (cdiv S_R inp.rLo : ℝ) / S := by
    have hdiv : (1 / (10 : ℝ) ^ 12) / r ≤ (1 / (10 : ℝ) ^ 12) / ((inp.rLo : ℝ) / S_R) :=
      div_le_div_of_nonneg_left (by norm_num) (div_pos hrLoR hSR) hrLo
    have hcd := div_le_cdiv S_R inp.rLo hrLo_pos
    have halg : (1 / (10 : ℝ) ^ 12) / ((inp.rLo : ℝ) / S_R) = ((S_R : ℝ) / (inp.rLo : ℝ)) / S := by
      have hSeq : (S : ℝ) = (10 : ℝ) ^ 12 := by unfold S; norm_num
      rw [hSeq]; field_simp [hrLoR.ne']
    calc (1 / (10 : ℝ) ^ 12) / r ≤ ((S_R : ℝ) / (inp.rLo : ℝ)) / S := by linarith
      _ ≤ (cdiv S_R inp.rLo : ℝ) / S := div_le_div_of_nonneg_right hcd hS.le
  constructor
  · unfold eps epsUpperNat
    dsimp only
    push_cast at ht3 ⊢
    simp only [add_div]
    linarith
  · unfold eps
    have hH0_nn : 0 ≤ H0 := by
      unfold H0 h
      have hVX0 : 0 < V * X0 := by unfold V X0 N0 N0Nat; norm_num
      have hl : 0 ≤ Real.log (V * X0) := le_trans (by positivity) logVX0_bounds.1
      have := Real.rpow_nonneg hVX0.le (-(1 : ℝ) / 6)
      have := Real.rpow_nonneg hVX0.le (-(1 : ℝ) / 3)
      have := Real.rpow_nonneg hl ((3 : ℝ) / 2)
      have := R0_pos
      positivity
    have hmhalf_nn : 0 ≤ mhalf := by
      unfold mhalf V L1
      have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) ((5 : ℝ) / 2)
      positivity
    have hmone_nn : 0 ≤ mone := by unfold mone V L1; positivity
    have hsh_nn : 0 ≤ small_h := by
      unfold small_h
      have hX0 : 0 < X0 := by unfold X0 N0 N0Nat; norm_num
      have hl : 0 ≤ Real.log X0 := le_trans (by positivity) logX0_bounds.1
      have hV : (0 : ℝ) ≤ V := by unfold V; norm_num
      have := Real.rpow_nonneg hX0.le (-(1 : ℝ) / 6)
      have := Real.rpow_nonneg hX0.le (-(1 : ℝ) / 3)
      have := Real.rpow_nonneg hl ((3 : ℝ) / 2)
      have := Real.rpow_nonneg hV ((3 : ℝ) - 1 / 6)
      have := Real.rpow_nonneg hV ((3 : ℝ) - 1 / 3)
      have hL1 : (0 : ℝ) < L1 := by unfold L1; norm_num
      have := R0_pos
      positivity
    have hsc_nn : 0 ≤ small_cub := by
      unfold small_cub tr Xfloor L1
      have hX0 : 0 < X0 := by unfold X0 N0 N0Nat; norm_num
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have := R0_pos
      positivity
    have ha_nn : 0 ≤ max (A r (cap r)) (A (10 * r) (Ru (10 * r)) / Real.sqrt 10) :=
      le_trans hA1.2 (le_max_left _ _)
    have hb_nn : 0 ≤ max (B r) (B (10 * r) / 10) := le_trans hB1.2 (le_max_left _ _)
    have hmax_pos : 0 < max r R0 := lt_of_lt_of_le hrpos (le_max_left _ _)
    have hMhalf : (0 : ℝ) ≤ Mhalf := by unfold Mhalf; norm_num
    have hMone : (0 : ℝ) ≤ Mone := by unfold Mone; norm_num
    have := hAru.2; have := hB1.2
    positivity

/-- Scale `E(r) = eps(r)^3` from `S = 10^12` to `S_E = 10^14` (`S^3 / S_E = 10^22`). -/
def eUpperNat (epsHi : ℕ) : ℕ := cdiv (epsHi ^ 3) (10 ^ 22)

theorem eUpperNat_sound {r : ℝ} {epsHi : ℕ}
    (hnn : 0 ≤ eps r) (hle : eps r ≤ (epsHi : ℝ) / S) :
    E r ≤ (eUpperNat epsHi : ℝ) / S_E := by
  unfold E eUpperNat
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hpow : (eps r) ^ 3 ≤ ((epsHi : ℝ) / S) ^ 3 := pow_le_pow_left₀ hnn hle 3
  have hcd := div_le_cdiv (epsHi ^ 3) (10 ^ 22) (by decide)
  have halg : ((epsHi : ℝ) / S) ^ 3 = (((epsHi ^ 3 : ℕ) : ℝ) / ((10 ^ 22 : ℕ) : ℝ)) / S_E := by
    unfold S S_E; push_cast; ring
  calc
    (eps r) ^ 3 ≤ (((epsHi ^ 3 : ℕ) : ℝ) / ((10 ^ 22 : ℕ) : ℝ)) / S_E := by linarith
    _ ≤ (cdiv (epsHi ^ 3) (10 ^ 22) : ℝ) / S_E := div_le_div_of_nonneg_right hcd hSE.le

/-- `EpsInput` specialized to mesh point `rMesh i`. -/
def meshInput (i : ℕ) : EpsInput where
  rLo := rLo i
  sqrtRLo := sqrtRLo i
  logRHi := log300kHi + i * ln5150Hi
  logRHalfLo := log150kLo + i * ln5150Lo
  logRHalfHi := log150kHi + i * ln5150Hi
  log4RHi := log1200kHi + i * ln5150Hi
  log10RHi := log3000kHi + i * ln5150Hi
  log5RLo := log1500kLo + i * ln5150Lo
  log5RHi := log1500kHi + i * ln5150Hi
  log40RHi := log12000kHi + i * ln5150Hi
  belowR0 := decide (i ≤ 145)

def evalMeshE (i : ℕ) : ℕ := eUpperNat (epsUpperNat (meshInput i))

theorem evalMeshE_sound (i : ℕ) (hi : i ≤ 1000) (hok : epsInputOk (meshInput i) = true) :
    E (rMesh i) ≤ (evalMeshE i : ℝ) / S_E := by
  have hr1 : 1 ≤ rMesh i := by
    have h0 := rMesh_mono (Nat.zero_le i)
    rw [rMesh_zero] at h0; linarith
  have hside : if (meshInput i).belowR0 then rMesh i ≤ R0 else R0 ≤ rMesh i := by
    dsimp [meshInput]
    by_cases h145 : i ≤ 145
    · simp only [decide_eq_true h145, ↓reduceIte]
      exact rMesh_le_R0_of_le_145 i h145
    · simp only [decide_eq_false h145, Bool.false_eq_true, ↓reduceIte]
      exact R0_le_rMesh_of_ge_146 i (by omega) hi
  have heps := epsUpperNat_sound hr1 hok (rLo_le_rMesh i hi) (sqrtRLo_le_sqrt_rMesh i hi)
    (log_rMesh_le i) (log_rMesh_half_bounds i).1 (log_rMesh_half_bounds i).2
    (log_4rMesh_le i) (log_10rMesh_le i) (log_5rMesh_bounds i).1 (log_5rMesh_bounds i).2
    (log_40rMesh_le i) hside
  exact eUpperNat_sound heps.2 heps.1

/-- Recursive sum of `evalMeshE (start + k)` over `k = 0..n-1`. -/
def sumMeshE (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumMeshE start n + evalMeshE (start + n)

theorem sumMeshE_sound (start n : ℕ) (hhi : start + n ≤ 1000)
    (hok : batch (fun i => epsInputOk (meshInput i)) start n = true) :
    ∑ i ∈ Finset.Ico start (start + n), E (rMesh i) ≤ (sumMeshE start n : ℝ) / S_E := by
  induction n with
  | zero => simp [sumMeshE]
  | succ k ih =>
    rw [batch, Bool.and_eq_true] at hok
    have h1 := ih (by omega) hok.1
    have h2 := evalMeshE_sound (start + k) (by omega) hok.2
    have hsplit : Finset.Ico start (start + (k + 1)) =
        insert (start + k) (Finset.Ico start (start + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [sumMeshE, Nat.cast_add, add_div]
    linarith

/-- Required G42 theorem: `eps(300000) > 0.032`. -/
theorem eps_r0_gt_0032 : (32 / 1000 : ℝ) < eps (rMesh 0) := by
  rw [rMesh_zero]
  -- All 8 terms of `eps 300000` are nonnegative; bound the first term from below.
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  -- 1. log(300000) >= 12.6
  have hlog300 : (126 / 10 : ℝ) ≤ Real.log 300000 := by
    have h := log300k_rat_bounds.1
    have hcmp : (126 / 10 : ℝ) ≤ (log300kLo : ℝ) / S := by unfold log300kLo S; norm_num
    simpa using le_trans hcmp h
  -- 2. Z(300000) >= 5.3 (using log(150000) >= log150kLo/S and logLowerNat)
  have hZ_ge : (52 / 10 : ℝ) ≤ Z 300000 := by
    unfold Z
    have h150 : (log150kLo : ℝ) / S ≤ Real.log ((300000 : ℝ) / 2) := by
      have h := log150k_rat_bounds.1
      have heq : ((150000 : ℝ) / 1) = (300000 : ℝ) / 2 := by norm_num
      rwa [heq] at h
    have hyLo : (logLowerNat log150kLo : ℝ) / S ≤ Real.log (Real.log ((300000 : ℝ) / 2)) :=
      logLowerNat_sound (by unfold log150kLo S; decide) (by unfold log150kLo S; decide) h150
    have hyHi : Real.log (Real.log ((300000 : ℝ) / 2)) ≤ (logUpperNat log150kHi : ℝ) / S := by
      have h150u : Real.log ((300000 : ℝ) / 2) ≤ (log150kHi : ℝ) / S := by
        have h := log150k_rat_bounds.2
        have heq : ((150000 : ℝ) / 1) = (300000 : ℝ) / 2 := by norm_num
        rwa [heq] at h
      exact logUpperNat_sound (by linarith [show (0 : ℝ) < (log150kLo : ℝ) / S by unfold log150kLo S; positivity])
        (by unfold log150kHi S; decide) (by unfold log150kHi S; decide) h150u
    have hy_ge24 : (24 / 10 : ℝ) ≤ Real.log (Real.log ((300000 : ℝ) / 2)) := by
      have hcmp : (24 / 10 : ℝ) ≤ (logLowerNat log150kLo : ℝ) / S := by
        have hnat : 24 * S ≤ 10 * logLowerNat log150kLo := by decide
        have hcast : (24 : ℝ) * S ≤ 10 * (logLowerNat log150kLo : ℝ) := by exact_mod_cast hnat
        rw [le_div_iff₀ hS]; linarith
      linarith
    have hy_le25 : Real.log (Real.log ((300000 : ℝ) / 2)) ≤ (25 / 10 : ℝ) := by
      have hcmp : (logUpperNat log150kHi : ℝ) / S ≤ (25 / 10 : ℝ) := by
        have hnat : 10 * logUpperNat log150kHi ≤ 25 * S := by decide
        have hcast : (10 : ℝ) * (logUpperNat log150kHi : ℝ) ≤ 25 * S := by exact_mod_cast hnat
        rw [div_le_iff₀ hS]; linarith
      linarith
    have hinv : (2507 / 1000 : ℝ) / (25 / 10) ≤ (2507 / 1000 : ℝ) / Real.log (Real.log ((300000 : ℝ) / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hy_le25
    linarith
  have hsqrtZ_ge : (22 / 10 : ℝ) ≤ Real.sqrt (Z 300000) := by
    apply le_sqrt_of_sq (by norm_num)
    linarith
  -- 3. cap(300000) >= 0.56 (since 1 + log(12e6)/(2*(capBase - log(3e6))) >= 1.7 -> log >= 0.53)
  have hcap_ge : (55 / 100 : ℝ) ≤ cap 300000 := by
    unfold cap
    dsimp only
    have hmin : min (300000 : ℝ) R0 = 300000 := by
      apply min_eq_left
      have := R0_bounds.1; unfold R0Lo S at this; linarith
    rw [hmin]
    -- Show the log argument is >= 17/10, and log(17/10) >= 5/10
    have hVX0 : 0 < V * X0 := by unfold V X0 N0 N0Nat; norm_num
    have hnum_pos : 0 < 9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000) := by
      have := Real.rpow_pos_of_pos hVX0 ((1 : ℝ) / 3); positivity
    have hsplit : 9 * (V * X0) ^ ((1 : ℝ) / 3) / ((2004 / 1000 : ℝ) * (10 * 300000)) =
        (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) / (10 * 300000) := by ring
    rw [hsplit, Real.log_div hnum_pos.ne' (by norm_num)]
    -- Upper bound denominator: log(9*(V*X0)^(1/3)/2.004) - log(3e6) <= 11
    have hcb_le : Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) ≤ 26 := by
      have hs : 9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000) =
          (9000 / 2004 : ℝ) * (V * X0) ^ ((1 : ℝ) / 3) := by ring
      rw [hs, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hVX0 _).ne', Real.log_rpow hVX0]
      have h1 : Real.log ((9000 : ℝ) / 2004) ≤ (log9_2004Hi : ℝ) / S := log9_2004_rat_bounds.2
      have h2 := logVX0_bounds.2
      unfold log9_2004Hi S at h1; unfold logVX0Hi S at h2; linarith
    have h3m_ge : (149 / 10 : ℝ) ≤ Real.log (10 * (300000 : ℝ)) := by
      have h := log3000k_rat_bounds.1
      have heq : ((3000000 : ℝ) / 1) = 10 * 300000 := by norm_num
      rw [heq] at h
      have hcmp : (149 / 10 : ℝ) ≤ (log3000kLo : ℝ) / S := by unfold log3000kLo S; norm_num
      linarith
    have hden_pos : 0 < Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log (10 * 300000) := by
      have h3m_le : Real.log (10 * (300000 : ℝ)) ≤ (log3000kHi : ℝ) / S := by
        have h := log3000k_rat_bounds.2
        have heq : ((3000000 : ℝ) / 1) = 10 * 300000 := by norm_num
        rwa [heq] at h
      have h1 := capBase_le
      unfold capBaseLo S at h1; unfold log3000kHi S at h3m_le; linarith
    have h12m_ge : (16 : ℝ) ≤ Real.log (4 * (10 * (300000 : ℝ))) := by
      have h := log12000k_rat_bounds.1
      have heq : ((12000000 : ℝ) / 1) = 4 * (10 * 300000) := by norm_num
      rw [heq] at h
      have hcmp : (16 : ℝ) ≤ (log12000kLo : ℝ) / S := by unfold log12000kLo S; norm_num
      exact le_trans hcmp h
    have harg_ge : (17 / 10 : ℝ) ≤ 1 + Real.log (4 * (10 * 300000)) /
        (2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log (10 * 300000))) := by
      have hden_le : 2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log (10 * 300000)) ≤
          (222 / 10 : ℝ) := by linarith
      have hdiv : (16 : ℝ) / (222 / 10) ≤ Real.log (4 * (10 * 300000)) /
          (2 * (Real.log (9 * (V * X0) ^ ((1 : ℝ) / 3) / (2004 / 1000)) - Real.log (10 * 300000))) :=
        div_le_div₀ (by linarith) h12m_ge (by linarith) hden_le
      linarith
    have hlog17 : (5 / 10 : ℝ) ≤ Real.log (17 / 10) := by
      have h := poly_le_log_one_add (δ := (7 / 10 : ℝ)) (by norm_num)
      have heq : (1 : ℝ) + 7 / 10 = 17 / 10 := by norm_num
      rw [heq] at h
      linarith
    have hlog_ge := le_trans hlog17 (Real.log_le_log (by norm_num) harg_ge)
    linarith
  -- 4. A(300000, cap 300000) >= (0.55 * 12.6 + 0.8764) * 2.3 + 2.526 > 20.4
  have hA_ge : (19 : ℝ) ≤ A 300000 (cap 300000) := by
    unfold A
    have hm1 : (55 / 100 : ℝ) * (126 / 10) ≤ cap 300000 * Real.log 300000 :=
      mul_le_mul hcap_ge hlog300 (by norm_num) (by linarith)
    have hm2 : ((55 / 100 : ℝ) * (126 / 10) + 8764 / 10000) * (22 / 10) ≤
        (cap 300000 * Real.log 300000 + 8764 / 10000) * Real.sqrt (Z 300000) :=
      mul_le_mul (by linarith) hsqrtZ_ge (by norm_num) (by linarith)
    linarith
  -- 5. sqrt(300000) <= 550
  have hsq300 : Real.sqrt 300000 ≤ 550 := sqrt_le_of_sq (by norm_num) (by norm_num)
  -- 6. Mhalf * A(300000, cap 300000) / sqrt(300000) >= 1.054 * 20 / 550 > 0.038 > 0.032
  have hfirst : (32 / 1000 : ℝ) <
      Mhalf * max (A 300000 (cap 300000)) (A (10 * 300000) (Ru (10 * 300000)) / Real.sqrt 10) /
        Real.sqrt 300000 := by
    unfold Mhalf
    have hmax : (19 : ℝ) ≤ max (A 300000 (cap 300000)) (A (10 * 300000) (Ru (10 * 300000)) / Real.sqrt 10) :=
      le_trans hA_ge (le_max_left _ _)
    have hdiv : (1054 / 1000 : ℝ) * 19 / 550 ≤
        (1054 / 1000 : ℝ) * max (A 300000 (cap 300000)) (A (10 * 300000) (Ru (10 * 300000)) / Real.sqrt 10) /
          Real.sqrt 300000 :=
      div_le_div₀ (by positivity) (by linarith) (Real.sqrt_pos.mpr (by norm_num)) hsq300
    linarith
  -- 7. Remaining 7 terms in `eps 300000` are nonnegative
  have hZ0_pos : 0 < Z 300000 := by linarith
  have hB0_nn : 0 ≤ B 300000 := by
    unfold B; have : 0 ≤ Real.log 300000 := by linarith
    positivity
  have hRu0_nn : 0 ≤ Ru 300000 := by
    unfold Ru
    have h1 : 0 ≤ Real.log (4 * (300000 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 < Real.log (27 / (2004 / 1000)) :=
      lt_of_lt_of_le (by unfold dfloorLo S; positivity) dfloor_ge
    have h3 : (1 : ℝ) ≤ 1 + Real.log (4 * 300000) / (2 * Real.log (27 / (2004 / 1000))) := by
      have := div_nonneg h1 (by linarith : 0 ≤ 2 * Real.log (27 / (2004 / 1000))); linarith
    have := Real.log_nonneg h3; linarith
  have hAru0_nn : 0 ≤ A 300000 (Ru 300000) := by
    unfold A; have : 0 ≤ Real.log 300000 := by linarith
    have := Real.sqrt_nonneg (Z 300000); positivity
  have hH0_nn : 0 ≤ H0 := by
    unfold H0 h
    have hVX0 : 0 < V * X0 := by unfold V X0 N0 N0Nat; norm_num
    have hl : 0 ≤ Real.log (V * X0) := le_trans (by positivity) logVX0_bounds.1
    have := Real.rpow_nonneg hVX0.le (-(1 : ℝ) / 6)
    have := Real.rpow_nonneg hVX0.le (-(1 : ℝ) / 3)
    have := Real.rpow_nonneg hl ((3 : ℝ) / 2)
    have := R0_pos; positivity
  have hmhalf_nn : 0 ≤ mhalf := by
    unfold mhalf V L1; have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) ((5 : ℝ) / 2); positivity
  have hmone_nn : 0 ≤ mone := by unfold mone V L1; positivity
  have hsh_nn : 0 ≤ small_h := by
    unfold small_h
    have hX0 : 0 < X0 := by unfold X0 N0 N0Nat; norm_num
    have hl : 0 ≤ Real.log X0 := le_trans (by positivity) logX0_bounds.1
    have hV : (0 : ℝ) ≤ V := by unfold V; norm_num
    have := Real.rpow_nonneg hX0.le (-(1 : ℝ) / 6)
    have := Real.rpow_nonneg hX0.le (-(1 : ℝ) / 3)
    have := Real.rpow_nonneg hl ((3 : ℝ) / 2)
    have := Real.rpow_nonneg hV ((3 : ℝ) - 1 / 6)
    have := Real.rpow_nonneg hV ((3 : ℝ) - 1 / 3)
    have hL1 : (0 : ℝ) < L1 := by unfold L1; norm_num
    have := R0_pos; positivity
  have hsc_nn : 0 ≤ small_cub := by
    unfold small_cub tr Xfloor L1
    have hX0 : 0 < X0 := by unfold X0 N0 N0Nat; norm_num
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have := R0_pos; positivity
  unfold eps
  have hMone : (0 : ℝ) ≤ Mone := by unfold Mone; norm_num
  have hb_nn : 0 ≤ max (B 300000) (B (10 * 300000) / 10) := le_trans hB0_nn (le_max_left _ _)
  have hmax_pos : 0 < max (300000 : ℝ) R0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrest : 0 ≤ Mone * max (B 300000) (B (10 * 300000) / 10) / 300000 +
      H0 / max 300000 R0 + mhalf * A 300000 (Ru 300000) / Real.sqrt 300000 +
      mone * B 300000 / 300000 + small_h / 300000 + small_cub / 300000 ^ 3 +
      (1 / (10 : ℝ) ^ 12) / 300000 := by positivity
  linarith

end G42
