import G31.Spec
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Sort

/-!
# W1599-17 G39 `R12b-PRIMORIAL-RATIO`

Elementary prime-factor exchange proof of the primorial totient ratio upper bound
used in R12b §4 and §5, directly against the original `G31.Spec` definitions
`G31.P`, `G31.Z`, and `G31.z`.

Main theorems:
- `G39.primorial_ratio_le_z`: exact target bound
    `0 < q → 2 * (q : ℝ) ≤ t → t < 2 * (G31.P ⟨17, by decide⟩ : ℝ) → (q : ℝ) / (q.totient : ℝ) ≤ G31.z t`.
- `G39.primorial_ratio_le_z_sharp`: sharp maximal-endpoint extension up to
    `t < 2 * (G31.P ⟨17, by decide⟩ * 61 : ℝ)`.
- `G39.primorial_ratio_le_z_q1`: explicit `q = 1` boundary specialization.
- `G39.primorial_ratio_gt_z_at_P18`: sharpness witness at `q = G31.P ⟨17, by decide⟩ * 61`,
    showing that `(q : ℝ) / (q.totient : ℝ) > G31.z (2 * (q : ℝ))`.
-/

namespace G39

open G31

/-! ## 1. Finite table facts for `G31.primorialPrimes` -/

lemma primorialPrimes_length : G31.primorialPrimes.length = 17 := by decide

lemma primorialPrimes_getD_ge_two (i : Fin 17) :
    2 ≤ G31.primorialPrimes.getD i.val 1 := by
  revert i; decide

lemma primorialPrimes_getD_eq (i : Fin 17) :
    G31.primorialPrimes.getD i.val 1 = G31.primorialPrimes.getD i.val 2 := by
  revert i; decide

lemma primorialPrimes_getD_le_59 (i : Fin 17) :
    G31.primorialPrimes.getD i.val 1 ≤ 59 := by
  revert i; decide

lemma primorialPrimes_getD_prime (i : Fin 17) :
    Nat.Prime (G31.primorialPrimes.getD i.val 1) := by
  revert i; decide

lemma primorialPrimes_strictMono (i j : Fin 17) (hij : i < j) :
    G31.primorialPrimes.getD i.val 1 < G31.primorialPrimes.getD j.val 1 := by
  revert i j hij; decide

private lemma no_prime_between_fin (i : Fin 16) (k : Fin 60)
    (hlo : G31.primorialPrimes.getD i.val 1 < k.val)
    (hhi : k.val < G31.primorialPrimes.getD (i.val + 1) 1) :
    ¬ Nat.Prime k.val := by
  revert i k hlo hhi; decide

lemma no_prime_between (i : Fin 16) (k : ℕ)
    (hlo : G31.primorialPrimes.getD i.val 1 < k)
    (hhi : k < G31.primorialPrimes.getD (i.val + 1) 1) :
    ¬ Nat.Prime k := by
  have hk59 : G31.primorialPrimes.getD (i.val + 1) 1 ≤ 59 :=
    primorialPrimes_getD_le_59 ⟨i.val + 1, by omega⟩
  exact no_prime_between_fin i ⟨k, by omega⟩ hlo hhi

lemma not_prime_60 : ¬ Nat.Prime 60 := by decide

lemma prime_61 : Nat.Prime 61 := by decide

lemma primorialPrimes_16 : G31.primorialPrimes.getD 16 1 = 59 := by decide

lemma primorialPrimes_0 : G31.primorialPrimes.getD 0 1 = 2 := by decide

/-! ## 2. Monotonicity and lower bound for `G31.z` -/

lemma zAux_step_le (t : ℝ) (n : ℕ) : G31.zAux t n ≤ G31.zAux t (n + 1) := by
  rw [G31.zAux]
  split_ifs with h1 h2
  · have hle : G31.zAux t n ≤ G31.Z ⟨n, by omega⟩ :=
      G31.zAux_le_Z t n ⟨n, by omega⟩ le_rfl
    have hmono : G31.Z ⟨n, by omega⟩ ≤ G31.Z ⟨n + 1, h1⟩ :=
      G31.Z_mono (show (⟨n, by omega⟩ : Fin 18) ≤ ⟨n + 1, h1⟩ from Nat.le_succ n)
    exact le_trans hle hmono
  · exact le_rfl
  · exact le_rfl

lemma zAux_mono (t : ℝ) : Monotone (G31.zAux t) :=
  monotone_nat_of_le_succ (zAux_step_le t)

lemma Z_zero_le_z (t : ℝ) : G31.Z ⟨0, by decide⟩ ≤ G31.z t := by
  change G31.zAux t 0 ≤ G31.zAux t 17
  exact zAux_mono t (by omega)

lemma Z_le_z_of_le (m : Fin 18) (t : ℝ) (ht : (2 * G31.P m : ℝ) ≤ t) :
    G31.Z m ≤ G31.z t := by
  rcases m with ⟨k, hk⟩
  cases k with
  | zero => exact Z_zero_le_z t
  | succ j =>
    have hstep : G31.zAux t (j + 1) = G31.Z ⟨j + 1, hk⟩ := by
      rw [G31.zAux]
      simp [hk, ht]
    calc G31.Z ⟨j + 1, hk⟩
        = G31.zAux t (j + 1) := hstep.symm
      _ ≤ G31.zAux t 17 := zAux_mono t (by omega)
      _ = G31.z t := rfl

lemma z_le_Z_17 (t : ℝ) : G31.z t ≤ G31.Z ⟨17, by decide⟩ :=
  G31.zAux_le_Z t 17 ⟨17, by decide⟩ le_rfl

/-! ## 3. Elementary exchange argument on sorted prime factors -/

private lemma sorted_primeFactors_prime (q : ℕ) :
    ∀ i (hi : i < (q.primeFactors.sort (· ≤ ·)).length),
      Nat.Prime (q.primeFactors.sort (· ≤ ·))[i] := by
  intro i hi
  have hmem : (q.primeFactors.sort (· ≤ ·))[i] ∈ q.primeFactors.sort (· ≤ ·) :=
    List.getElem_mem hi
  exact Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hmem)

private lemma sorted_primeFactors_strict (q : ℕ) :
    ∀ i j (hi : i < (q.primeFactors.sort (· ≤ ·)).length)
      (hj : j < (q.primeFactors.sort (· ≤ ·)).length),
      i < j → (q.primeFactors.sort (· ≤ ·))[i] < (q.primeFactors.sort (· ≤ ·))[j] := by
  intro i j hi hj hij
  have hpair := List.pairwise_iff_getElem.mp (Finset.pairwise_sort q.primeFactors (· ≤ ·))
  have hle : (q.primeFactors.sort (· ≤ ·))[i] ≤ (q.primeFactors.sort (· ≤ ·))[j] :=
    hpair i j hi hj hij
  have hnodup := List.nodup_iff_injective_getElem.mp (Finset.sort_nodup q.primeFactors (· ≤ ·))
  have hne : (q.primeFactors.sort (· ≤ ·))[i] ≠ (q.primeFactors.sort (· ≤ ·))[j] := by
    intro heq
    have hidx : (⟨i, hi⟩ : Fin _) = ⟨j, hj⟩ := hnodup heq
    have : i = j := congrArg Fin.val hidx
    omega
  omega

private lemma primorialPrimes_le_sorted_primeFactors (q : ℕ) :
    ∀ i (hi : i < (q.primeFactors.sort (· ≤ ·)).length), i < 17 →
      G31.primorialPrimes.getD i 1 ≤ (q.primeFactors.sort (· ≤ ·))[i] := by
  intro i
  induction i with
  | zero =>
    intro hi _
    rw [primorialPrimes_0]
    exact (sorted_primeFactors_prime q 0 hi).two_le
  | succ k ih =>
    intro hi h17
    have hk_len : k < (q.primeFactors.sort (· ≤ ·)).length := by omega
    have hk17 : k < 17 := by omega
    have hprev : G31.primorialPrimes.getD k 1 ≤ (q.primeFactors.sort (· ≤ ·))[k] :=
      ih hk_len hk17
    have hlt : (q.primeFactors.sort (· ≤ ·))[k] < (q.primeFactors.sort (· ≤ ·))[k + 1] :=
      sorted_primeFactors_strict q k (k + 1) hk_len hi (Nat.lt_succ_self k)
    have hlo : G31.primorialPrimes.getD k 1 < (q.primeFactors.sort (· ≤ ·))[k + 1] :=
      lt_of_le_of_lt hprev hlt
    by_contra hnot
    have hlt' : (q.primeFactors.sort (· ≤ ·))[k + 1] < G31.primorialPrimes.getD (k + 1) 1 :=
      Nat.lt_of_not_ge hnot
    have hnp : ¬ Nat.Prime (q.primeFactors.sort (· ≤ ·))[k + 1] :=
      no_prime_between ⟨k, by omega⟩ _ hlo hlt'
    exact hnp (sorted_primeFactors_prime q (k + 1) hi)

private lemma prime_61_le_sorted_primeFactors_17 (q : ℕ)
    (h17 : 17 < (q.primeFactors.sort (· ≤ ·)).length) :
    61 ≤ (q.primeFactors.sort (· ≤ ·))[17] := by
  have h16 : 16 < (q.primeFactors.sort (· ≤ ·)).length := by omega
  have h59 : 59 ≤ (q.primeFactors.sort (· ≤ ·))[16] := by
    rw [← primorialPrimes_16]
    exact primorialPrimes_le_sorted_primeFactors q 16 h16 (by omega)
  have hlt : (q.primeFactors.sort (· ≤ ·))[16] < (q.primeFactors.sort (· ≤ ·))[17] :=
    sorted_primeFactors_strict q 16 17 h16 h17 (by omega)
  have hprime : Nat.Prime (q.primeFactors.sort (· ≤ ·))[17] :=
    sorted_primeFactors_prime q 17 h17
  have hne60 : (q.primeFactors.sort (· ≤ ·))[17] ≠ 60 := by
    intro h60
    rw [h60] at hprime
    exact not_prime_60 hprime
  omega

private lemma PNat_le_take_prod (q : ℕ) :
    ∀ k, k ≤ (q.primeFactors.sort (· ≤ ·)).length → k ≤ 17 →
      G31.PNat k ≤ ((q.primeFactors.sort (· ≤ ·)).take k).prod := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp [G31.PNat]
  | succ m ih =>
    intro hk_len hk17
    have hm_len : m < (q.primeFactors.sort (· ≤ ·)).length := by omega
    have hm17 : m < 17 := by omega
    have htake : (q.primeFactors.sort (· ≤ ·)).take (m + 1) =
        (q.primeFactors.sort (· ≤ ·)).take m ++ [(q.primeFactors.sort (· ≤ ·))[m]] :=
      List.take_succ_eq_append_getElem hm_len
    rw [htake, List.prod_append, List.prod_singleton, G31.PNat]
    exact Nat.mul_le_mul (ih (by omega) (by omega))
      (primorialPrimes_le_sorted_primeFactors q m hm_len hm17)

private lemma prod_pos_of_primeFactors_drop (q k : ℕ) :
    0 < ((q.primeFactors.sort (· ≤ ·)).drop k).prod := by
  apply List.prod_pos
  intro x hx
  have hmem : x ∈ q.primeFactors.sort (· ≤ ·) := List.mem_of_mem_drop hx
  exact (Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hmem)).pos

private lemma take_prod_le_prod (q k : ℕ) :
    ((q.primeFactors.sort (· ≤ ·)).take k).prod ≤ (q.primeFactors.sort (· ≤ ·)).prod := by
  have hsplit : (q.primeFactors.sort (· ≤ ·)).prod =
      ((q.primeFactors.sort (· ≤ ·)).take k).prod *
      ((q.primeFactors.sort (· ≤ ·)).drop k).prod := by
    rw [← List.prod_append, List.take_append_drop]
  rw [hsplit]
  exact Nat.le_mul_of_pos_right _ (prod_pos_of_primeFactors_drop q k)

private lemma sorted_primeFactors_prod_eq (q : ℕ) :
    (q.primeFactors.sort (· ≤ ·)).prod = ∏ p ∈ q.primeFactors, p := by
  have h1 := List.prod_toFinset (id : ℕ → ℕ) (Finset.sort_nodup q.primeFactors (· ≤ ·))
  rw [Finset.sort_toFinset, List.map_id] at h1
  exact h1.symm

private lemma sorted_primeFactors_prod_le (q : ℕ) (hq : 0 < q) :
    (q.primeFactors.sort (· ≤ ·)).prod ≤ q := by
  rw [sorted_primeFactors_prod_eq]
  exact Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

lemma card_primeFactors_le_17_of_lt {q : ℕ} (hq : 0 < q)
    (hlt : q < G31.P ⟨17, by decide⟩ * 61) :
    q.primeFactors.card ≤ 17 := by
  by_contra hgt
  have h18 : 18 ≤ q.primeFactors.card := Nat.lt_of_not_ge hgt
  have hlen : 18 ≤ (q.primeFactors.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact h18
  have h17_lt : 17 < (q.primeFactors.sort (· ≤ ·)).length := by omega
  have htake18 : (q.primeFactors.sort (· ≤ ·)).take 18 =
      (q.primeFactors.sort (· ≤ ·)).take 17 ++ [(q.primeFactors.sort (· ≤ ·))[17]] :=
    List.take_succ_eq_append_getElem h17_lt
  have hge : G31.P ⟨17, by decide⟩ * 61 ≤ q := by
    calc G31.P ⟨17, by decide⟩ * 61
        = G31.PNat 17 * 61 := rfl
      _ ≤ ((q.primeFactors.sort (· ≤ ·)).take 17).prod *
            (q.primeFactors.sort (· ≤ ·))[17] :=
          Nat.mul_le_mul (PNat_le_take_prod q 17 (by omega) le_rfl)
            (prime_61_le_sorted_primeFactors_17 q h17_lt)
      _ = ((q.primeFactors.sort (· ≤ ·)).take 18).prod := by
          rw [htake18, List.prod_append, List.prod_singleton]
      _ ≤ (q.primeFactors.sort (· ≤ ·)).prod := take_prod_le_prod q 18
      _ ≤ q := sorted_primeFactors_prod_le q hq
  omega

lemma card_primeFactors_le_16_of_lt {q : ℕ} (hq : 0 < q)
    (hlt : q < G31.P ⟨17, by decide⟩) :
    q.primeFactors.card ≤ 16 := by
  by_contra hgt
  have h17 : 17 ≤ q.primeFactors.card := Nat.lt_of_not_ge hgt
  have hlen : 17 ≤ (q.primeFactors.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact h17
  have hge : G31.P ⟨17, by decide⟩ ≤ q := by
    calc G31.P ⟨17, by decide⟩
        = G31.PNat 17 := rfl
      _ ≤ ((q.primeFactors.sort (· ≤ ·)).take 17).prod :=
          PNat_le_take_prod q 17 hlen le_rfl
      _ ≤ (q.primeFactors.sort (· ≤ ·)).prod := take_prod_le_prod q 17
      _ ≤ q := sorted_primeFactors_prod_le q hq
  omega

/-! ## 4. Totient ratio product and termwise exchange inequality -/

lemma totient_ratio_eq_prod (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hrat : (q.totient : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℚ))⁻¹) :=
    Nat.totient_eq_mul_prod_factors q
  have hreal : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hrat
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using hcast
  have hinv : (∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹)) *
      (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hmul : (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) * (q.totient : ℝ) = (q : ℝ) := by
    calc (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) * (q.totient : ℝ)
        = (q.totient : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := mul_comm _ _
      _ = (q : ℝ) * ((∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹)) *
            (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))) := by
          rw [hreal, mul_assoc]
      _ = (q : ℝ) * 1 := by rw [hinv]
      _ = (q : ℝ) := mul_one _
  exact (div_eq_iff (ne_of_gt htot_pos)).mpr hmul.symm

private lemma ratio_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have ha' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ hb1 ha1]
  nlinarith

private lemma take_ratio_prod_le_Z (q : ℕ) :
    ∀ k, k ≤ (q.primeFactors.sort (· ≤ ·)).length → k ≤ 17 →
      (((q.primeFactors.sort (· ≤ ·)).take k).map
        (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))).prod ≤
      (G31.ZNum k : ℝ) / (G31.ZDen k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp [G31.ZNum, G31.ZDen]
  | succ m ih =>
    intro hk_len hk17
    have hm_len : m < (q.primeFactors.sort (· ≤ ·)).length := by omega
    have hm17 : m < 17 := by omega
    have htake : (q.primeFactors.sort (· ≤ ·)).take (m + 1) =
        (q.primeFactors.sort (· ≤ ·)).take m ++ [(q.primeFactors.sort (· ≤ ·))[m]] :=
      List.take_succ_eq_append_getElem hm_len
    rw [htake, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have hpm_eq : G31.primorialPrimes.getD m 1 = G31.primorialPrimes.getD m 2 :=
      primorialPrimes_getD_eq ⟨m, hm17⟩
    have hpm2 : 2 ≤ G31.primorialPrimes.getD m 2 := by
      rw [← hpm_eq]
      exact primorialPrimes_getD_ge_two ⟨m, hm17⟩
    have hdom : G31.primorialPrimes.getD m 2 ≤ (q.primeFactors.sort (· ≤ ·))[m] := by
      rw [← hpm_eq]
      exact primorialPrimes_le_sorted_primeFactors q m hm_len hm17
    have hZstep : (G31.ZNum (m + 1) : ℝ) / (G31.ZDen (m + 1) : ℝ) =
        ((G31.ZNum m : ℝ) / (G31.ZDen m : ℝ)) *
        ((G31.primorialPrimes.getD m 2 : ℝ) / ((G31.primorialPrimes.getD m 2 : ℝ) - 1)) := by
      have hcast_sub : ((G31.primorialPrimes.getD m 2 - 1 : ℕ) : ℝ) =
          (G31.primorialPrimes.getD m 2 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ G31.primorialPrimes.getD m 2), Nat.cast_one]
      rw [G31.ZNum, G31.ZDen, Nat.cast_mul, Nat.cast_mul, hcast_sub, mul_div_mul_comm]
    rw [hZstep]
    have hterm_nonneg : 0 ≤ ((q.primeFactors.sort (· ≤ ·))[m] : ℝ) /
        (((q.primeFactors.sort (· ≤ ·))[m] : ℝ) - 1) := by
      have hp2 : (2 : ℝ) ≤ ((q.primeFactors.sort (· ≤ ·))[m] : ℝ) := by
        exact_mod_cast (sorted_primeFactors_prime q m hm_len).two_le
      exact div_nonneg (by linarith) (by linarith)
    have hZ_nonneg : 0 ≤ (G31.ZNum m : ℝ) / (G31.ZDen m : ℝ) := by
      have hden : (0 : ℝ) < (G31.ZDen m : ℝ) := by
        exact_mod_cast G31.ZDen_pos ⟨m, by omega⟩
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
    exact mul_le_mul (ih (by omega) (by omega)) (ratio_antitone hpm2 hdom) hterm_nonneg hZ_nonneg

private lemma ratio_le_Z_of_card_le_17 {q : ℕ} (hq : 0 < q)
    (hcard : q.primeFactors.card ≤ 17) :
    (q : ℝ) / (q.totient : ℝ) ≤ G31.Z ⟨q.primeFactors.card, by omega⟩ := by
  rw [totient_ratio_eq_prod q hq]
  have hlen : (q.primeFactors.sort (· ≤ ·)).length = q.primeFactors.card :=
    Finset.length_sort (· ≤ ·)
  have hprod : ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ((q.primeFactors.sort (· ≤ ·)).map (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))).prod := by
    have h1 := List.prod_toFinset (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))
      (Finset.sort_nodup q.primeFactors (· ≤ ·))
    rw [Finset.sort_toFinset] at h1
    exact h1
  rw [hprod]
  have htake : (q.primeFactors.sort (· ≤ ·)).take q.primeFactors.card =
      q.primeFactors.sort (· ≤ ·) := by
    rw [← hlen, List.take_length]
  have hbound := take_ratio_prod_le_Z q q.primeFactors.card (by omega) hcard
  rwa [htake] at hbound

/-! ## 5. Main theorems -/

/-- Sharp maximal-endpoint theorem: holds for all `q > 0` and `t` with
`2 * q ≤ t < 2 * (G31.P 17 * 61)`. -/
theorem primorial_ratio_le_z_sharp (q : ℕ) (t : ℝ)
    (hq : 0 < q)
    (hqt : 2 * (q : ℝ) ≤ t)
    (ht : t < 2 * (G31.P ⟨17, by decide⟩ * 61 : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) ≤ G31.z t := by
  have hq_lt_real : (q : ℝ) < ((G31.P ⟨17, by decide⟩ * 61 : ℕ) : ℝ) := by
    have h1 : (q : ℝ) < (G31.P ⟨17, by decide⟩ : ℝ) * 61 := by linarith
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h1
  have hq_lt : q < G31.P ⟨17, by decide⟩ * 61 := by exact_mod_cast hq_lt_real
  have hcard : q.primeFactors.card ≤ 17 := card_primeFactors_le_17_of_lt hq hq_lt
  set r := q.primeFactors.card
  have hr18 : r < 18 := by omega
  have hlen : (q.primeFactors.sort (· ≤ ·)).length = r := Finset.length_sort (· ≤ ·)
  have hP_le_q : G31.P ⟨r, hr18⟩ ≤ q := by
    calc G31.P ⟨r, hr18⟩
        = G31.PNat r := rfl
      _ ≤ ((q.primeFactors.sort (· ≤ ·)).take r).prod :=
          PNat_le_take_prod q r (by omega) hcard
      _ ≤ (q.primeFactors.sort (· ≤ ·)).prod := take_prod_le_prod q r
      _ ≤ q := sorted_primeFactors_prod_le q hq
  have h2P_le_t : (2 * G31.P ⟨r, hr18⟩ : ℝ) ≤ t := by
    have hP_real : (G31.P ⟨r, hr18⟩ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hP_le_q
    linarith
  exact le_trans (ratio_le_Z_of_card_le_17 hq hcard) (Z_le_z_of_le ⟨r, hr18⟩ t h2P_le_t)

/-- Main target theorem for W1599-17 G39 `R12b-PRIMORIAL-RATIO`:
for all `q : ℕ` and `t : ℝ` with `0 < q`, `2 * (q : ℝ) ≤ t`, and
`t < 2 * (G31.P ⟨17, by decide⟩ : ℝ)`, we have `(q : ℝ) / (q.totient : ℝ) ≤ G31.z t`. -/
theorem primorial_ratio_le_z (q : ℕ) (t : ℝ)
    (hq : 0 < q)
    (hqt : 2 * (q : ℝ) ≤ t)
    (ht : t < 2 * (G31.P ⟨17, by decide⟩ : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) ≤ G31.z t := by
  have hP_pos : (0 : ℝ) < (G31.P ⟨17, by decide⟩ : ℝ) := by
    have : 0 < G31.P ⟨17, by decide⟩ := by decide
    exact_mod_cast this
  have ht_sharp : t < 2 * (G31.P ⟨17, by decide⟩ * 61 : ℝ) := by linarith
  exact primorial_ratio_le_z_sharp q t hq hqt ht_sharp

/-- Explicit verification of the `q = 1` boundary case (holds for all `t ≥ 2`,
and in fact for all `t : ℝ` since `z t ≥ Z 0 = 1`). -/
theorem primorial_ratio_le_z_q1 (t : ℝ) :
    ((1 : ℕ) : ℝ) / ((1 : ℕ).totient : ℝ) ≤ G31.z t := by
  have h1 : ((1 : ℕ) : ℝ) / ((1 : ℕ).totient : ℝ) = G31.Z ⟨0, by decide⟩ := by
    simp [G31.Z, G31.ZNum, G31.ZDen]
  rw [h1]
  exact Z_zero_le_z t

/-! ## 6. Sharpness witness at `q = P 17 * 61` -/

private lemma coprime_PNat_of_gt :
    ∀ n : ℕ, n ≤ 17 → ∀ p : ℕ, Nat.Prime p →
      (∀ i : Fin 17, i.val < n → G31.primorialPrimes.getD i.val 1 < p) →
      Nat.Coprime (G31.PNat n) p := by
  intro n
  induction n with
  | zero =>
    intro _ p _ _
    simp [G31.PNat]
  | succ m ih =>
    intro hn p hp hgt
    rw [G31.PNat]
    apply Nat.Coprime.mul_left
    · exact ih (by omega) p hp (fun i hi => hgt i (by omega))
    · have hm17 : m < 17 := by omega
      have hpm_lt : G31.primorialPrimes.getD m 1 < p := hgt ⟨m, hm17⟩ (Nat.lt_succ_self m)
      have hpm_prime : Nat.Prime (G31.primorialPrimes.getD m 1) :=
        primorialPrimes_getD_prime ⟨m, hm17⟩
      rw [Nat.coprime_primes hpm_prime hp]
      omega

private lemma totient_PNat_eq_ZDen :
    ∀ n : ℕ, n ≤ 17 → (G31.PNat n).totient = G31.ZDen n := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [G31.PNat, G31.ZDen]
  | succ m ih =>
    intro hn
    have hm17 : m < 17 := by omega
    have hpm_prime : Nat.Prime (G31.primorialPrimes.getD m 1) :=
      primorialPrimes_getD_prime ⟨m, hm17⟩
    have hcop : Nat.Coprime (G31.PNat m) (G31.primorialPrimes.getD m 1) :=
      coprime_PNat_of_gt m (by omega) _ hpm_prime (fun i hi =>
        primorialPrimes_strictMono i ⟨m, hm17⟩ hi)
    rw [G31.PNat, G31.ZDen, Nat.totient_mul hcop, ih (by omega), Nat.totient_prime hpm_prime]
    rw [primorialPrimes_getD_eq ⟨m, hm17⟩]

private lemma PNat_eq_ZNum :
    ∀ n : ℕ, n ≤ 17 → G31.PNat n = G31.ZNum n := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [G31.PNat, G31.ZNum]
  | succ m ih =>
    intro hn
    have hm17 : m < 17 := by omega
    rw [G31.PNat, G31.ZNum, ih (by omega), primorialPrimes_getD_eq ⟨m, hm17⟩]

/-- Exact sharpness witness: at `q = G31.P 17 * 61` (the 18th primorial) and
`t = 2 * q`, the inequality `(q : ℝ) / (q.totient : ℝ) ≤ G31.z t` strictly fails,
because `G31.z` saturates at `G31.Z 17` while `q / φ(q) = G31.Z 17 * (61 / 60)`. -/
theorem primorial_ratio_gt_z_at_P18 :
    let q : ℕ := G31.P ⟨17, by decide⟩ * 61
    G31.z (2 * (q : ℝ)) < (q : ℝ) / (q.totient : ℝ) := by
  intro q
  have hcop : Nat.Coprime (G31.PNat 17) 61 :=
    coprime_PNat_of_gt 17 le_rfl 61 prime_61 (fun i _ => by
      have h59 := primorialPrimes_getD_le_59 i
      omega)
  have htot : q.totient = G31.ZDen 17 * 60 := by
    change (G31.PNat 17 * 61).totient = G31.ZDen 17 * 60
    rw [Nat.totient_mul hcop, totient_PNat_eq_ZDen 17 le_rfl, Nat.totient_prime prime_61]
  have hq_eq : q = G31.ZNum 17 * 61 := by
    change G31.PNat 17 * 61 = G31.ZNum 17 * 61
    rw [PNat_eq_ZNum 17 le_rfl]
  have hratio : (q : ℝ) / (q.totient : ℝ) = G31.Z ⟨17, by decide⟩ * (61 / 60 : ℝ) := by
    rw [htot, hq_eq]
    simp only [G31.Z, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_div_mul_comm]
  have hz_le : G31.z (2 * (q : ℝ)) ≤ G31.Z ⟨17, by decide⟩ := z_le_Z_17 _
  have hZpos : 0 < G31.Z ⟨17, by decide⟩ := G31.Z_pos ⟨17, by decide⟩
  rw [hratio]
  linarith

end G39
