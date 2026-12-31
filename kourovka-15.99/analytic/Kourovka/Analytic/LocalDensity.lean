import Kourovka.Analytic.SingularProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# R12b §1 Exact Finite Local Density Lower Bound

This module defines the actual finite local solution counts `C(q, N)` for the
five-variable linear congruence
`∑ i : Fin 5, c i * r i ≡ N [mod q]`
with unit coordinates `r i : ZMod q` satisfying the arithmetic-progression
constraints `r i ≡ 1 [mod gcd(q, m i)]`, where
`c = (969, 152, 38, 136, 204)` and `m = (4, 6, 12, 12, 4)`.

It proves:
- Exact counts and normalized factors at `q = 4` (`C(4, N) = 2`, factor `1/4`)
  and `q = 3` (`C(3, N) = 4`, factor `3/8`) when `N ≡ 1499 [ZMOD 12]`.
- Exact counts and normalized factors at `p = 17` and `p = 19` (two active
  coordinates, three inactive coordinates with multiplicity `(p - 1)^3`),
  yielding lower bounds `255/256` and `323/324`.
- Exact counts and normalized factors for every prime `p ≥ 5` with `p ≠ 17, 19`
  (`1 - 1/(p - 1)^4` if `(N : ZMod p) = 0`, `1 + 1/(p - 1)^5` otherwise),
  via nonzero-coordinate rescaling and the exact complement recurrence
  `A (j + 1) t + A j t = (p - 1)^j`.
- The direct finite-product lower bound `> 9264 / 100000` for every finite set
  of primes containing `{2, 3, 17, 19}`, joining directly with
  `Kourovka.Analytic.SingularProduct.lower_product_uniform` and
  `Kourovka.Analytic.SingularProduct.lower_product_all_finite`.

The Euler product identity, CRT / additive Fourier identification, prime-power
lifts, and convergence to the singular series are out of scope here.
-/

namespace Kourovka.Analytic.LocalDensity

open scoped BigOperators
open Kourovka.Analytic.SingularProduct

/-- Fixed linear-form coefficients `c = (969, 152, 38, 136, 204)`. -/
def c : Fin 5 → ℕ := ![969, 152, 38, 136, 204]

/-- Fixed arithmetic-progression moduli `m = (4, 6, 12, 12, 4)`. -/
def m : Fin 5 → ℕ := ![4, 6, 12, 12, 4]

/-- Local modulus associated to a prime `p`: `q = 4` at `p = 2`, and `q = p` otherwise. -/
def localModulus (p : ℕ) : ℕ := if p = 2 then 4 else p

/-- Predicate for a valid local solution `r : Fin 5 → ZMod q` for target `N : ℤ`. -/
def IsLocalSolution (q : ℕ) (N : ℤ) (r : Fin 5 → ZMod q) : Prop :=
  (∀ i : Fin 5, Nat.Coprime (r i).val q) ∧
  (∀ i : Fin 5, Nat.ModEq (Nat.gcd q (m i)) (r i).val 1) ∧
  (∑ i : Fin 5, (c i : ZMod q) * r i) = (N : ZMod q)

instance instDecidableIsLocalSolution (q : ℕ) (N : ℤ) (r : Fin 5 → ZMod q) :
    Decidable (IsLocalSolution q N r) := by
  unfold IsLocalSolution
  infer_instance

/-- The finite set of local solutions `r : Fin 5 → ZMod q`. -/
def localSolutions (q : ℕ) [NeZero q] (N : ℤ) : Finset (Fin 5 → ZMod q) :=
  Finset.univ.filter (fun r => IsLocalSolution q N r)

/-- Exact finite local solution count `C(q, N)`. -/
def C (q : ℕ) (N : ℤ) : ℕ :=
  if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    (localSolutions q N).card

/-- Normalized rational local factor `q * C(q, N) / φ(q)^5`. -/
def normalizedFactor (q : ℕ) (N : ℤ) : ℚ :=
  (q : ℚ) * (C q N : ℚ) / ((Nat.totient q : ℚ) ^ 5)

/-- Prime-indexed normalized local factor (using `q = 4` at `p = 2` and `q = p` otherwise). -/
def localFactor (p : ℕ) (N : ℤ) : ℚ :=
  normalizedFactor (localModulus p) N

lemma C_eq_card (q : ℕ) [NeZero q] (N : ℤ) :
    C q N = (localSolutions q N).card := by
  unfold C
  have hq : q ≠ 0 := NeZero.ne q
  simp [hq]

theorem localFactor_of_ne_two {p : ℕ} (hp : p ≠ 2) (N : ℤ) :
    localFactor p N = normalizedFactor p N := by
  simp [localFactor, localModulus, hp]

/-- Equivalence between `IsUnit x` and `Nat.Coprime x.val q` in `ZMod q` for `q ≠ 0`. -/
theorem isUnit_iff_coprime_val {q : ℕ} [NeZero q] (x : ZMod q) :
    IsUnit x ↔ Nat.Coprime x.val q := by
  simpa [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime x.val q

/-- Characterization of `localSolutions q N` using `IsUnit (r i)`. -/
theorem mem_localSolutions_iff_isUnit {q : ℕ} [NeZero q] {N : ℤ} {r : Fin 5 → ZMod q} :
    r ∈ localSolutions q N ↔
      (∀ i : Fin 5, IsUnit (r i)) ∧
      (∀ i : Fin 5, Nat.ModEq (Nat.gcd q (m i)) (r i).val 1) ∧
      (∑ i : Fin 5, (c i : ZMod q) * r i) = (N : ZMod q) := by
  unfold localSolutions
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, IsLocalSolution, isUnit_iff_coprime_val]

/-! ### Part 1: Local factors at `q = 4` and `q = 3` -/

lemma zmod_four_of_modEq_twelve {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    (N : ZMod 4) = 3 := by
  have h4 : N ≡ 1499 [ZMOD 4] := hN.of_dvd (by decide : (4 : ℤ) ∣ 12)
  have hcast : (N : ZMod 4) = ((1499 : ℤ) : ZMod 4) := (ZMod.intCast_eq_intCast_iff N 1499 4).mpr h4
  rw [hcast]
  decide

lemma zmod_three_of_modEq_twelve {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    (N : ZMod 3) = 2 := by
  have h3 : N ≡ 1499 [ZMOD 3] := hN.of_dvd (by decide : (3 : ℤ) ∣ 12)
  have hcast : (N : ZMod 3) = ((1499 : ℤ) : ZMod 3) := (ZMod.intCast_eq_intCast_iff N 1499 3).mpr h3
  rw [hcast]
  decide

lemma localSolutions_four_eq {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    localSolutions 4 N = {![1, 1, 1, 1, 1], ![1, 3, 1, 1, 1]} := by
  have hN4 : (N : ZMod 4) = 3 := zmod_four_of_modEq_twelve hN
  have hmod4 : ∀ x : ZMod 4, Nat.ModEq 4 x.val 1 → x = 1 := by decide
  have hmod2 : ∀ x : ZMod 4, Nat.ModEq 2 x.val 1 → x = 1 ∨ x = 3 := by decide
  ext r
  simp only [localSolutions, Finset.mem_filter, Finset.mem_univ, true_and, IsLocalSolution,
    Finset.mem_insert, Finset.mem_singleton, hN4]
  constructor
  · rintro ⟨_, hmod, _⟩
    have h0 : r 0 = 1 := hmod4 (r 0) (hmod 0)
    have h2 : r 2 = 1 := hmod4 (r 2) (hmod 2)
    have h3 : r 3 = 1 := hmod4 (r 3) (hmod 3)
    have h4 : r 4 = 1 := hmod4 (r 4) (hmod 4)
    have h1 : r 1 = 1 ∨ r 1 = 3 := hmod2 (r 1) (hmod 1)
    rcases h1 with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
    · right; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
  · rintro (rfl | rfl)
    · refine ⟨fun i => by fin_cases i <;> decide,
              fun i => by fin_cases i <;> decide,
              by decide⟩
    · refine ⟨fun i => by fin_cases i <;> decide,
              fun i => by fin_cases i <;> decide,
              by decide⟩

theorem C_four {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) : C 4 N = 2 := by
  rw [C_eq_card, localSolutions_four_eq hN]
  rw [Finset.card_pair]
  intro h
  have h1 := congr_fun h 1
  revert h1
  decide

theorem normalizedFactor_four {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    normalizedFactor 4 N = 1 / 4 := by
  unfold normalizedFactor
  rw [C_four hN]
  have hphi : Nat.totient 4 = 2 := by decide
  rw [hphi]
  norm_num

theorem localFactor_two {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    localFactor 2 N = 1 / 4 := by
  simpa [localFactor, localModulus] using normalizedFactor_four hN

lemma localSolutions_three_eq {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    localSolutions 3 N =
      {![1, 1, 1, 1, 1], ![1, 1, 1, 1, 2], ![2, 1, 1, 1, 1], ![2, 1, 1, 1, 2]} := by
  have hN3 : (N : ZMod 3) = 2 := zmod_three_of_modEq_twelve hN
  have hmod3 : ∀ x : ZMod 3, Nat.ModEq 3 x.val 1 → x = 1 := by decide
  have hcop3 : ∀ x : ZMod 3, Nat.Coprime x.val 3 → x = 1 ∨ x = 2 := by decide
  ext r
  simp only [localSolutions, Finset.mem_filter, Finset.mem_univ, true_and, IsLocalSolution,
    Finset.mem_insert, Finset.mem_singleton, hN3]
  constructor
  · rintro ⟨hcop, hmod, _⟩
    have h1 : r 1 = 1 := hmod3 (r 1) (hmod 1)
    have h2 : r 2 = 1 := hmod3 (r 2) (hmod 2)
    have h3 : r 3 = 1 := hmod3 (r 3) (hmod 3)
    have h0 : r 0 = 1 ∨ r 0 = 2 := hcop3 (r 0) (hcop 0)
    have h4 : r 4 = 1 ∨ r 4 = 2 := hcop3 (r 4) (hcop 4)
    rcases h0 with h0 | h0 <;> rcases h4 with h4 | h4
    · left; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
    · right; left; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨fun i => by fin_cases i <;> decide,
              fun i => by fin_cases i <;> decide,
              by decide⟩
    · refine ⟨fun i => by fin_cases i <;> decide,
              fun i => by fin_cases i <;> decide,
              by decide⟩
    · refine ⟨fun i => by fin_cases i <;> decide,
              fun i => by fin_cases i <;> decide,
              by decide⟩
    · refine ⟨fun i => by fin_cases i <;> decide,
              fun i => by fin_cases i <;> decide,
              by decide⟩

theorem C_three {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) : C 3 N = 4 := by
  rw [C_eq_card, localSolutions_three_eq hN]
  have h12 : (![1, 1, 1, 1, 1] : Fin 5 → ZMod 3) ≠ ![1, 1, 1, 1, 2] := by
    intro h; have := congr_fun h 4; revert this; decide
  have h13 : (![1, 1, 1, 1, 1] : Fin 5 → ZMod 3) ≠ ![2, 1, 1, 1, 1] := by
    intro h; have := congr_fun h 0; revert this; decide
  have h14 : (![1, 1, 1, 1, 1] : Fin 5 → ZMod 3) ≠ ![2, 1, 1, 1, 2] := by
    intro h; have := congr_fun h 0; revert this; decide
  have h23 : (![1, 1, 1, 1, 2] : Fin 5 → ZMod 3) ≠ ![2, 1, 1, 1, 1] := by
    intro h; have := congr_fun h 0; revert this; decide
  have h24 : (![1, 1, 1, 1, 2] : Fin 5 → ZMod 3) ≠ ![2, 1, 1, 1, 2] := by
    intro h; have := congr_fun h 0; revert this; decide
  have h34 : (![2, 1, 1, 1, 1] : Fin 5 → ZMod 3) ≠ ![2, 1, 1, 1, 2] := by
    intro h; have := congr_fun h 4; revert this; decide
  simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]

theorem normalizedFactor_three {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    normalizedFactor 3 N = 3 / 8 := by
  unfold normalizedFactor
  rw [C_three hN]
  have hphi : Nat.totient 3 = 2 := by decide
  rw [hphi]
  norm_num

theorem localFactor_three {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    localFactor 3 N = 3 / 8 := by
  simpa [localFactor, localModulus] using normalizedFactor_three hN

/-! ### Part 2: Nonzero-tuple sum recurrence over `ZMod p` -/

/-- Number of `j`-tuples of nonzero elements of `ZMod p` summing to `t`. -/
def nonzeroTupleCount (p : ℕ) [NeZero p] (j : ℕ) (t : ZMod p) : ℕ :=
  (Finset.univ.filter (fun u : Fin j → {x : ZMod p // x ≠ 0} =>
    (∑ k : Fin j, (u k).val) = t)).card

lemma card_nonzero_zmod (p : ℕ) [Fact p.Prime] :
    Fintype.card {x : ZMod p // x ≠ 0} = p - 1 := by
  rw [Fintype.card_subtype_compl, ZMod.card]
  simp

theorem nonzeroTupleCount_zero (p : ℕ) [NeZero p] (t : ZMod p) :
    nonzeroTupleCount p 0 t = if t = 0 then 1 else 0 := by
  unfold nonzeroTupleCount
  by_cases ht : t = 0
  · subst ht
    simp
  · simp [ht, Ne.symm ht]

/-- Complement recurrence: `A_{j+1}(t) + A_j(t) = (p - 1)^j`. -/
theorem nonzeroTupleCount_succ_add (p : ℕ) [Fact p.Prime] (j : ℕ) (t : ZMod p) :
    nonzeroTupleCount p (j + 1) t + nonzeroTupleCount p j t = (p - 1) ^ j := by
  unfold nonzeroTupleCount
  have hbij :
      (Finset.univ.filter (fun u : Fin (j + 1) → {x : ZMod p // x ≠ 0} =>
        (∑ k : Fin (j + 1), (u k).val) = t)).card =
      (Finset.univ.filter (fun v : Fin j → {x : ZMod p // x ≠ 0} =>
        ¬ (∑ k : Fin j, (v k).val) = t)).card := by
    apply Finset.card_bij (fun u _ => Fin.init u)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro hsum
      have hsplit : (∑ k : Fin (j + 1), (u k).val) =
          (∑ k : Fin j, (Fin.init u k).val) + (u (Fin.last j)).val := by
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsplit, hsum] at hu
      have hlast : (u (Fin.last j)).val = 0 :=
        add_left_cancel (hu.trans (add_zero t).symm)
      exact (u (Fin.last j)).property hlast
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      ext k
      refine Fin.lastCases ?_ ?_ k
      · have hs1 : (∑ i : Fin j, (Fin.init u₁ i).val) + (u₁ (Fin.last j)).val = t := by
          simpa [Fin.init] using (Fin.sum_univ_castSucc (fun i => (u₁ i).val)).symm.trans hu₁
        have hs2 : (∑ i : Fin j, (Fin.init u₂ i).val) + (u₂ (Fin.last j)).val = t := by
          simpa [Fin.init] using (Fin.sum_univ_castSucc (fun i => (u₂ i).val)).symm.trans hu₂
        rw [heq] at hs1
        exact add_left_cancel (hs1.trans hs2.symm)
      · intro i
        exact congrArg Subtype.val (congr_fun heq i)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hne : t - ∑ k : Fin j, (v k).val ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      refine ⟨Fin.snoc v ⟨t - ∑ k : Fin j, (v k).val, hne⟩, ?_, Fin.init_snoc _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hbij, add_comm]
  rw [Finset.card_filter_add_card_filter_not]
  simp

/-- Natural-number complement recurrence: `A_{j+1}(t) = (p - 1)^j - A_j(t)`. -/
theorem nonzeroTupleCount_succ (p : ℕ) [Fact p.Prime] (j : ℕ) (t : ZMod p) :
    nonzeroTupleCount p (j + 1) t = (p - 1) ^ j - nonzeroTupleCount p j t :=
  Nat.eq_sub_of_add_eq (nonzeroTupleCount_succ_add p j t)

/-- Rational form of the complement recurrence `A_{j+1}(t) = (p - 1)^j - A_j(t)`. -/
theorem nonzeroTupleCount_succ_rat (p : ℕ) [Fact p.Prime] (j : ℕ) (t : ZMod p) :
    (nonzeroTupleCount p (j + 1) t : ℚ) =
      ((p - 1 : ℕ) : ℚ) ^ j - (nonzeroTupleCount p j t : ℚ) := by
  have h : ((nonzeroTupleCount p (j + 1) t + nonzeroTupleCount p j t : ℕ) : ℚ) =
      (((p - 1) ^ j : ℕ) : ℚ) := by
    exact_mod_cast nonzeroTupleCount_succ_add p j t
  push_cast at h
  linarith

theorem nonzeroTupleCount_two (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    (nonzeroTupleCount p 2 t : ℚ) =
      if t = 0 then ((p - 1 : ℕ) : ℚ) else ((p - 1 : ℕ) : ℚ) - 1 := by
  have h1 := nonzeroTupleCount_succ_rat p 0 t
  have h2 := nonzeroTupleCount_succ_rat p 1 t
  rw [nonzeroTupleCount_zero] at h1
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte, Nat.cast_one] at h1 ⊢
    change (nonzeroTupleCount p (1 + 1) 0 : ℚ) = _
    rw [h2, h1]
    ring
  · simp only [ht, ↓reduceIte, Nat.cast_zero] at h1 ⊢
    change (nonzeroTupleCount p (1 + 1) t : ℚ) = _
    rw [h2, h1]
    ring

theorem nonzeroTupleCount_five (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    (p : ℚ) * (nonzeroTupleCount p 5 t : ℚ) =
      if t = 0 then ((p - 1 : ℕ) : ℚ) ^ 5 - ((p - 1 : ℕ) : ℚ)
      else ((p - 1 : ℕ) : ℚ) ^ 5 + 1 := by
  have hp : (p : ℚ) = ((p - 1 : ℕ) : ℚ) + 1 := by
    have hge : 1 ≤ p := Nat.Prime.one_le Fact.out
    have hnat : p = (p - 1) + 1 := (Nat.sub_add_cancel hge).symm
    exact_mod_cast hnat
  have h1 := nonzeroTupleCount_succ_rat p 0 t
  have h2 := nonzeroTupleCount_succ_rat p 1 t
  have h3 := nonzeroTupleCount_succ_rat p 2 t
  have h4 := nonzeroTupleCount_succ_rat p 3 t
  have h5 := nonzeroTupleCount_succ_rat p 4 t
  rw [nonzeroTupleCount_zero] at h1
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte, Nat.cast_one] at h1 ⊢
    change (p : ℚ) * (nonzeroTupleCount p (4 + 1) 0 : ℚ) = _
    rw [hp, h5, h4, h3, h2, h1]
    ring
  · simp only [ht, ↓reduceIte, Nat.cast_zero] at h1 ⊢
    change (p : ℚ) * (nonzeroTupleCount p (4 + 1) t : ℚ) = _
    rw [hp, h5, h4, h3, h2, h1]
    ring

/-! ### Part 3: Local counts for arbitrary prime `p ≥ 5` -/

lemma gcd_prime_m_eq_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (i : Fin 5) :
    Nat.gcd p (m i) = 1 := by
  change Nat.Coprime p (m i)
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  fin_cases i
  · have : p ∣ 4 := hdvd
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from this)
    have := Nat.le_of_dvd (by decide) h2; omega
  · have : p ∣ 6 := hdvd
    have := hp.dvd_mul.mp (show p ∣ 2 * 3 from this)
    rcases this with h2 | h3
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  · have : p ∣ 12 := hdvd
    have := hp.dvd_mul.mp (show p ∣ 4 * 3 from this)
    rcases this with h4 | h3
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)
      have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  · have : p ∣ 12 := hdvd
    have := hp.dvd_mul.mp (show p ∣ 4 * 3 from this)
    rcases this with h4 | h3
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)
      have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  · have : p ∣ 4 := hdvd
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from this)
    have := Nat.le_of_dvd (by decide) h2; omega

lemma mem_localSolutions_prime_ge_five {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    {N : ℤ} {r : Fin 5 → ZMod p} :
    r ∈ localSolutions p N ↔
      (∀ i : Fin 5, r i ≠ 0) ∧ (∑ i : Fin 5, (c i : ZMod p) * r i) = (N : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_localSolutions_iff_isUnit]
  constructor
  · rintro ⟨hu, _, hsum⟩
    exact ⟨fun i => (hu i).ne_zero, hsum⟩
  · rintro ⟨hne, hsum⟩
    refine ⟨fun i => isUnit_iff_ne_zero.mpr (hne i), fun i => ?_, hsum⟩
    rw [gcd_prime_m_eq_one hp hp5 i]
    exact Nat.modEq_one

private lemma C_two_active_12 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hc0 : (c 0 : ZMod p) = 0) (hc3 : (c 3 : ZMod p) = 0) (hc4 : (c 4 : ZMod p) = 0)
    (hc1 : (c 1 : ZMod p) ≠ 0) (hc2 : (c 2 : ZMod p) ≠ 0) (N : ℤ) :
    C p N = (p - 1) ^ 3 * nonzeroTupleCount p 2 (N : ZMod p) := by
  have hp : p.Prime := Fact.out
  rw [C_eq_card]
  let active : Finset (Fin 2 → {x : ZMod p // x ≠ 0}) :=
    Finset.univ.filter (fun u => (∑ k : Fin 2, (u k).val) = (N : ZMod p))
  have hcard_prod : ((Finset.univ : Finset (Fin 3 → {x : ZMod p // x ≠ 0})) ×ˢ active).card =
      (p - 1) ^ 3 * nonzeroTupleCount p 2 (N : ZMod p) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      card_nonzero_zmod]
    rfl
  rw [← hcard_prod]
  let f : (r : Fin 5 → ZMod p) → r ∈ localSolutions p N →
      (Fin 3 → {x : ZMod p // x ≠ 0}) × (Fin 2 → {x : ZMod p // x ≠ 0}) :=
    fun r hr =>
      let hne := ((mem_localSolutions_prime_ge_five hp hp5).mp hr).1
      (fun k => match k with
        | 0 => ⟨r 0, hne 0⟩
        | 1 => ⟨r 3, hne 3⟩
        | 2 => ⟨r 4, hne 4⟩,
       fun k => match k with
        | 0 => ⟨(c 1 : ZMod p) * r 1, mul_ne_zero hc1 (hne 1)⟩
        | 1 => ⟨(c 2 : ZMod p) * r 2, mul_ne_zero hc2 (hne 2)⟩)
  apply Finset.card_bij f
  · intro r hr
    have hmem := (mem_localSolutions_prime_ge_five hp hp5).mp hr
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two]
    change (c 1 : ZMod p) * r 1 + (c 2 : ZMod p) * r 2 = (N : ZMod p)
    have hsum := hmem.2
    rw [Fin.sum_univ_five, hc0, hc3, hc4] at hsum
    simpa using hsum
  · intro r₁ hr₁ r₂ hr₂ heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    have h0 : r₁ 0 = r₂ 0 := congrArg Subtype.val (congr_fun hfst 0)
    have h3 : r₁ 3 = r₂ 3 := congrArg Subtype.val (congr_fun hfst 1)
    have h4 : r₁ 4 = r₂ 4 := congrArg Subtype.val (congr_fun hfst 2)
    have h1' : (c 1 : ZMod p) * r₁ 1 = (c 1 : ZMod p) * r₂ 1 :=
      congrArg Subtype.val (congr_fun hsnd 0)
    have h2' : (c 2 : ZMod p) * r₁ 2 = (c 2 : ZMod p) * r₂ 2 :=
      congrArg Subtype.val (congr_fun hsnd 1)
    have h1 : r₁ 1 = r₂ 1 := mul_left_cancel₀ hc1 h1'
    have h2 : r₁ 2 = r₂ 2 := mul_left_cancel₀ hc2 h2'
    ext i
    fin_cases i <;> assumption
  · rintro ⟨w, u⟩ hwu
    rw [Finset.mem_product] at hwu
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hwu
    let r : Fin 5 → ZMod p := fun i => match i with
      | 0 => (w 0).val
      | 1 => (c 1 : ZMod p)⁻¹ * (u 0).val
      | 2 => (c 2 : ZMod p)⁻¹ * (u 1).val
      | 3 => (w 1).val
      | 4 => (w 2).val
    have hr : r ∈ localSolutions p N := by
      rw [mem_localSolutions_prime_ge_five hp hp5]
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact (w 0).property
        · exact mul_ne_zero (inv_ne_zero hc1) (u 0).property
        · exact mul_ne_zero (inv_ne_zero hc2) (u 1).property
        · exact (w 1).property
        · exact (w 2).property
      · rw [Fin.sum_univ_five, hc0, hc3, hc4]
        change 0 * (w 0).val + (c 1 : ZMod p) * ((c 1 : ZMod p)⁻¹ * (u 0).val) +
          (c 2 : ZMod p) * ((c 2 : ZMod p)⁻¹ * (u 1).val) + 0 * (w 1).val + 0 * (w 2).val =
          (N : ZMod p)
        rw [zero_mul, zero_mul, zero_mul, zero_add, add_zero, add_zero,
          mul_inv_cancel_left₀ hc1, mul_inv_cancel_left₀ hc2]
        exact hwu
    refine ⟨r, hr, ?_⟩
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · ext k; fin_cases k
      · change (c 1 : ZMod p) * ((c 1 : ZMod p)⁻¹ * (u 0).val) = (u 0).val
        exact mul_inv_cancel_left₀ hc1 _
      · change (c 2 : ZMod p) * ((c 2 : ZMod p)⁻¹ * (u 1).val) = (u 1).val
        exact mul_inv_cancel_left₀ hc2 _

private lemma C_two_active_34 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hc0 : (c 0 : ZMod p) = 0) (hc1 : (c 1 : ZMod p) = 0) (hc2 : (c 2 : ZMod p) = 0)
    (hc3 : (c 3 : ZMod p) ≠ 0) (hc4 : (c 4 : ZMod p) ≠ 0) (N : ℤ) :
    C p N = (p - 1) ^ 3 * nonzeroTupleCount p 2 (N : ZMod p) := by
  have hp : p.Prime := Fact.out
  rw [C_eq_card]
  let active : Finset (Fin 2 → {x : ZMod p // x ≠ 0}) :=
    Finset.univ.filter (fun u => (∑ k : Fin 2, (u k).val) = (N : ZMod p))
  have hcard_prod : ((Finset.univ : Finset (Fin 3 → {x : ZMod p // x ≠ 0})) ×ˢ active).card =
      (p - 1) ^ 3 * nonzeroTupleCount p 2 (N : ZMod p) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      card_nonzero_zmod]
    rfl
  rw [← hcard_prod]
  let f : (r : Fin 5 → ZMod p) → r ∈ localSolutions p N →
      (Fin 3 → {x : ZMod p // x ≠ 0}) × (Fin 2 → {x : ZMod p // x ≠ 0}) :=
    fun r hr =>
      let hne := ((mem_localSolutions_prime_ge_five hp hp5).mp hr).1
      (fun k => match k with
        | 0 => ⟨r 0, hne 0⟩
        | 1 => ⟨r 1, hne 1⟩
        | 2 => ⟨r 2, hne 2⟩,
       fun k => match k with
        | 0 => ⟨(c 3 : ZMod p) * r 3, mul_ne_zero hc3 (hne 3)⟩
        | 1 => ⟨(c 4 : ZMod p) * r 4, mul_ne_zero hc4 (hne 4)⟩)
  apply Finset.card_bij f
  · intro r hr
    have hmem := (mem_localSolutions_prime_ge_five hp hp5).mp hr
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two]
    change (c 3 : ZMod p) * r 3 + (c 4 : ZMod p) * r 4 = (N : ZMod p)
    have hsum := hmem.2
    rw [Fin.sum_univ_five, hc0, hc1, hc2] at hsum
    simpa using hsum
  · intro r₁ hr₁ r₂ hr₂ heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    have h0 : r₁ 0 = r₂ 0 := congrArg Subtype.val (congr_fun hfst 0)
    have h1 : r₁ 1 = r₂ 1 := congrArg Subtype.val (congr_fun hfst 1)
    have h2 : r₁ 2 = r₂ 2 := congrArg Subtype.val (congr_fun hfst 2)
    have h3' : (c 3 : ZMod p) * r₁ 3 = (c 3 : ZMod p) * r₂ 3 :=
      congrArg Subtype.val (congr_fun hsnd 0)
    have h4' : (c 4 : ZMod p) * r₁ 4 = (c 4 : ZMod p) * r₂ 4 :=
      congrArg Subtype.val (congr_fun hsnd 1)
    have h3 : r₁ 3 = r₂ 3 := mul_left_cancel₀ hc3 h3'
    have h4 : r₁ 4 = r₂ 4 := mul_left_cancel₀ hc4 h4'
    ext i
    fin_cases i <;> assumption
  · rintro ⟨w, u⟩ hwu
    rw [Finset.mem_product] at hwu
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hwu
    let r : Fin 5 → ZMod p := fun i => match i with
      | 0 => (w 0).val
      | 1 => (w 1).val
      | 2 => (w 2).val
      | 3 => (c 3 : ZMod p)⁻¹ * (u 0).val
      | 4 => (c 4 : ZMod p)⁻¹ * (u 1).val
    have hr : r ∈ localSolutions p N := by
      rw [mem_localSolutions_prime_ge_five hp hp5]
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact (w 0).property
        · exact (w 1).property
        · exact (w 2).property
        · exact mul_ne_zero (inv_ne_zero hc3) (u 0).property
        · exact mul_ne_zero (inv_ne_zero hc4) (u 1).property
      · rw [Fin.sum_univ_five, hc0, hc1, hc2]
        change 0 * (w 0).val + 0 * (w 1).val + 0 * (w 2).val +
          (c 3 : ZMod p) * ((c 3 : ZMod p)⁻¹ * (u 0).val) +
          (c 4 : ZMod p) * ((c 4 : ZMod p)⁻¹ * (u 1).val) =
          (N : ZMod p)
        rw [zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add,
          mul_inv_cancel_left₀ hc3, mul_inv_cancel_left₀ hc4]
        exact hwu
    refine ⟨r, hr, ?_⟩
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · ext k; fin_cases k
      · change (c 3 : ZMod p) * ((c 3 : ZMod p)⁻¹ * (u 0).val) = (u 0).val
        exact mul_inv_cancel_left₀ hc3 _
      · change (c 4 : ZMod p) * ((c 4 : ZMod p)⁻¹ * (u 1).val) = (u 1).val
        exact mul_inv_cancel_left₀ hc4 _

/-- For `p = 17`, exactly two coefficients (`c 1`, `c 2`) are nonzero modulo 17,
and the three inactive coordinates (`0, 3, 4`) contribute multiplicity `(17 - 1)^3`. -/
theorem C_seventeen (N : ℤ) :
    C 17 N = (17 - 1) ^ 3 * nonzeroTupleCount 17 2 (N : ZMod 17) := by
  have hc0 : (c 0 : ZMod 17) = 0 := by decide
  have hc3 : (c 3 : ZMod 17) = 0 := by decide
  have hc4 : (c 4 : ZMod 17) = 0 := by decide
  have hc1 : (c 1 : ZMod 17) ≠ 0 := by decide
  have hc2 : (c 2 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact C_two_active_12 (p := 17) (by decide) hc0 hc3 hc4 hc1 hc2 N

/-- Exact normalized local factor at `p = 17`. -/
theorem localFactor_seventeen_exact (N : ℤ) :
    localFactor 17 N =
      if (N : ZMod 17) = 0 then (17 : ℚ) / (17 - 1)
      else (17 : ℚ) * (17 - 2) / ((17 - 1 : ℚ) ^ 2) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  unfold localFactor localModulus normalizedFactor
  simp only [show (17 : ℕ) ≠ 2 by decide, ↓reduceIte]
  rw [C_seventeen N, Nat.totient_prime (by decide : Nat.Prime 17)]
  push_cast
  rw [nonzeroTupleCount_two 17 (N : ZMod 17)]
  by_cases hN : (N : ZMod 17) = 0 <;> simp [hN] <;> norm_num

/-- Uniform lower bound at `p = 17`: `255 / 256 ≤ localFactor 17 N`. -/
theorem localFactor_seventeen_ge (N : ℤ) :
    (255 / 256 : ℚ) ≤ localFactor 17 N := by
  rw [localFactor_seventeen_exact N]
  by_cases hN : (N : ZMod 17) = 0 <;> simp [hN] <;> norm_num

/-- For `p = 19`, exactly two coefficients (`c 3`, `c 4`) are nonzero modulo 19,
and the three inactive coordinates (`0, 1, 2`) contribute multiplicity `(19 - 1)^3`. -/
theorem C_nineteen (N : ℤ) :
    C 19 N = (19 - 1) ^ 3 * nonzeroTupleCount 19 2 (N : ZMod 19) := by
  have hc0 : (c 0 : ZMod 19) = 0 := by decide
  have hc1 : (c 1 : ZMod 19) = 0 := by decide
  have hc2 : (c 2 : ZMod 19) = 0 := by decide
  have hc3 : (c 3 : ZMod 19) ≠ 0 := by decide
  have hc4 : (c 4 : ZMod 19) ≠ 0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact C_two_active_34 (p := 19) (by decide) hc0 hc1 hc2 hc3 hc4 N

/-- Exact normalized local factor at `p = 19`. -/
theorem localFactor_nineteen_exact (N : ℤ) :
    localFactor 19 N =
      if (N : ZMod 19) = 0 then (19 : ℚ) / (19 - 1)
      else (19 : ℚ) * (19 - 2) / ((19 - 1 : ℚ) ^ 2) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  unfold localFactor localModulus normalizedFactor
  simp only [show (19 : ℕ) ≠ 2 by decide, ↓reduceIte]
  rw [C_nineteen N, Nat.totient_prime (by decide : Nat.Prime 19)]
  push_cast
  rw [nonzeroTupleCount_two 19 (N : ZMod 19)]
  by_cases hN : (N : ZMod 19) = 0 <;> simp [hN] <;> norm_num

/-- Uniform lower bound at `p = 19`: `323 / 324 ≤ localFactor 19 N`. -/
theorem localFactor_nineteen_ge (N : ℤ) :
    (323 / 324 : ℚ) ≤ localFactor 19 N := by
  rw [localFactor_nineteen_exact N]
  by_cases hN : (N : ZMod 19) = 0 <;> simp [hN] <;> norm_num

lemma coeff_ne_zero_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp17 : p ≠ 17) (hp19 : p ≠ 19) (i : Fin 5) :
    (c i : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ c i := (ZMod.natCast_eq_zero_iff (c i) p).mp h0
  fin_cases i
  · -- c 0 = 969 = 3 * 17 * 19
    have h : p ∣ 3 * (17 * 19) := hdvd
    rcases hp.dvd_mul.mp h with h3 | h1719
    · have := Nat.le_of_dvd (by decide) h3; omega
    · rcases hp.dvd_mul.mp h1719 with h17 | h19
      · exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h17)
      · exact hp19 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h19)
  · -- c 1 = 152 = 2^3 * 19
    have h : p ∣ 2 ^ 3 * 19 := hdvd
    rcases hp.dvd_mul.mp h with h8 | h19
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h8
      have := Nat.le_of_dvd (by decide) h2; omega
    · exact hp19 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h19)
  · -- c 2 = 38 = 2 * 19
    have h : p ∣ 2 * 19 := hdvd
    rcases hp.dvd_mul.mp h with h2 | h19
    · have := Nat.le_of_dvd (by decide) h2; omega
    · exact hp19 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h19)
  · -- c 3 = 136 = 2^3 * 17
    have h : p ∣ 2 ^ 3 * 17 := hdvd
    rcases hp.dvd_mul.mp h with h8 | h17
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h8
      have := Nat.le_of_dvd (by decide) h2; omega
    · exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h17)
  · -- c 4 = 204 = 2^2 * 3 * 17
    have h : p ∣ (2 ^ 2 * 3) * 17 := hdvd
    rcases hp.dvd_mul.mp h with h12 | h17
    · rcases hp.dvd_mul.mp h12 with h4 | h3
      · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h4
        have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h3; omega
    · exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h17)

/-- For every prime `p ≥ 5` with `p ≠ 17, 19`, rescaling the five nonzero coordinates
identifies `C(p, N)` with `nonzeroTupleCount p 5 (N : ZMod p)`. -/
theorem C_prime_other {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hp17 : p ≠ 17) (hp19 : p ≠ 19)
    (N : ℤ) :
    C p N = nonzeroTupleCount p 5 (N : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hc : ∀ i : Fin 5, (c i : ZMod p) ≠ 0 := coeff_ne_zero_of_prime hp hp5 hp17 hp19
  rw [C_eq_card]
  unfold nonzeroTupleCount
  apply Finset.card_bij (fun r hr =>
    have hmem := (mem_localSolutions_prime_ge_five (p := p) hp hp5).mp hr
    fun i => ⟨(c i : ZMod p) * r i, mul_ne_zero (hc i) (hmem.1 i)⟩)
  · intro r hr
    have hmem := (mem_localSolutions_prime_ge_five (p := p) hp hp5).mp hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem.2
  · intro r₁ hr₁ r₂ hr₂ heq
    ext i
    have hi : (c i : ZMod p) * r₁ i = (c i : ZMod p) * r₂ i :=
      congrArg Subtype.val (congr_fun heq i)
    exact mul_left_cancel₀ (hc i) hi
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨fun i => (c i : ZMod p)⁻¹ * (u i).val, ?_, ?_⟩
    · rw [mem_localSolutions_prime_ge_five (p := p) hp hp5]
      refine ⟨fun i => mul_ne_zero (inv_ne_zero (hc i)) (u i).property, ?_⟩
      simpa [mul_inv_cancel_left₀ (hc _)] using hu
    · ext i
      change (c i : ZMod p) * ((c i : ZMod p)⁻¹ * (u i).val) = (u i).val
      exact mul_inv_cancel_left₀ (hc i) _

/-- Exact normalized local factor for every prime `p ≥ 5` with `p ≠ 17, 19`. -/
theorem localFactor_prime_other_exact {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp17 : p ≠ 17) (hp19 : p ≠ 19) (N : ℤ) :
    localFactor p N =
      if (N : ZMod p) = 0 then 1 - 1 / ((p - 1 : ℕ) : ℚ) ^ 4
      else 1 + 1 / ((p - 1 : ℕ) : ℚ) ^ 5 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold localFactor localModulus normalizedFactor
  have hp2 : p ≠ 2 := by omega
  simp only [hp2, ↓reduceIte]
  rw [C_prime_other hp5 hp17 hp19 N, Nat.totient_prime hp]
  have h5 := nonzeroTupleCount_five p (N : ZMod p)
  have hpos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < p - 1 by omega)
  have hne : ((p - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos
  by_cases hN : (N : ZMod p) = 0
  · simp only [hN, ↓reduceIte] at h5 ⊢
    rw [h5]
    field_simp [hne]
  · simp only [hN, ↓reduceIte] at h5 ⊢
    rw [h5]
    field_simp [hne]

/-- Uniform lower bound `1 - loss p ≤ localFactor p N` for primes `p ≥ 5`, `p ≠ 17, 19`. -/
theorem localFactor_prime_other_ge {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp17 : p ≠ 17) (hp19 : p ≠ 19) (N : ℤ) :
    1 - SingularProduct.loss p ≤ localFactor p N := by
  rw [localFactor_prime_other_exact hp hp5 hp17 hp19 N]
  unfold SingularProduct.loss
  by_cases hN : (N : ZMod p) = 0
  · simp [hN]
  · simp only [hN, ↓reduceIte]
    have h1 : (0 : ℚ) ≤ 1 / ((p - 1 : ℕ) : ℚ) ^ 4 := by positivity
    have h2 : (0 : ℚ) ≤ 1 / ((p - 1 : ℕ) : ℚ) ^ 5 := by positivity
    linarith

/-! ### Part 4: Direct finite-product join with `SingularProduct` -/

private lemma sdiff_base_spec {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) :
    ∀ p ∈ S \ ({2, 3, 17, 19} : Finset ℕ), p.Prime ∧ 5 ≤ p ∧ p ≠ 17 ∧ p ≠ 19 := by
  intro p hp
  obtain ⟨hpS, hpbase⟩ := Finset.mem_sdiff.mp hp
  have hpp : p.Prime := hprime p hpS
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpbase
  obtain ⟨hp2, hp3, hp17, hp19⟩ := hpbase
  have hp5 : 5 ≤ p := by
    have hge2 := hpp.two_le
    have hp4 : p ≠ 4 := by intro h; subst h; exact absurd hpp (by decide)
    omega
  exact ⟨hpp, hp5, hp17, hp19⟩

/-- Direct comparison between the supplied `SingularProduct` lower-bound product
and the actual finite product of normalized local factors. -/
theorem finite_product_ge_singular (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S) (h19 : 19 ∈ S)
    {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    SingularProduct.special * (∏ p ∈ S \ ({2, 3, 17, 19} : Finset ℕ), (1 - SingularProduct.loss p)) ≤
      ∏ p ∈ S, localFactor p N := by
  classical
  let base : Finset ℕ := {2, 3, 17, 19}
  let s : Finset ℕ := S \ base
  have hbase_sub : base ⊆ S := by
    intro p hp
    simp only [base, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hsplit : S = base ∪ s := (Finset.union_sdiff_of_subset hbase_sub).symm
  have hdisj : Disjoint base s := Finset.disjoint_sdiff
  have hs := sdiff_base_spec hprime
  have hprod_split :
      (∏ p ∈ S, localFactor p N) =
        (∏ p ∈ base, localFactor p N) * (∏ p ∈ s, localFactor p N) := by
    rw [hsplit, Finset.prod_union hdisj]
  have hbase_prod :
      (∏ p ∈ base, localFactor p N) =
        localFactor 2 N * localFactor 3 N * localFactor 17 N * localFactor 19 N := by
    simp only [base, Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 17, 19} : Finset ℕ)),
      Finset.prod_insert (by decide : (3 : ℕ) ∉ ({17, 19} : Finset ℕ)),
      Finset.prod_insert (by decide : (17 : ℕ) ∉ ({19} : Finset ℕ)),
      Finset.prod_singleton]
    ring
  have hbase_ge : SingularProduct.special ≤ ∏ p ∈ base, localFactor p N := by
    rw [hbase_prod, localFactor_two hN, localFactor_three hN]
    unfold SingularProduct.special
    have h17_ge := localFactor_seventeen_ge N
    have h19_ge := localFactor_nineteen_ge N
    have h17_19 : (255 / 256 : ℚ) * (323 / 324) ≤ localFactor 17 N * localFactor 19 N :=
      mul_le_mul h17_ge h19_ge (by norm_num) (le_trans (by norm_num) h17_ge)
    have hmul32 : (3 / 32 : ℚ) * ((255 / 256) * (323 / 324)) ≤
        (3 / 32 : ℚ) * (localFactor 17 N * localFactor 19 N) :=
      mul_le_mul_of_nonneg_left h17_19 (by norm_num)
    have hlhs : (3 / 32 : ℚ) * (255 / 256) * (323 / 324) =
        (3 / 32 : ℚ) * ((255 / 256) * (323 / 324)) := by ring
    have hrhs : (1 / 4 : ℚ) * (3 / 8) * localFactor 17 N * localFactor 19 N =
        (3 / 32 : ℚ) * (localFactor 17 N * localFactor 19 N) := by ring
    rw [hlhs, hrhs]
    exact hmul32
  have hs_ge :
      (∏ p ∈ s, (1 - SingularProduct.loss p)) ≤ ∏ p ∈ s, localFactor p N := by
    have hprod_le : ∀ (t : Finset ℕ),
        (∀ p ∈ t, 0 ≤ 1 - SingularProduct.loss p) →
        (∀ p ∈ t, 1 - SingularProduct.loss p ≤ localFactor p N) →
        (∏ p ∈ t, (1 - SingularProduct.loss p)) ≤ ∏ p ∈ t, localFactor p N := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a t ha ih =>
        intro h0 hle
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha0 := h0 a (Finset.mem_insert_self _ _)
        have hale := hle a (Finset.mem_insert_self _ _)
        have ht0 : ∀ p ∈ t, 0 ≤ 1 - SingularProduct.loss p :=
          fun p hp => h0 p (Finset.mem_insert_of_mem hp)
        have htle : ∀ p ∈ t, 1 - SingularProduct.loss p ≤ localFactor p N :=
          fun p hp => hle p (Finset.mem_insert_of_mem hp)
        exact mul_le_mul hale (ih ht0 htle) (Finset.prod_nonneg ht0) (ha0.trans hale)
    apply hprod_le s
    · intro p hp
      have hp2 : 2 ≤ p := by have := (hs p hp).2.1; omega
      linarith [SingularProduct.loss_le_one hp2]
    · intro p hp
      obtain ⟨hpp, hp5, hp17, hp19⟩ := hs p hp
      exact localFactor_prime_other_ge hpp hp5 hp17 hp19 N
  have hs_nonneg : 0 ≤ ∏ p ∈ s, (1 - SingularProduct.loss p) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : 2 ≤ p := by have := (hs p hp).2.1; omega
    linarith [SingularProduct.loss_le_one hp2]
  have hspec_nonneg : 0 ≤ SingularProduct.special := by
    unfold SingularProduct.special; norm_num
  rw [hprod_split]
  exact mul_le_mul hbase_ge hs_ge hs_nonneg (hspec_nonneg.trans hbase_ge)

/-- Exact rational lower bound `core * (1 - tailBound) ≤ ∏ p ∈ S, localFactor p N`
for every finite set of primes `S` containing `{2, 3, 17, 19}` and `N ≡ 1499 [ZMOD 12]`,
directly reusing `SingularProduct.lower_product_uniform`. -/
theorem finite_product_ge_core_tail (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S) (h19 : 19 ∈ S)
    {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    SingularProduct.core * (1 - SingularProduct.tailBound) ≤
      ∏ p ∈ S, localFactor p N :=
  (SingularProduct.lower_product_uniform (S \ {2, 3, 17, 19}) (sdiff_base_spec hprime)).trans
    (finite_product_ge_singular S hprime h2 h3 h17 h19 hN)

/-- Main finite local-density lower bound: for every finite set of primes `S`
containing `{2, 3, 17, 19}` and every integer `N ≡ 1499 [ZMOD 12]`,
the product of the actual normalized local factors exceeds `9264 / 100000`,
directly reusing `SingularProduct.lower_product_all_finite`. -/
theorem finite_product_gt (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S) (h19 : 19 ∈ S)
    {N : ℤ} (hN : N ≡ 1499 [ZMOD 12]) :
    (9264 / 100000 : ℚ) < ∏ p ∈ S, localFactor p N :=
  (SingularProduct.lower_product_all_finite (S \ {2, 3, 17, 19}) (sdiff_base_spec hprime)).trans_le
    (finite_product_ge_singular S hprime h2 h3 h17 h19 hN)

end Kourovka.Analytic.LocalDensity
