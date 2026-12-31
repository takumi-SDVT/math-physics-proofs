import Kourovka.A8.FactorSupport
import Kourovka.A8.BlockInvariant
import Kourovka.F5OrbitPolynomial

/-!
# W1599-17 G12: Actual 4-dimensional elementary factor multiset shapes (`RowShapes`)

Classifies actual 4-dimensional elementary factor lists `L : List (SimpleSplit.Divisor (ZMod R) A)`
(with `SimpleSplit.blockDim L = 4`, up to `List.Perm` / `Multiset`) for the three F5 row-order
tables `F5OrbitPolynomial.row1`, `row2`, `row3`, without counting actor orbits.

Key semantic discipline:
- Entry `5` in `F5OrbitPolynomial.row1 / row2 / row3` represents **actual multiplicative order `> 4`**
  (not necessarily equal to `5`).
- In `RowOrderHyp`, entries `≤ 4` (`2`, `3`, `4`) require exact equality `orderOf (R : ZMod (p i)) = d`,
  while blank entries (`5`) require only `4 < orderOf (R : ZMod (p i))`.
- No blank entry is approximated by `5` in an actual `Finset.lcm` until blank indices have been
  excluded via divisibility from the degree bound `f.1.natDegree ≤ 4`.
- All finite order-table checks use ordinary kernel `decide` (no `native_decide`).
-/

namespace Kourovka.A8.RowShapes

open Kourovka.A8.SimpleSplit
open Kourovka.A8.BlockInvariant
open Kourovka.A8.FactorSupport

section RowTablesAndCodes

/-- The three F5 row-order tables. -/
inductive F5Row : Type
  | row1
  | row2
  | row3
  deriving DecidableEq, Repr

/-- Underlying expected-order table in `F5OrbitPolynomial`. -/
def F5Row.table : F5Row → List ℕ
  | .row1 => F5OrbitPolynomial.row1
  | .row2 => F5OrbitPolynomial.row2
  | .row3 => F5OrbitPolynomial.row3

/-- Exact A2 support table from `F5OrbitPolynomial.supports`. -/
def F5Row.supports (r : F5Row) : List F5OrbitPolynomial.Support :=
  F5OrbitPolynomial.supports r.table

/-- Table entry at actor index `i : Fin 6` (`2`, `3`, `4`, or `5` denoting blank `> 4`). -/
def F5Row.entry (r : F5Row) (i : Fin 6) : ℕ :=
  r.table[i.1]?.getD 5

/-- Exact multiplicative-order hypothesis for row `r`:
entries `2`, `3`, `4` require equality `orderOf (R : ZMod (p i)) = d`,
while blank entries (`5` in the table) require only `4 < orderOf (R : ZMod (p i))`. -/
def RowOrderHyp (r : F5Row) (R : ℕ) (p : Fin 6 → ℕ) : Prop :=
  ∀ i : Fin 6,
    if r.entry i ≤ 4 then
      orderOf (R : ZMod (p i)) = r.entry i
    else
      4 < orderOf (R : ZMod (p i))

theorem rowOrderHyp_row1_iff (R : ℕ) (p : Fin 6 → ℕ) :
    RowOrderHyp .row1 R p ↔
      orderOf (R : ZMod (p 0)) = 2 ∧
      orderOf (R : ZMod (p 1)) = 3 ∧
      orderOf (R : ZMod (p 2)) = 3 ∧
      orderOf (R : ZMod (p 3)) = 4 ∧
      orderOf (R : ZMod (p 4)) = 4 ∧
      4 < orderOf (R : ZMod (p 5)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h 0
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h 1
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h 2
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h 3
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h 4
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h 5
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h0
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h1
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h2
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h3
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h4
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row1] using h5

theorem rowOrderHyp_row2_iff (R : ℕ) (p : Fin 6 → ℕ) :
    RowOrderHyp .row2 R p ↔
      4 < orderOf (R : ZMod (p 0)) ∧
      orderOf (R : ZMod (p 1)) = 3 ∧
      orderOf (R : ZMod (p 2)) = 4 ∧
      4 < orderOf (R : ZMod (p 3)) ∧
      4 < orderOf (R : ZMod (p 4)) ∧
      4 < orderOf (R : ZMod (p 5)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h 0
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h 1
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h 2
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h 3
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h 4
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h 5
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h0
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h1
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h2
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h3
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h4
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row2] using h5

theorem rowOrderHyp_row3_iff (R : ℕ) (p : Fin 6 → ℕ) :
    RowOrderHyp .row3 R p ↔
      4 < orderOf (R : ZMod (p 0)) ∧
      4 < orderOf (R : ZMod (p 1)) ∧
      4 < orderOf (R : ZMod (p 2)) ∧
      orderOf (R : ZMod (p 3)) = 3 ∧
      orderOf (R : ZMod (p 4)) = 4 ∧
      orderOf (R : ZMod (p 5)) = 3 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h 0
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h 1
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h 2
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h 3
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h 4
    · simpa [RowOrderHyp, F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h 5
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h0
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h1
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h2
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h3
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h4
    · simpa [F5Row.entry, F5Row.table, F5OrbitPolynomial.row3] using h5

/-- Every table entry is at least `2` (proved by ordinary kernel `decide`). -/
theorem F5Row.two_le_entry (r : F5Row) (i : Fin 6) : 2 ≤ r.entry i := by
  cases r <;> revert i <;> decide

/-- Under `RowOrderHyp`, every actor prime has multiplicative order strictly greater than `1`. -/
theorem one_lt_orderOf_of_rowOrderHyp {r : F5Row} {R : ℕ} {p : Fin 6 → ℕ}
    (hrow : RowOrderHyp r R p) (i : Fin 6) :
    1 < orderOf (R : ZMod (p i)) := by
  have hi := hrow i
  by_cases hle : r.entry i ≤ 4
  · simp only [hle, ↓reduceIte] at hi
    have h2 : 2 ≤ r.entry i := r.two_le_entry i
    omega
  · simp only [hle, ↓reduceIte] at hi
    omega

/-- Canonical strictly increasing support code `Finset (Fin 6) → List ℕ`. -/
def supportCode (S : Finset (Fin 6)) : F5OrbitPolynomial.Support :=
  ((List.finRange 6).filter (fun i => decide (i ∈ S))).map Fin.val

/-- Inverse map from a support code `List ℕ` back to `Finset (Fin 6)`. -/
def supportOfCode (c : F5OrbitPolynomial.Support) : Finset (Fin 6) :=
  Finset.univ.filter (fun i : Fin 6 => i.1 ∈ c)

theorem mem_supportCode_iff (S : Finset (Fin 6)) (k : ℕ) :
    k ∈ supportCode S ↔ ∃ i : Fin 6, i.1 = k ∧ i ∈ S := by
  unfold supportCode
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, rfl, hi⟩
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i, hi, rfl⟩

@[simp]
theorem val_mem_supportCode_iff (S : Finset (Fin 6)) (i : Fin 6) :
    i.1 ∈ supportCode S ↔ i ∈ S := by
  rw [mem_supportCode_iff]
  constructor
  · rintro ⟨j, hj, hS⟩
    have : j = i := Fin.ext hj
    rwa [← this]
  · intro hi
    exact ⟨i, rfl, hi⟩

theorem supportCode_pairwise_lt (S : Finset (Fin 6)) :
    (supportCode S).Pairwise (· < ·) := by
  unfold supportCode
  have hfin : (List.finRange 6).Pairwise (· < ·) := by decide
  have hfilt : ((List.finRange 6).filter (fun i => decide (i ∈ S))).Pairwise (· < ·) :=
    hfin.filter _
  exact List.pairwise_map.mpr (hfilt.imp fun {a b} hab => hab)

theorem supportCode_injective : Function.Injective supportCode := by
  intro S T hST
  ext i
  rw [← val_mem_supportCode_iff S i, ← val_mem_supportCode_iff T i, hST]

@[simp]
theorem supportCode_empty : supportCode (∅ : Finset (Fin 6)) = [] := by
  decide

theorem supportCode_eq_nil_iff (S : Finset (Fin 6)) :
    supportCode S = [] ↔ S = ∅ := by
  constructor
  · intro h
    exact supportCode_injective (h.trans supportCode_empty.symm)
  · rintro rfl
    exact supportCode_empty

@[simp]
theorem supportCode_singleton_zero : supportCode ({0} : Finset (Fin 6)) = [0] := by
  decide

theorem supportCode_eq_singleton_zero_iff (S : Finset (Fin 6)) :
    supportCode S = [0] ↔ S = {0} := by
  constructor
  · intro h
    exact supportCode_injective (h.trans supportCode_singleton_zero.symm)
  · rintro rfl
    exact supportCode_singleton_zero

@[simp]
theorem supportOfCode_supportCode (S : Finset (Fin 6)) :
    supportOfCode (supportCode S) = S := by
  ext i
  simp [supportOfCode]

/-! ### Finite bitmask bridge for fast ordinary kernel `decide` -/

/-- Decode a 6-bit mask `m : Fin 64` into a subset of `Fin 6`. -/
def maskToFinset (m : Fin 64) : Finset (Fin 6) :=
  Finset.univ.filter (fun i : Fin 6 => m.1.testBit i.1)

/-- Computable canonical support code directly from a 6-bit mask. -/
def maskCode (m : Fin 64) : F5OrbitPolynomial.Support :=
  ((List.finRange 6).filter (fun i : Fin 6 => m.1.testBit i.1)).map Fin.val

theorem maskToFinset_injective : Function.Injective maskToFinset := by
  intro m₁ m₂ h
  have hbits : ∀ i : Fin 6, m₁.1.testBit i.1 = m₂.1.testBit i.1 := by
    intro i
    have hi := Finset.ext_iff.mp h i
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h1 : m₁.1.testBit i.1 <;> cases h2 : m₂.1.testBit i.1 <;> simp_all
  have hall : ∀ m₁ m₂ : Fin 64,
      ((List.finRange 6).all (fun i => m₁.1.testBit i.1 == m₂.1.testBit i.1) = true) →
        m₁ = m₂ := by
    decide
  apply hall m₁ m₂
  rw [List.all_eq_true]
  intro i _
  simp [hbits i]

theorem maskToFinset_surjective : Function.Surjective maskToFinset := by
  have hcard : Fintype.card (Fin 64) = Fintype.card (Finset (Fin 6)) := by
    simp
  exact (Fintype.bijective_iff_injective_and_card maskToFinset).mpr
    ⟨maskToFinset_injective, hcard⟩ |>.2

theorem supportCode_maskToFinset (m : Fin 64) :
    supportCode (maskToFinset m) = maskCode m := by
  unfold supportCode maskCode maskToFinset
  congr 1
  apply List.filter_congr
  intro i _
  simp

/-- Computable `lcm` of table entries along a `List ℕ` support code. -/
def codeLcm (r : F5Row) (c : F5OrbitPolynomial.Support) : ℕ :=
  c.foldl (fun d k => Nat.lcm d (r.table[k]?.getD 5)) 1

private theorem foldl_lcm_eq_lcm_foldl (f : ℕ → ℕ) (a : ℕ) (l : List ℕ) :
    l.foldl (fun d k => Nat.lcm d (f k)) a = Nat.lcm a (l.foldl (fun d k => Nat.lcm d (f k)) 1) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.lcm a (f x)), ih (Nat.lcm 1 (f x)), Nat.lcm_one_left, Nat.lcm_assoc]

theorem finset_lcm_eq_codeLcm (r : F5Row) (S : Finset (Fin 6)) :
    S.lcm r.entry = codeLcm r (supportCode S) := by
  have hcode : ∀ (l : List (Fin 6)), l.Nodup →
      l.toFinset.lcm r.entry = (l.map Fin.val).foldl (fun d k => Nat.lcm d (r.table[k]?.getD 5)) 1 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.lcm_insert, ih hnd.2]
      simp only [List.map_cons, List.foldl_cons, Nat.lcm_one_left]
      rw [foldl_lcm_eq_lcm_foldl (fun k => r.table[k]?.getD 5) (r.table[x.1]?.getD 5) (xs.map Fin.val)]
      rfl
  have hnodup : ((List.finRange 6).filter (fun i => decide (i ∈ S))).Nodup :=
    (List.nodup_finRange 6).filter _
  have htoFinset : ((List.finRange 6).filter (fun i => decide (i ∈ S))).toFinset = S := by
    ext i
    simp
  rw [← htoFinset]
  simpa [codeLcm, supportCode, htoFinset] using hcode _ hnodup

/-- Exact kernel-decided characterization of `F5OrbitPolynomial.supports` on all 64 subsets. -/
private theorem mask_mem_supports_iff (r : F5Row) (m : Fin 64) :
    (maskCode m ∈ r.supports) ↔
      ((List.finRange 6).all (fun i : Fin 6 => !m.1.testBit i.1 || decide (r.entry i ≤ 4)) = true ∧
        codeLcm r (maskCode m) ≤ 4) := by
  cases r <;> revert m <;> decide

theorem supportCode_mem_supports_iff (r : F5Row) (S : Finset (Fin 6)) :
    supportCode S ∈ r.supports ↔ (∀ i ∈ S, r.entry i ≤ 4) ∧ S.lcm r.entry ≤ 4 := by
  obtain ⟨m, rfl⟩ := maskToFinset_surjective S
  rw [supportCode_maskToFinset, finset_lcm_eq_codeLcm, supportCode_maskToFinset,
    mask_mem_supports_iff]
  constructor
  · rintro ⟨hall, hlcm⟩
    refine ⟨?_, hlcm⟩
    intro i hi
    have h1 := List.all_eq_true.mp hall i (List.mem_finRange i)
    have hbit : m.1.testBit i.1 = true := by simpa [maskToFinset] using hi
    simpa [hbit] using h1
  · rintro ⟨hall, hlcm⟩
    refine ⟨?_, hlcm⟩
    rw [List.all_eq_true]
    intro i _
    by_cases hbit : m.1.testBit i.1 = true
    · have hi : i ∈ maskToFinset m := by simpa [maskToFinset] using hbit
      have hle := hall i hi
      simp [hbit, hle]
    · simp [hbit]

/-- Exact kernel-decided characterization of degree-2 supports across all three F5 rows:
only `row1` with `S = {0}` has `lcm = 2`. -/
private theorem mask_supports_and_lcm_eq_two_iff (r : F5Row) (m : Fin 64) :
    (maskCode m ∈ r.supports ∧ codeLcm r (maskCode m) = 2) ↔
      (r = .row1 ∧ maskCode m = [0]) := by
  cases r <;> revert m <;> decide

theorem mem_supports_and_lcm_eq_two_iff (r : F5Row) (S : Finset (Fin 6)) :
    (supportCode S ∈ r.supports ∧ S.lcm r.entry = 2) ↔ (r = .row1 ∧ S = {0}) := by
  obtain ⟨m, rfl⟩ := maskToFinset_surjective S
  rw [finset_lcm_eq_codeLcm, supportCode_maskToFinset, mask_supports_and_lcm_eq_two_iff,
    ← supportCode_maskToFinset, supportCode_eq_singleton_zero_iff]

/-- Every code in `r.supports` round-trips cleanly through `supportOfCode`. -/
theorem supportCode_supportOfCode_of_mem_supports (r : F5Row)
    {c : F5OrbitPolynomial.Support} (hc : c ∈ r.supports) :
    supportCode (supportOfCode c) = c := by
  have hall : ∀ r' : F5Row, r'.supports.all (fun c => decide (supportCode (supportOfCode c) = c)) = true := by
    intro r'
    cases r' <;> decide
  have h1 := List.all_eq_true.mp (hall r) c hc
  exact of_decide_eq_true h1

/-- Exact `F5OrbitPolynomial.supports` counts `(11, 3, 5)` via kernel `decide`. -/
theorem row_support_counts :
    (F5Row.row1.supports.length, F5Row.row2.supports.length, F5Row.row3.supports.length) =
      (11, 3, 5) := by
  decide

/-- The empty code `[]` belongs to every row's support table. -/
theorem nil_mem_supports (r : F5Row) : [] ∈ r.supports := by
  cases r <;> decide

/-- `[0]` belongs to `row1`'s support table. -/
theorem singleton_zero_mem_row1_supports : [0] ∈ F5Row.row1.supports := by
  decide

/-- Mixed 2+4 supports in `row1` (`{0, 3}`, `{0, 4}`, `{0, 3, 4}`) are valid degree-4 supports. -/
theorem row1_mixed_two_four_supports :
    (supportCode ({0, 3} : Finset (Fin 6)) ∈ F5Row.row1.supports ∧
      ({0, 3} : Finset (Fin 6)).lcm F5Row.row1.entry = 4) ∧
    (supportCode ({0, 4} : Finset (Fin 6)) ∈ F5Row.row1.supports ∧
      ({0, 4} : Finset (Fin 6)).lcm F5Row.row1.entry = 4) ∧
    (supportCode ({0, 3, 4} : Finset (Fin 6)) ∈ F5Row.row1.supports ∧
      ({0, 3, 4} : Finset (Fin 6)).lcm F5Row.row1.entry = 4) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩ <;>
    (rw [finset_lcm_eq_codeLcm]; decide)

end RowTablesAndCodes

section SingleFactorLemmas

variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {p : Fin 6 → ℕ}

/-- The trivial factor `X - 1` typed directly as `SimpleSplit.Divisor (ZMod R) A`
(definitionally equal to `FactorSupport.trivialFactor R A`). -/
noncomputable abbrev trivialDivisor (R A : ℕ) [Fact R.Prime] [NeZero A] : SimpleSplit.Divisor (ZMod R) A :=
  trivialFactor R A

omit [NeZero A] in
/-- Every divisor in `SimpleSplit.Divisor (ZMod R) A` has positive degree. -/
theorem natDegree_pos_of_divisor (f : SimpleSplit.Divisor (ZMod R) A) :
    0 < f.1.natDegree :=
  f.2.2.1.natDegree_pos

/-- Under `RowOrderHyp`, every nonempty-support factor has degree at least `2`. -/
theorem two_le_natDegree_of_factorSupport_nonempty {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {f : SimpleSplit.Divisor (ZMod R) A}
    (hne : (factorSupport hcop hp hA f).Nonempty) :
    2 ≤ f.1.natDegree := by
  have hpos : 0 < f.1.natDegree := natDegree_pos_of_divisor f
  have hne1 : f.1.natDegree ≠ 1 := by
    intro h1
    have hempty := (natDegree_eq_one_iff_factorSupport_eq_empty hcop hp hinj hA
      (one_lt_orderOf_of_rowOrderHyp hrow) f).mp h1
    exact hne.ne_empty hempty
  omega

/-- Equivalently, any non-trivial (`f ≠ trivialFactor R A`) factor has degree at least `2`. -/
theorem two_le_natDegree_of_ne_trivialFactor {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {f : SimpleSplit.Divisor (ZMod R) A}
    (hne : f ≠ trivialDivisor R A) :
    2 ≤ f.1.natDegree := by
  apply two_le_natDegree_of_factorSupport_nonempty hcop hp hinj hA hrow
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  exact hne ((factorSupport_eq_empty_iff hcop hp hinj hA f).mp hempty)

/-- **Blank-exclusion lemma**: if `f.1.natDegree ≤ 4`, then no index in `factorSupport f`
can be a blank entry (`4 < orderOf`), and every active index has exact order equal to `r.entry i`.
Note that blank entries are excluded purely from divisibility `orderOf ∣ natDegree ≤ 4`
before any comparison with `r.entry`. -/
theorem entry_le_four_and_orderOf_eq_of_natDegree_le_four {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {f : SimpleSplit.Divisor (ZMod R) A} (hdeg : f.1.natDegree ≤ 4)
    {i : Fin 6} (hi : i ∈ factorSupport hcop hp hA f) :
    r.entry i ≤ 4 ∧ orderOf (R : ZMod (p i)) = r.entry i := by
  have hdvd : orderOf (R : ZMod (p i)) ∣ f.1.natDegree := by
    rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA f]
    exact Finset.dvd_lcm hi
  have hord_le : orderOf (R : ZMod (p i)) ≤ 4 :=
    le_trans (Nat.le_of_dvd (natDegree_pos_of_divisor f) hdvd) hdeg
  have hspec := hrow i
  by_cases hle : r.entry i ≤ 4
  · simp only [hle, ↓reduceIte] at hspec
    exact ⟨hle, hspec⟩
  · simp only [hle, ↓reduceIte] at hspec
    omega

/-- If `f.1.natDegree ≤ 4`, its actual degree equals the table `lcm` on its support and its
canonical support code belongs to `F5OrbitPolynomial.supports r.table`. -/
theorem supportCode_mem_supports_of_natDegree_le_four {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {f : SimpleSplit.Divisor (ZMod R) A} (hdeg : f.1.natDegree ≤ 4) :
    supportCode (factorSupport hcop hp hA f) ∈ r.supports ∧
      f.1.natDegree = (factorSupport hcop hp hA f).lcm r.entry := by
  have hlcm : f.1.natDegree = (factorSupport hcop hp hA f).lcm r.entry := by
    rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA f]
    refine Finset.lcm_congr rfl ?_
    intro i hi
    exact (entry_le_four_and_orderOf_eq_of_natDegree_le_four hcop hp hinj hA hrow hdeg hi).2
  refine ⟨?_, hlcm⟩
  rw [supportCode_mem_supports_iff]
  refine ⟨?_, hlcm ▸ hdeg⟩
  intro i hi
  exact (entry_le_four_and_orderOf_eq_of_natDegree_le_four hcop hp hinj hA hrow hdeg hi).1

/-- Conversely, if `supportCode (factorSupport f) ∈ r.supports`, then all active indices are
non-blank, `f.1.natDegree = (factorSupport f).lcm r.entry`, and `f.1.natDegree ≤ 4`. -/
theorem natDegree_eq_lcm_entry_and_le_four_of_mem_supports {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {f : SimpleSplit.Divisor (ZMod R) A}
    (hmem : supportCode (factorSupport hcop hp hA f) ∈ r.supports) :
    f.1.natDegree = (factorSupport hcop hp hA f).lcm r.entry ∧ f.1.natDegree ≤ 4 := by
  obtain ⟨hall, hlcm_le⟩ := (supportCode_mem_supports_iff r _).mp hmem
  have hlcm : f.1.natDegree = (factorSupport hcop hp hA f).lcm r.entry := by
    rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA f]
    refine Finset.lcm_congr rfl ?_
    intro i hi
    have hle := hall i hi
    have hspec := hrow i
    simpa [hle] using hspec
  exact ⟨hlcm, hlcm ▸ hlcm_le⟩

/-- Exact characterization of degree-2 factors across the three F5 rows:
a factor has degree `2` iff `r = .row1` and `factorSupport f = {0}`. -/
theorem natDegree_eq_two_iff {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    (f : SimpleSplit.Divisor (ZMod R) A) :
    f.1.natDegree = 2 ↔ r = .row1 ∧ factorSupport hcop hp hA f = {0} := by
  constructor
  · intro h2
    obtain ⟨hmem, hlcm⟩ := supportCode_mem_supports_of_natDegree_le_four
      hcop hp hinj hA hrow (by omega : f.1.natDegree ≤ 4)
    exact (mem_supports_and_lcm_eq_two_iff r _).mp ⟨hmem, hlcm.symm.trans h2⟩
  · rintro ⟨rfl, hsupp⟩
    have hmem : supportCode (factorSupport hcop hp hA f) ∈ F5Row.row1.supports := by
      rw [hsupp, supportCode_singleton_zero]
      exact singleton_zero_mem_row1_supports
    have hlcm := (natDegree_eq_lcm_entry_and_le_four_of_mem_supports
      hcop hp hinj hA hrow hmem).1
    rw [hlcm, hsupp]
    rw [finset_lcm_eq_codeLcm]
    decide

/-- Mixed 2+3 is impossible in degree ≤ 4: any factor supporting both an order-2 actor and an
order-3 actor has degree divisible by `6`, hence `> 4`. -/
theorem mixed_two_three_natDegree_gt_four
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i)
    {f : SimpleSplit.Divisor (ZMod R) A} {i j : Fin 6}
    (hi : i ∈ factorSupport hcop hp hA f) (hj : j ∈ factorSupport hcop hp hA f)
    (hord_i : orderOf (R : ZMod (p i)) = 2) (hord_j : orderOf (R : ZMod (p j)) = 3) :
    4 < f.1.natDegree := by
  have h2 : 2 ∣ f.1.natDegree := by
    rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA f, ← hord_i]
    exact Finset.dvd_lcm hi
  have h3 : 3 ∣ f.1.natDegree := by
    rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA f, ← hord_j]
    exact Finset.dvd_lcm hj
  have h6 : 6 ∣ f.1.natDegree := by
    have hcop23 : Nat.Coprime 2 3 := by decide
    exact hcop23.mul_dvd_of_dvd_of_dvd h2 h3
  have hle : 6 ≤ f.1.natDegree := Nat.le_of_dvd (natDegree_pos_of_divisor f) h6
  omega

/-- Mixed 3+4 is impossible in degree ≤ 4: any factor supporting both an order-3 actor and an
order-4 actor has degree divisible by `12`, hence `> 4`. -/
theorem mixed_three_four_natDegree_gt_four
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i)
    {f : SimpleSplit.Divisor (ZMod R) A} {i j : Fin 6}
    (hi : i ∈ factorSupport hcop hp hA f) (hj : j ∈ factorSupport hcop hp hA f)
    (hord_i : orderOf (R : ZMod (p i)) = 3) (hord_j : orderOf (R : ZMod (p j)) = 4) :
    4 < f.1.natDegree := by
  have h3 : 3 ∣ f.1.natDegree := by
    rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA f, ← hord_i]
    exact Finset.dvd_lcm hi
  have h4 : 4 ∣ f.1.natDegree := by
    rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA f, ← hord_j]
    exact Finset.dvd_lcm hj
  have h12 : 12 ∣ f.1.natDegree := by
    have hcop34 : Nat.Coprime 3 4 := by decide
    exact hcop34.mul_dvd_of_dvd_of_dvd h3 h4
  have hle : 12 ≤ f.1.natDegree := Nat.le_of_dvd (natDegree_pos_of_divisor f) h12
  omega

/-- Mixed 2+4 gives a single degree-4 block: in `row1`, any factor with support `{0, 3}`,
`{0, 4}`, or `{0, 3, 4}` has `natDegree = 4`. -/
theorem row1_mixed_two_four_natDegree_eq_four
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp .row1 R p)
    {f : SimpleSplit.Divisor (ZMod R) A}
    (hsupp : factorSupport hcop hp hA f = {0, 3} ∨
      factorSupport hcop hp hA f = {0, 4} ∨
      factorSupport hcop hp hA f = {0, 3, 4}) :
    f.1.natDegree = 4 := by
  rcases hsupp with h | h | h
  · have hmem : supportCode (factorSupport hcop hp hA f) ∈ F5Row.row1.supports := by
      rw [h]; exact row1_mixed_two_four_supports.1.1
    rw [(natDegree_eq_lcm_entry_and_le_four_of_mem_supports hcop hp hinj hA hrow hmem).1, h]
    exact row1_mixed_two_four_supports.1.2
  · have hmem : supportCode (factorSupport hcop hp hA f) ∈ F5Row.row1.supports := by
      rw [h]; exact row1_mixed_two_four_supports.2.1.1
    rw [(natDegree_eq_lcm_entry_and_le_four_of_mem_supports hcop hp hinj hA hrow hmem).1, h]
    exact row1_mixed_two_four_supports.2.1.2
  · have hmem : supportCode (factorSupport hcop hp hA f) ∈ F5Row.row1.supports := by
      rw [h]; exact row1_mixed_two_four_supports.2.2.1
    rw [(natDegree_eq_lcm_entry_and_le_four_of_mem_supports hcop hp hinj hA hrow hmem).1, h]
    exact row1_mixed_two_four_supports.2.2.2

end SingleFactorLemmas

section ShapeClassification

variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {p : Fin 6 → ℕ}

omit [NeZero A] in
/-- `blockDim` is invariant under list permutation. -/
theorem blockDim_perm {L₁ L₂ : List (SimpleSplit.Divisor (ZMod R) A)}
    (h : L₁.Perm L₂) : blockDim L₁ = blockDim L₂ := by
  unfold blockDim
  exact (h.map _).sum_eq

omit [NeZero A] in
/-- `blockDim` is additive on list append. -/
theorem blockDim_append (L₁ L₂ : List (SimpleSplit.Divisor (ZMod R) A)) :
    blockDim (L₁ ++ L₂) = blockDim L₁ + blockDim L₂ := by
  simp [blockDim]

/-- `blockDim` of `n` copies of `trivialDivisor R A` is `n`. -/
@[simp]
theorem blockDim_replicate_trivialDivisor (n : ℕ) :
    blockDim (List.replicate n (trivialDivisor R A)) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, blockDim_cons, trivialFactor_natDegree, ih]
    omega

/-- Partition a list into moving (`≠ trivialDivisor R A`) and trivial (`= trivialDivisor R A`)
factors (using classical decidability on `Divisor`). -/
private theorem list_perm_moving_append_trivial
    (L : List (SimpleSplit.Divisor (ZMod R) A)) :
    ∃ (M : List (SimpleSplit.Divisor (ZMod R) A)) (k : ℕ),
      (∀ f ∈ M, f ≠ trivialDivisor R A) ∧
      L.Perm (M ++ List.replicate k (trivialDivisor R A)) := by
  classical
  induction L with
  | nil =>
    exact ⟨[], 0, by simp, List.Perm.refl _⟩
  | cons a tl ih =>
    obtain ⟨M, k, hM, hperm⟩ := ih
    by_cases ha : a = trivialDivisor R A
    · refine ⟨M, k + 1, hM, ?_⟩
      subst ha
      have h1 : (trivialDivisor R A :: tl).Perm
          (trivialDivisor R A :: (M ++ List.replicate k (trivialDivisor R A))) :=
        hperm.cons _
      have h2 : (trivialDivisor R A :: (M ++ List.replicate k (trivialDivisor R A))).Perm
          (M ++ (trivialDivisor R A :: List.replicate k (trivialDivisor R A))) :=
        List.perm_middle.symm
      rw [← List.replicate_succ] at h2
      exact h1.trans h2
    · refine ⟨a :: M, k, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hfM
        · exact ha
        · exact hM f hfM
      · exact hperm.cons a

/-- Lower bound `2 * M.length ≤ blockDim M` when every element of `M` is moving. -/
private theorem two_mul_length_le_blockDim_of_moving {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {M : List (SimpleSplit.Divisor (ZMod R) A)}
    (hM : ∀ f ∈ M, f ≠ trivialDivisor R A) :
    2 * M.length ≤ blockDim M := by
  induction M with
  | nil => simp
  | cons f tl ih =>
    have hf : 2 ≤ f.1.natDegree :=
      two_le_natDegree_of_ne_trivialFactor hcop hp hinj hA hrow (hM f (List.mem_cons_self ..))
    have htl : 2 * tl.length ≤ blockDim tl :=
      ih (fun g hg => hM g (List.mem_cons_of_mem f hg))
    simp only [List.length_cons, blockDim_cons]
    omega

/-- Complete exact 4-dimensional shape classification for `L : List (SimpleSplit.Divisor (ZMod R) A)`
with `blockDim L = 4`, in three mutually exclusive cases (0, 1, or 2 moving factors):
1. Zero moving factors: `L.Perm [f0, f0, f0, f0]`.
2. One moving factor `f`: nonempty support, canonical code in `F5OrbitPolynomial.supports r.table`,
   `L.Perm (f :: List.replicate (4 - f.1.natDegree) f0)`.
3. Two moving factors `f, g`: only `row1`, each with actual support `{0}` and `natDegree = 2`,
   `L.Perm [f, g]` (equal or distinct). -/
def IsRowShape (r : F5Row)
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    (L : List (SimpleSplit.Divisor (ZMod R) A)) : Prop :=
  let f0 : SimpleSplit.Divisor (ZMod R) A := trivialDivisor R A
  L.Perm [f0, f0, f0, f0] ∨
  (∃ f : SimpleSplit.Divisor (ZMod R) A,
    (factorSupport hcop hp hA f).Nonempty ∧
    supportCode (factorSupport hcop hp hA f) ∈ r.supports ∧
    L.Perm (f :: List.replicate (4 - f.1.natDegree) f0)) ∨
  (r = .row1 ∧ ∃ f g : SimpleSplit.Divisor (ZMod R) A,
    factorSupport hcop hp hA f = {0} ∧
    factorSupport hcop hp hA g = {0} ∧
    f.1.natDegree = 2 ∧
    g.1.natDegree = 2 ∧
    L.Perm [f, g])

/-- Forward classification: every `L` with `blockDim L = 4` satisfies `IsRowShape`. -/
theorem rowShape_of_blockDim_eq_four {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {L : List (SimpleSplit.Divisor (ZMod R) A)} (hdim : blockDim L = 4) :
    IsRowShape r hcop hp hA L := by
  let f0 : SimpleSplit.Divisor (ZMod R) A := trivialDivisor R A
  obtain ⟨M, k, hM, hperm⟩ := list_perm_moving_append_trivial L
  have hsum : blockDim M + k = 4 := by
    have h1 := blockDim_perm hperm
    rw [hdim, blockDim_append, blockDim_replicate_trivialDivisor] at h1
    exact h1.symm
  have hlen : 2 * M.length ≤ blockDim M :=
    two_mul_length_le_blockDim_of_moving hcop hp hinj hA hrow hM
  have hlen_le : M.length ≤ 2 := by omega
  match M with
  | [] =>
    left
    have hk : k = 4 := by simpa using hsum
    subst hk
    simpa [f0] using hperm
  | [f] =>
    right; left
    have hf_ne : f ≠ f0 := hM f (List.mem_cons_self ..)
    have hf_supp : (factorSupport hcop hp hA f).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hf_ne ((factorSupport_eq_empty_iff hcop hp hinj hA f).mp hempty)
    have hfk : f.1.natDegree + k = 4 := by simpa [blockDim] using hsum
    have hf_le : f.1.natDegree ≤ 4 := by omega
    have hk_eq : k = 4 - f.1.natDegree := by omega
    have hmem : supportCode (factorSupport hcop hp hA f) ∈ r.supports :=
      (supportCode_mem_supports_of_natDegree_le_four hcop hp hinj hA hrow hf_le).1
    refine ⟨f, hf_supp, hmem, ?_⟩
    subst hk_eq
    simpa [f0] using hperm
  | [f, g] =>
    right; right
    have hf_ne : f ≠ f0 := hM f (by simp)
    have hg_ne : g ≠ f0 := hM g (by simp)
    have hf2 : 2 ≤ f.1.natDegree :=
      two_le_natDegree_of_ne_trivialFactor hcop hp hinj hA hrow hf_ne
    have hg2 : 2 ≤ g.1.natDegree :=
      two_le_natDegree_of_ne_trivialFactor hcop hp hinj hA hrow hg_ne
    have hfgk : f.1.natDegree + g.1.natDegree + k = 4 := by
      simpa [blockDim, Nat.add_assoc] using hsum
    have hdeg_f : f.1.natDegree = 2 := by omega
    have hdeg_g : g.1.natDegree = 2 := by omega
    have hk0 : k = 0 := by omega
    obtain ⟨hr1, hsf⟩ := (natDegree_eq_two_iff hcop hp hinj hA hrow f).mp hdeg_f
    obtain ⟨_, hsg⟩ := (natDegree_eq_two_iff hcop hp hinj hA hrow g).mp hdeg_g
    refine ⟨hr1, f, g, hsf, hsg, hdeg_f, hdeg_g, ?_⟩
    subst hk0
    simpa using hperm
  | _ :: _ :: _ :: _ =>
    simp at hlen_le

/-- Converse dimension for Case 1 (zero moving factors). -/
theorem blockDim_eq_four_of_zero_moving
    {L : List (SimpleSplit.Divisor (ZMod R) A)}
    (hperm : L.Perm [trivialDivisor R A, trivialDivisor R A, trivialDivisor R A, trivialDivisor R A]) :
    blockDim L = 4 := by
  rw [blockDim_perm hperm]
  have h4 : [trivialDivisor R A, trivialDivisor R A, trivialDivisor R A, trivialDivisor R A] =
      List.replicate 4 (trivialDivisor R A) := rfl
  rw [h4, blockDim_replicate_trivialDivisor]

/-- Converse dimension for Case 2 (one moving factor). -/
theorem blockDim_eq_four_of_one_moving {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {L : List (SimpleSplit.Divisor (ZMod R) A)} {f : SimpleSplit.Divisor (ZMod R) A}
    (hmem : supportCode (factorSupport hcop hp hA f) ∈ r.supports)
    (hperm : L.Perm (f :: List.replicate (4 - f.1.natDegree) (trivialDivisor R A))) :
    blockDim L = 4 := by
  have hle : f.1.natDegree ≤ 4 :=
    (natDegree_eq_lcm_entry_and_le_four_of_mem_supports hcop hp hinj hA hrow hmem).2
  rw [blockDim_perm hperm, blockDim_cons, blockDim_replicate_trivialDivisor]
  omega

/-- Converse dimension for Case 3 (two moving factors in `row1` with support `{0}`). -/
theorem blockDim_eq_four_of_two_moving
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp .row1 R p)
    {L : List (SimpleSplit.Divisor (ZMod R) A)} {f g : SimpleSplit.Divisor (ZMod R) A}
    (hsf : factorSupport hcop hp hA f = {0}) (hsg : factorSupport hcop hp hA g = {0})
    (hperm : L.Perm [f, g]) :
    blockDim L = 4 := by
  have hdeg_f : f.1.natDegree = 2 :=
    (natDegree_eq_two_iff hcop hp hinj hA hrow f).mpr ⟨rfl, hsf⟩
  have hdeg_g : g.1.natDegree = 2 :=
    (natDegree_eq_two_iff hcop hp hinj hA hrow g).mpr ⟨rfl, hsg⟩
  rw [blockDim_perm hperm]
  simp [hdeg_f, hdeg_g]

/-- Combined converse: every `L` satisfying `IsRowShape` has `blockDim L = 4`. -/
theorem blockDim_eq_four_of_rowShape {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {L : List (SimpleSplit.Divisor (ZMod R) A)}
    (hshape : IsRowShape r hcop hp hA L) :
    blockDim L = 4 := by
  rcases hshape with h0 | ⟨f, _, hmem, hperm⟩ | ⟨rfl, f, g, hsf, hsg, _, _, hperm⟩
  · exact blockDim_eq_four_of_zero_moving h0
  · exact blockDim_eq_four_of_one_moving hcop hp hinj hA hrow hmem hperm
  · exact blockDim_eq_four_of_two_moving hcop hp hinj hA hrow hsf hsg hperm

/-- Complete biconditional characterization of `blockDim L = 4`. -/
theorem blockDim_eq_four_iff_rowShape {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    (L : List (SimpleSplit.Divisor (ZMod R) A)) :
    blockDim L = 4 ↔ IsRowShape r hcop hp hA L :=
  ⟨rowShape_of_blockDim_eq_four hcop hp hinj hA hrow,
   blockDim_eq_four_of_rowShape hcop hp hinj hA hrow⟩

/-- Degree-3 and degree-4 factors are uniquely moving in any `blockDim L = 4` list:
if `f ∈ L` has `f.1.natDegree = 3` (resp. `4`), then `L.Perm [f, f0]` (resp. `L.Perm [f]`). -/
theorem degree_three_or_four_uniquely_moving {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {L : List (SimpleSplit.Divisor (ZMod R) A)} (hdim : blockDim L = 4)
    {f : SimpleSplit.Divisor (ZMod R) A} (hfL : f ∈ L)
    (hfdeg : f.1.natDegree = 3 ∨ f.1.natDegree = 4) :
    L.Perm (f :: List.replicate (4 - f.1.natDegree) (trivialDivisor R A)) := by
  have hshape := rowShape_of_blockDim_eq_four hcop hp hinj hA hrow hdim
  rcases hshape with h0 | ⟨g, _, _, hperm⟩ | ⟨_, g₁, g₂, _, _, hg₁, hg₂, hperm⟩
  · have hmem := h0.subset hfL
    have : f = trivialDivisor R A := by simpa using hmem
    subst this
    rw [trivialFactor_natDegree] at hfdeg
    omega
  · have hmem := hperm.subset hfL
    rcases List.mem_cons.mp hmem with rfl | hrep
    · exact hperm
    · have : f = trivialDivisor R A := List.eq_of_mem_replicate hrep
      subst this
      rw [trivialFactor_natDegree] at hfdeg
      omega
  · have hmem := hperm.subset hfL
    have : f = g₁ ∨ f = g₂ := by simpa using hmem
    rcases this with rfl | rfl <;> omega

/-- Multiset-level shape classification for `m : Multiset (SimpleSplit.Divisor (ZMod R) A)`
with `BlockInvariant.multisetDim m = 4`. -/
theorem multisetDim_eq_four_iff {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    (m : Multiset (SimpleSplit.Divisor (ZMod R) A)) :
    multisetDim m = 4 ↔
      let f0 : SimpleSplit.Divisor (ZMod R) A := trivialDivisor R A
      m = ({f0, f0, f0, f0} : Multiset (SimpleSplit.Divisor (ZMod R) A)) ∨
      (∃ f : SimpleSplit.Divisor (ZMod R) A,
        (factorSupport hcop hp hA f).Nonempty ∧
        supportCode (factorSupport hcop hp hA f) ∈ r.supports ∧
        m = f ::ₘ Multiset.replicate (4 - f.1.natDegree) f0) ∨
      (r = .row1 ∧ ∃ f g : SimpleSplit.Divisor (ZMod R) A,
        factorSupport hcop hp hA f = {0} ∧
        factorSupport hcop hp hA g = {0} ∧
        f.1.natDegree = 2 ∧
        g.1.natDegree = 2 ∧
        m = ({f, g} : Multiset (SimpleSplit.Divisor (ZMod R) A))) := by
  induction m using Quotient.inductionOn with
  | _ L =>
    change multisetDim (L : Multiset (SimpleSplit.Divisor (ZMod R) A)) = 4 ↔ _
    rw [multisetDim_coe, blockDim_eq_four_iff_rowShape hcop hp hinj hA hrow L]
    unfold IsRowShape
    constructor
    · rintro (h0 | ⟨f, hne, hmem, hperm⟩ | ⟨hr1, f, g, hsf, hsg, hdf, hdg, hperm⟩)
      · left
        exact Multiset.coe_eq_coe.mpr h0
      · right; left
        refine ⟨f, hne, hmem, ?_⟩
        exact Multiset.coe_eq_coe.mpr hperm
      · right; right
        exact ⟨hr1, f, g, hsf, hsg, hdf, hdg, Multiset.coe_eq_coe.mpr hperm⟩
    · rintro (h0 | ⟨f, hne, hmem, hperm⟩ | ⟨hr1, f, g, hsf, hsg, hdf, hdg, hperm⟩)
      · left
        exact Multiset.coe_eq_coe.mp h0
      · right; left
        exact ⟨f, hne, hmem, Multiset.coe_eq_coe.mp hperm⟩
      · right; right
        exact ⟨hr1, f, g, hsf, hsg, hdf, hdg, Multiset.coe_eq_coe.mp hperm⟩

end ShapeClassification

section TotalSupportAndRealization

variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {p : Fin 6 → ℕ}

/-- Total active actor support of a factor list `L` (union of all factor supports in `L`). -/
noncomputable def totalSupport
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    (L : List (SimpleSplit.Divisor (ZMod R) A)) : Finset (Fin 6) :=
  L.foldr (fun f acc => factorSupport hcop hp hA f ∪ acc) ∅

@[simp]
theorem totalSupport_nil
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i) :
    totalSupport hcop hp hA ([] : List (SimpleSplit.Divisor (ZMod R) A)) = ∅ :=
  rfl

@[simp]
theorem totalSupport_cons
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    (f : SimpleSplit.Divisor (ZMod R) A) (L : List (SimpleSplit.Divisor (ZMod R) A)) :
    totalSupport hcop hp hA (f :: L) = factorSupport hcop hp hA f ∪ totalSupport hcop hp hA L :=
  rfl

theorem totalSupport_perm
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    {L₁ L₂ : List (SimpleSplit.Divisor (ZMod R) A)} (h : L₁.Perm L₂) :
    totalSupport hcop hp hA L₁ = totalSupport hcop hp hA L₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y L =>
    simp only [totalSupport_cons]
    rw [← Finset.union_assoc, Finset.union_comm (factorSupport hcop hp hA y), Finset.union_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp]
theorem totalSupport_replicate_trivialDivisor
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i) (n : ℕ) :
    totalSupport hcop hp hA (List.replicate n (trivialDivisor R A)) = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, totalSupport_cons, trivialDivisor, factorSupport_trivialFactor, ih,
      Finset.empty_union]

/-- Forward total-support theorem: for any `L` with `blockDim L = 4`, the canonical sorted code
of `totalSupport L` belongs to the exact A2 table `F5OrbitPolynomial.supports r.table`. -/
theorem totalSupport_mem_supports_of_blockDim_eq_four {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {L : List (SimpleSplit.Divisor (ZMod R) A)} (hdim : blockDim L = 4) :
    supportCode (totalSupport hcop hp hA L) ∈ r.supports := by
  have hshape := rowShape_of_blockDim_eq_four hcop hp hinj hA hrow hdim
  rcases hshape with h0 | ⟨f, _, hmem, hperm⟩ | ⟨rfl, f, g, hsf, hsg, _, _, hperm⟩
  · rw [totalSupport_perm hcop hp hA h0]
    have h4 : [trivialDivisor R A, trivialDivisor R A, trivialDivisor R A, trivialDivisor R A] =
        List.replicate 4 (trivialDivisor R A) := rfl
    rw [h4, totalSupport_replicate_trivialDivisor, supportCode_empty]
    exact nil_mem_supports r
  · rw [totalSupport_perm hcop hp hA hperm, totalSupport_cons,
      totalSupport_replicate_trivialDivisor, Finset.union_empty]
    exact hmem
  · rw [totalSupport_perm hcop hp hA hperm]
    simp only [totalSupport_cons, totalSupport_nil, hsf, hsg, Finset.union_empty, Finset.union_idempotent]
    rw [supportCode_singleton_zero]
    exact singleton_zero_mem_row1_supports

/-- Converse realization theorem: every support code `c ∈ F5OrbitPolynomial.supports r.table`
(including `[]` via `[f0, f0, f0, f0]`) is realized as `supportCode (totalSupport L)` for an
actual factor list `L` with `blockDim L = 4`, constructed via `FactorSupport.factorOfSupport`
(and equally available via `FactorSupport.factorSupport_surjective`). -/
theorem exists_blockDim_eq_four_with_totalSupport {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {c : F5OrbitPolynomial.Support} (hc : c ∈ r.supports) :
    ∃ L : List (SimpleSplit.Divisor (ZMod R) A),
      blockDim L = 4 ∧ supportCode (totalSupport hcop hp hA L) = c := by
  let S := supportOfCode c
  have hcodeS : supportCode S = c := supportCode_supportOfCode_of_mem_supports r hc
  by_cases hnil : c = []
  · subst hnil
    refine ⟨[trivialDivisor R A, trivialDivisor R A, trivialDivisor R A, trivialDivisor R A],
      blockDim_eq_four_of_zero_moving (List.Perm.refl _), ?_⟩
    have h4 : [trivialDivisor R A, trivialDivisor R A, trivialDivisor R A, trivialDivisor R A] =
        List.replicate 4 (trivialDivisor R A) := rfl
    rw [h4, totalSupport_replicate_trivialDivisor, supportCode_empty]
  · let f : SimpleSplit.Divisor (ZMod R) A := factorOfSupport hcop hp hinj hA S
    have hsf : factorSupport hcop hp hA f = S := factorSupport_factorOfSupport hcop hp hinj hA S
    have hmem : supportCode (factorSupport hcop hp hA f) ∈ r.supports := by
      rw [hsf, hcodeS]
      exact hc
    refine ⟨f :: List.replicate (4 - f.1.natDegree) (trivialDivisor R A),
      blockDim_eq_four_of_one_moving hcop hp hinj hA hrow hmem (List.Perm.refl _), ?_⟩
    rw [totalSupport_cons, totalSupport_replicate_trivialDivisor, Finset.union_empty, hsf, hcodeS]

/-- Equivalent realization using `FactorSupport.factorSupport_surjective` directly. -/
theorem exists_blockDim_eq_four_of_surjective {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    {S : Finset (Fin 6)} (hS : supportCode S ∈ r.supports) :
    ∃ L : List (SimpleSplit.Divisor (ZMod R) A),
      blockDim L = 4 ∧ totalSupport hcop hp hA L = S := by
  obtain ⟨f', hsf⟩ := factorSupport_surjective hcop hp hinj hA S
  let f : SimpleSplit.Divisor (ZMod R) A := f'
  have hsf' : factorSupport hcop hp hA f = S := hsf
  have hmem : supportCode (factorSupport hcop hp hA f) ∈ r.supports := hsf' ▸ hS
  refine ⟨f :: List.replicate (4 - f.1.natDegree) (trivialDivisor R A),
    blockDim_eq_four_of_one_moving hcop hp hinj hA hrow hmem (List.Perm.refl _), ?_⟩
  rw [totalSupport_cons, totalSupport_replicate_trivialDivisor, Finset.union_empty, hsf']

/-- Exact image equality: a code `c` belongs to `F5OrbitPolynomial.supports r.table` iff it is
the canonical total-support code of some actual 4-dimensional factor list `L`. -/
theorem mem_supports_iff_exists_blockDim_eq_four {r : F5Row}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hrow : RowOrderHyp r R p)
    (c : F5OrbitPolynomial.Support) :
    c ∈ r.supports ↔
      ∃ L : List (SimpleSplit.Divisor (ZMod R) A),
        blockDim L = 4 ∧ supportCode (totalSupport hcop hp hA L) = c := by
  constructor
  · exact exists_blockDim_eq_four_with_totalSupport hcop hp hinj hA hrow
  · rintro ⟨L, hdim, rfl⟩
    exact totalSupport_mem_supports_of_blockDim_eq_four hcop hp hinj hA hrow hdim

end TotalSupportAndRealization

end Kourovka.A8.RowShapes
