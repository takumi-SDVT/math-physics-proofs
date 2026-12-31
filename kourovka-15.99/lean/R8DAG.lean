module
public import Init
@[expose] public section
/-
  R8DAG.lean — Sound arithmetic certificate block checker for the R8 recurrence.
  Lean 4.35.0, pure Init (no Mathlib, no native_decide, no sorry, no custom axioms).

  Scope: Arithmetic reachability only (PairReach / ValueReach).
  Group-theoretic interpretation of low-rank forest pairs and terminal values
  is explicitly out of scope and is NOT assumed or axiomatized here.
-/

namespace R8DAG

/-- Low-rank forest pair reachability under the R8 arithmetic recurrence. -/
inductive PairReach : Nat → Nat → Prop where
  | base : PairReach 1 1
  | t1   : PairReach f g → PairReach g (f + g)
  | t2   : PairReach f g → PairReach (f + g) (3 * f + g)
  | mul  : PairReach f₁ g₁ → PairReach f₂ g₂ → PairReach (f₁ * f₂) (g₁ * g₂)

/-- Realized value reachability under the R8 arithmetic recurrence. -/
inductive ValueReach : Nat → Prop where
  | ofPair : PairReach f g → ValueReach f
  | term5  : PairReach f g → ValueReach (4 * f + g)
  | term15 : PairReach f g → ValueReach (14 * f + g)
  | mul    : ValueReach u → ValueReach v → ValueReach (u * v)

/-- Certified table entry `(a, b)`.
    Tag discipline: `b > 0` represents a low-rank pair `(a, b)`;
    `b = 0` represents a terminal/product-only value `a`. -/
structure Entry where
  a : Nat
  b : Nat
  deriving Repr, DecidableEq

/-- A single DAG instruction row `(op, x, y, a, b)`. -/
structure Row where
  op : Nat
  x  : Nat
  y  : Nat
  a  : Nat
  b  : Nat
  deriving Repr, DecidableEq

/-- Extract the `(a, b)` entry produced by a row. -/
@[inline] def Row.toEntry (r : Row) : Entry := ⟨r.a, r.b⟩

/-- Soundness predicate for a table entry enforcing pair vs. terminal tags:
    - If `e.b > 0`, then `PairReach e.a e.b` holds (and hence `ValueReach e.a`).
    - If `e.b = 0`, then ONLY `ValueReach e.a` holds; it cannot serve as a pair. -/
def EntrySound (e : Entry) : Prop :=
  if e.b > 0 then PairReach e.a e.b else ValueReach e.a

theorem EntrySound.pairReach {e : Entry} (h : EntrySound e) (hb : e.b > 0) :
    PairReach e.a e.b := by
  unfold EntrySound at h
  simp only [hb, ↓reduceIte] at h
  exact h

theorem EntrySound.valueReach {e : Entry} (h : EntrySound e) : ValueReach e.a := by
  unfold EntrySound at h
  by_cases hb : e.b > 0
  · simp only [hb, ↓reduceIte] at h
    exact ValueReach.ofPair h
  · simp only [hb, ↓reduceIte] at h
    exact h

theorem EntrySound.ofPairReach {a b : Nat} (hb : b > 0) (hp : PairReach a b) :
    EntrySound ⟨a, b⟩ := by
  unfold EntrySound
  simp only [hb, ↓reduceIte]
  exact hp

theorem EntrySound.ofTerminal {a : Nat} (hv : ValueReach a) :
    EntrySound ⟨a, 0⟩ := by
  unfold EntrySound
  simp only [Nat.lt_irrefl, ↓reduceIte]
  exact hv

/-- Check a single row `r` against an entry lookup `get` with strict earlier
    reference bound `limit` (`r.x < limit` and `r.y < limit` for `op ≠ 0`).
    Enforces exact opcode set `{0, 1, 2, 3, 4, 5, 15}`, pair/terminal tags,
    positivity/ordering (`a > 0` and `b = 0 ∨ b ≥ a`), and exact arithmetic. -/
def checkRowAt (get : Nat → Option Entry) (limit : Nat) (r : Row) : Bool :=
  match r.op with
  | 0 =>
    (r.x == 0) && (r.y == 0) && (r.a == 1) && (r.b == 1)
  | op =>
    if decide (r.x < limit) && decide (r.y < limit) && decide (r.a > 0) then
      match get r.x, get r.y with
      | some ex, some ey =>
        match op with
        | 1 =>
          decide (ex.b > 0) && decide (r.b > 0) && decide (r.b ≥ r.a) &&
          (r.a == ex.b) && (r.b == ex.a + ex.b)
        | 2 =>
          decide (ex.b > 0) && decide (r.b > 0) && decide (r.b ≥ r.a) &&
          (r.a == ex.a + ex.b) && (r.b == 3 * ex.a + ex.b)
        | 3 =>
          decide (ex.b > 0) && decide (ey.b > 0) && decide (r.b > 0) && decide (r.b ≥ r.a) &&
          (r.a == ex.a * ey.a) && (r.b == ex.b * ey.b)
        | 4 =>
          (r.b == 0) && (r.a == ex.a * ey.a)
        | 5 =>
          decide (ex.b > 0) && (r.b == 0) && (r.a == 4 * ex.a + ex.b)
        | 15 =>
          decide (ex.b > 0) && (r.b == 0) && (r.a == 14 * ex.a + ex.b)
        | _ => false
      | _, _ => false
    else
      false

/-- Soundness of checking a single row given that all strictly earlier entries
    (`idx < limit`) returned by `get` satisfy `EntrySound`. -/
theorem checkRowAt_sound
    (get : Nat → Option Entry) (limit : Nat) (r : Row)
    (hget : ∀ idx, idx < limit → ∀ e, get idx = some e → EntrySound e)
    (hok : checkRowAt get limit r = true) :
    EntrySound r.toEntry := by
  unfold checkRowAt at hok
  cases hop : r.op with
  | zero =>
    rw [hop] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨_, _⟩, ha⟩, hb⟩
    show EntrySound ⟨r.a, r.b⟩
    rw [ha, hb]
    exact EntrySound.ofPairReach (by decide) PairReach.base
  | succ n =>
    rw [hop] at hok
    cases hcond : (decide (r.x < limit) && decide (r.y < limit) && decide (r.a > 0)) with
    | false =>
      rw [hcond] at hok
      simp at hok
    | true =>
      rw [hcond] at hok
      simp only [↓reduceIte] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hxlt, hylt⟩, _⟩
      cases hgx : get r.x with
      | none =>
        rw [hgx] at hok
        simp at hok
      | some ex =>
        cases hgy : get r.y with
        | none =>
          rw [hgx, hgy] at hok
          simp at hok
        | some ey =>
          rw [hgx, hgy] at hok
          dsimp only at hok
          have hex : EntrySound ex := hget r.x hxlt ex hgx
          have hey : EntrySound ey := hget r.y hylt ey hgy
          match n, hok with
          | 0, hok =>
            -- op = 1 (T1)
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
            rcases hok with ⟨⟨⟨⟨hex_b, hrb⟩, _⟩, ha⟩, hb⟩
            have hpx : PairReach ex.a ex.b := hex.pairReach hex_b
            show EntrySound ⟨r.a, r.b⟩
            rw [ha, hb]
            exact EntrySound.ofPairReach (by rw [← hb]; exact hrb) (PairReach.t1 hpx)
          | 1, hok =>
            -- op = 2 (T2)
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
            rcases hok with ⟨⟨⟨⟨hex_b, hrb⟩, _⟩, ha⟩, hb⟩
            have hpx : PairReach ex.a ex.b := hex.pairReach hex_b
            show EntrySound ⟨r.a, r.b⟩
            rw [ha, hb]
            exact EntrySound.ofPairReach (by rw [← hb]; exact hrb) (PairReach.t2 hpx)
          | 2, hok =>
            -- op = 3 (componentwise pair product)
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
            rcases hok with ⟨⟨⟨⟨⟨hex_b, hey_b⟩, hrb⟩, _⟩, ha⟩, hb⟩
            have hpx : PairReach ex.a ex.b := hex.pairReach hex_b
            have hpy : PairReach ey.a ey.b := hey.pairReach hey_b
            show EntrySound ⟨r.a, r.b⟩
            rw [ha, hb]
            exact EntrySound.ofPairReach (by rw [← hb]; exact hrb) (PairReach.mul hpx hpy)
          | 3, hok =>
            -- op = 4 (value product -> terminal)
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            rcases hok with ⟨hb0, ha⟩
            show EntrySound ⟨r.a, r.b⟩
            rw [ha, hb0]
            exact EntrySound.ofTerminal (ValueReach.mul hex.valueReach hey.valueReach)
          | 4, hok =>
            -- op = 5 (terminal weight 5)
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
            rcases hok with ⟨⟨hex_b, hb0⟩, ha⟩
            have hpx : PairReach ex.a ex.b := hex.pairReach hex_b
            show EntrySound ⟨r.a, r.b⟩
            rw [ha, hb0]
            exact EntrySound.ofTerminal (ValueReach.term5 hpx)
          | 14, hok =>
            -- op = 15 (terminal weight 15)
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
            rcases hok with ⟨⟨hex_b, hb0⟩, ha⟩
            have hpx : PairReach ex.a ex.b := hex.pairReach hex_b
            show EntrySound ⟨r.a, r.b⟩
            rw [ha, hb0]
            exact EntrySound.ofTerminal (ValueReach.term15 hpx)

/-- Local combined entry table: imported dependencies followed by block rows. -/
def blockTable (deps : List Entry) (rows : List Row) : List Entry :=
  deps ++ rows.map Row.toEntry

/-- Direct index lookup into `deps` (indices `0 .. deps.length - 1`) and
    `rows` (indices `deps.length .. deps.length + rows.length - 1`). -/
def lookupBlock (deps : List Entry) (rows : List Row) (idx : Nat) : Option Entry :=
  if idx < deps.length then
    deps[idx]?
  else
    (rows[idx - deps.length]?).map Row.toEntry

theorem lookupBlock_eq_getElem? (deps : List Entry) (rows : List Row) (idx : Nat) :
    lookupBlock deps rows idx = (blockTable deps rows)[idx]? := by
  unfold lookupBlock blockTable
  by_cases h : idx < deps.length
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_left h]
  · simp only [h, ↓reduceIte]
    have hge : deps.length ≤ idx := Nat.le_of_not_lt h
    rw [List.getElem?_append_right hge, List.getElem?_map]

/-- Recursive block checker scanning rows from offset `i`. -/
def checkBlockAux (deps : List Entry) (allRows : List Row) : Nat → List Row → Bool
  | _, [] => true
  | i, r :: rest =>
    checkRowAt (lookupBlock deps allRows) (deps.length + i) r &&
    checkBlockAux deps allRows (i + 1) rest

/-- Checked block evaluator over a local dependency table `deps` and block `rows`. -/
def checkBlock (deps : List Entry) (rows : List Row) : Bool :=
  checkBlockAux deps rows 0 rows

private theorem checkBlockAux_sound_aux
    (deps : List Entry) (allRows : List Row) :
    ∀ (rest : List Row) (i : Nat),
      (∀ k, k < rest.length → allRows[i + k]? = rest[k]?) →
      (∀ idx, idx < deps.length + i →
        ∀ e, lookupBlock deps allRows idx = some e → EntrySound e) →
      checkBlockAux deps allRows i rest = true →
      ∀ idx, idx < deps.length + (i + rest.length) →
        ∀ e, lookupBlock deps allRows idx = some e → EntrySound e
  | [], i, _, hpre, _, idx, hlt, e, hget => by
    simp only [List.length_nil, Nat.add_zero] at hlt
    exact hpre idx hlt e hget
  | r :: rest, i, hslice, hpre, hok, idx, hlt, e, hget => by
    unfold checkBlockAux at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hrow, hrest⟩
    have hr_sound : EntrySound r.toEntry :=
      checkRowAt_sound (lookupBlock deps allRows) (deps.length + i) r hpre hrow
    have hr_at : allRows[i]? = some r := by
      have h0 := hslice 0 (by simp)
      simpa using h0
    have hpre_next : ∀ j, j < deps.length + (i + 1) →
        ∀ e', lookupBlock deps allRows j = some e' → EntrySound e' := by
      intro j hj e' hgj
      by_cases hlt' : j < deps.length + i
      · exact hpre j hlt' e' hgj
      · have hj_eq : j = deps.length + i := by omega
        subst hj_eq
        unfold lookupBlock at hgj
        have hnotlt : ¬ (deps.length + i < deps.length) := by omega
        simp only [hnotlt, ↓reduceIte] at hgj
        have hsub : deps.length + i - deps.length = i := by omega
        rw [hsub, hr_at] at hgj
        simp only [Option.map_some, Option.some.injEq] at hgj
        rw [← hgj]
        exact hr_sound
    have hslice_next : ∀ k, k < rest.length → allRows[(i + 1) + k]? = rest[k]? := by
      intro k hk
      have h1 := hslice (k + 1) (by simp; omega)
      have heq : i + (k + 1) = (i + 1) + k := by omega
      rw [← heq]
      simpa using h1
    have hlt_next : idx < deps.length + ((i + 1) + rest.length) := by
      simp only [List.length_cons] at hlt
      omega
    exact checkBlockAux_sound_aux deps allRows rest (i + 1) hslice_next hpre_next hrest idx hlt_next e hget

/-- Main block soundness theorem:
    If all supplied local dependencies in `deps` satisfy `EntrySound` and
    `checkBlock deps rows = true`, then EVERY entry in `blockTable deps rows`
    (both `deps` and every newly computed row in `rows`) satisfies `EntrySound`. -/
theorem checkBlock_table_sound
    (deps : List Entry) (rows : List Row)
    (hdeps : ∀ e ∈ deps, EntrySound e)
    (hok : checkBlock deps rows = true) :
    ∀ (idx : Nat) (e : Entry), (blockTable deps rows)[idx]? = some e → EntrySound e := by
  intro idx e hget
  have hlt : idx < deps.length + (0 + rows.length) := by
    have hlen : idx < (blockTable deps rows).length := by
      cases Nat.lt_or_ge idx (blockTable deps rows).length with
      | inl h => exact h
      | inr hge =>
        have hnone : (blockTable deps rows)[idx]? = none :=
          List.getElem?_eq_none hge
        rw [hnone] at hget
        contradiction
    unfold blockTable at hlen
    simp only [List.length_append, List.length_map] at hlen
    omega
  have hpre0 : ∀ j, j < deps.length + 0 →
      ∀ e', lookupBlock deps rows j = some e' → EntrySound e' := by
    intro j hj e' hgj
    have hj' : j < deps.length := by omega
    unfold lookupBlock at hgj
    simp only [hj', ↓reduceIte] at hgj
    have hmem : e' ∈ deps := List.mem_of_getElem? hgj
    exact hdeps e' hmem
  have hslice0 : ∀ k, k < rows.length → rows[0 + k]? = rows[k]? := by
    intro k _; simp
  have hget' : lookupBlock deps rows idx = some e := by
    rw [lookupBlock_eq_getElem?]
    exact hget
  exact checkBlockAux_sound_aux deps rows rows 0 hslice0 hpre0 hok idx hlt e hget'

/-- Equivalent membership form of `checkBlock_table_sound`. -/
theorem checkBlock_mem_sound
    (deps : List Entry) (rows : List Row)
    (hdeps : ∀ e ∈ deps, EntrySound e)
    (hok : checkBlock deps rows = true) :
    ∀ e ∈ blockTable deps rows, EntrySound e := by
  intro e hmem
  rcases List.getElem_of_mem hmem with ⟨idx, hlt, heq⟩
  have hget : (blockTable deps rows)[idx]? = some e := by
    rw [List.getElem?_eq_getElem hlt, heq]
  exact checkBlock_table_sound deps rows hdeps hok idx e hget

/-- Every newly computed row `rows[i]` in a checked block satisfies `EntrySound`. -/
theorem checkBlock_row_sound
    (deps : List Entry) (rows : List Row)
    (hdeps : ∀ e ∈ deps, EntrySound e)
    (hok : checkBlock deps rows = true)
    (i : Nat) (hi : i < rows.length) :
    EntrySound (rows[i].toEntry) := by
  have hget : (blockTable deps rows)[deps.length + i]? = some (rows[i].toEntry) := by
    unfold blockTable
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    have hsub : deps.length + i - deps.length = i := by omega
    rw [hsub, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  exact checkBlock_table_sound deps rows hdeps hok (deps.length + i) _ hget

/-- Witness checker for a single `(k, idx)` mapping against an entry table. -/
def checkWitness (table : List Entry) (k idx : Nat) : Bool :=
  match table[idx]? with
  | some e => e.a == k
  | none   => false

/-- Soundness of a single witness check: yields `ValueReach k`. -/
theorem checkWitness_sound
    (table : List Entry) (k idx : Nat)
    (htable : ∀ e ∈ table, EntrySound e)
    (hw : checkWitness table k idx = true) :
    ValueReach k := by
  unfold checkWitness at hw
  cases hget : table[idx]? with
  | none =>
    rw [hget] at hw
    contradiction
  | some e =>
    rw [hget] at hw
    simp only [beq_iff_eq] at hw
    have hsound : EntrySound e := htable e (List.mem_of_getElem? hget)
    rw [← hw]
    exact hsound.valueReach

/-- Batch witness checker for a list of `(k, idx)` pairs. -/
def checkWitnesses (table : List Entry) (wits : List (Nat × Nat)) : Bool :=
  wits.all fun w => checkWitness table w.1 w.2

/-- Soundness of batch witness checking: every `(k, idx)` in `wits` yields `ValueReach k`. -/
theorem checkWitnesses_sound
    (table : List Entry) (wits : List (Nat × Nat))
    (htable : ∀ e ∈ table, EntrySound e)
    (hw : checkWitnesses table wits = true) :
    ∀ w ∈ wits, ValueReach w.1 := by
  intro w hmem
  unfold checkWitnesses at hw
  rw [List.all_eq_true] at hw
  exact checkWitness_sound table w.1 w.2 htable (hw w hmem)

/-- Direct witness theorem for a checked block (combining `checkBlock` and `checkWitness`). -/
theorem block_witness_sound
    (deps : List Entry) (rows : List Row) (k idx : Nat)
    (hdeps : ∀ e ∈ deps, EntrySound e)
    (hok : checkBlock deps rows = true)
    (hw : checkWitness (blockTable deps rows) k idx = true) :
    ValueReach k :=
  checkWitness_sound (blockTable deps rows) k idx
    (checkBlock_mem_sound deps rows hdeps hok) hw

/-!
  ### Local Reindex & Global Topological Assembly Interface

  Two complementary interfaces are provided for assembling later blocks:
  1. **Index-mapped prefix assembly** (`checkDepBinding` + `extendPrefix_sound`):
     Given an already-certified global prefix `prev : List Entry`, a local
     dependency table `deps : List Entry`, and a local-to-global index map
     `depMap : List Nat`, `checkDepBinding prev deps depMap` verifies that
     `depMap.length == deps.length` and every `prev[depMap[j]]? == some deps[j]`
     (preserving both `a` and the pair/terminal tag `b`).
  2. **Modular proof-carrying dependency bundle** (`CertifiedEntry` / `certifiedDeps_sound`):
     For large multi-file DAGs (such as 3.13M rows split into independent Lean
     modules), a later block does NOT need to materialize the entire global prefix
     in memory. Instead, earlier block modules export individual `CertifiedEntry`
     values (`{ entry : Entry // EntrySound entry }`), and the later block passes
     `deps := certDeps.map Subtype.val` with `hdeps := certifiedDeps_sound certDeps`.
-/

/-- A certified entry bundled with its `EntrySound` proof for modular cross-block import. -/
abbrev CertifiedEntry := { e : Entry // EntrySound e }

theorem certifiedDeps_sound (certDeps : List CertifiedEntry) :
    ∀ e ∈ certDeps.map Subtype.val, EntrySound e := by
  intro e hmem
  rcases List.mem_map.mp hmem with ⟨ce, _, rfl⟩
  exact ce.property

/-- Export a certified entry from a checked block at local row index `i`. -/
def exportRow (deps : List Entry) (rows : List Row)
    (hdeps : ∀ e ∈ deps, EntrySound e)
    (hok : checkBlock deps rows = true)
    (i : Nat) (hi : i < rows.length) : CertifiedEntry :=
  ⟨rows[i].toEntry, checkBlock_row_sound deps rows hdeps hok i hi⟩

/-- Decidable check that `depMap` binds every local dependency slot in `deps`
    to an exact matching entry `(a, b)` in the certified global prefix `prev`. -/
def checkDepBinding (prev : List Entry) : List Entry → List Nat → Bool
  | [], [] => true
  | d :: ds, g :: gs =>
    (prev[g]? == some d) && checkDepBinding prev ds gs
  | _, _ => false

theorem checkDepBinding_sound (prev : List Entry) :
    ∀ (deps : List Entry) (depMap : List Nat),
      (∀ e ∈ prev, EntrySound e) →
      checkDepBinding prev deps depMap = true →
      ∀ e ∈ deps, EntrySound e
  | [], [], _, _, _, hmem => by cases hmem
  | d :: ds, g :: gs, hprev, hbind, e, hmem => by
    unfold checkDepBinding at hbind
    simp only [Bool.and_eq_true, beq_iff_eq] at hbind
    rcases hbind with ⟨hg, hrest⟩
    cases hmem with
    | head =>
      exact hprev d (List.mem_of_getElem? hg)
    | tail _ htail =>
      exact checkDepBinding_sound prev ds gs hprev hrest e htail
  | _ :: _, [], _, hbind, _, _ => by unfold checkDepBinding at hbind; contradiction
  | [], _ :: _, _, hbind, _, _ => by unfold checkDepBinding at hbind; contradiction

/-- Topological prefix extension: appending a locally checked block whose
    dependencies bind to a certified prefix `prev` yields a certified extended prefix. -/
theorem extendPrefix_sound
    (prev deps : List Entry) (depMap : List Nat) (rows : List Row)
    (hprev : ∀ e ∈ prev, EntrySound e)
    (hbind : checkDepBinding prev deps depMap = true)
    (hok : checkBlock deps rows = true) :
    ∀ e ∈ (prev ++ rows.map Row.toEntry), EntrySound e := by
  have hdeps : ∀ e ∈ deps, EntrySound e :=
    checkDepBinding_sound prev deps depMap hprev hbind
  intro e hmem
  rcases List.mem_append.mp hmem with hp | hr
  · exact hprev e hp
  · have hmem_bt : e ∈ blockTable deps rows := by
      unfold blockTable
      exact List.mem_append_right _ hr
    exact checkBlock_mem_sound deps rows hdeps hok e hmem_bt

end R8DAG
