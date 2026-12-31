import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# S2: the degree-two label orbits

A two-element finset is an unordered pair of distinct labels. Diagonal translation
identifies its orbit with the nonzero difference up to sign. The prime-field
specialization concerns only the regular action on the abstract label group.
-/

namespace F5DegreeTwoOrbit

open scoped Pointwise

variable {H : Type*} [AddCommGroup H]

/-- Nonzero differences of two labels. -/
abbrev Nonzero (H : Type*) [Zero H] := {d : H // d ≠ 0}

def opposite (d : Nonzero H) : Nonzero H :=
  ⟨-d.1, neg_ne_zero.mpr d.2⟩

@[simp] theorem opposite_opposite (d : Nonzero H) : opposite (opposite d) = d :=
  Subtype.ext (neg_neg d.1)

/-- Equality modulo the sign involution. -/
def signSetoid (H : Type*) [AddCommGroup H] : Setoid (Nonzero H) where
  r d e := d = e ∨ d = opposite e
  iseqv := by
    refine ⟨fun d => Or.inl rfl, ?_, ?_⟩
    · intro d e h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (opposite_opposite e).symm
    · intro d e f hde hef
      rcases hde with rfl | rfl
      · exact hef
      · rcases hef with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (opposite_opposite f)

abbrev DifferenceClasses (H : Type*) [AddCommGroup H] := Quotient (signSetoid H)

/-- The fiber of a difference class has one element at a fixed point, and two otherwise. -/
theorem sign_fiber_card [DecidableEq H] (d : Nonzero H) :
    ∃ s : Finset (Nonzero H),
      (∀ e, e ∈ s ↔
        Quotient.mk (signSetoid H) e = Quotient.mk (signSetoid H) d) ∧
      s.card = if d = opposite d then 1 else 2 := by
  refine ⟨{d, opposite d}, ?_, ?_⟩
  · intro e
    rw [Quotient.eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rfl
  · by_cases h : d = opposite d
    · simp [← h]
    · simp [h]

section Translation

variable [DecidableEq H]

/-- The finsets on which the diagonal translation action is restricted. -/
abbrev TwoSubsets (H : Type*) := {s : Finset H // s.card = 2}

instance : AddAction H (TwoSubsets H) where
  vadd g s := ⟨g +ᵥ s.1, (Finset.card_vadd_finset g s.1).trans s.2⟩
  zero_vadd s := Subtype.ext (zero_vadd H s.1)
  add_vadd g h s := Subtype.ext (add_vadd g h s.1)

abbrev PairOrbits (H : Type*) [AddCommGroup H] [DecidableEq H] :=
  Quotient (AddAction.orbitRel H (TwoSubsets H))

private def labelPair (x y : H) (h : x ≠ y) : TwoSubsets H :=
  ⟨{x, y}, Finset.card_pair_eq_two_iff.mpr h⟩

private def normalizedPair (d : Nonzero H) : TwoSubsets H :=
  labelPair 0 d.1 (Ne.symm d.2)

private theorem translate_pair (g x y : H) (h : x ≠ y) :
    (g +ᵥ labelPair x y h : TwoSubsets H).1 = {g + x, g + y} := by
  change g +ᵥ ({x, y} : Finset H) = _
  rw [Finset.vadd_finset_insert, Finset.vadd_finset_singleton]
  rfl

omit [AddCommGroup H] in
private theorem pair_eq_pair {x y u v : H} (hxy : x ≠ y)
    (h : ({x, y} : Finset H) = {u, v}) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hx : x = u ∨ x = v := by
    have hx' : x ∈ ({u, v} : Finset H) := h ▸ Finset.mem_insert_self x {y}
    simpa using hx'
  have hy : y = u ∨ y = v := by
    have hy' : y ∈ ({u, v} : Finset H) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simpa using hy'
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hxy (hx.trans hy.symm)).elim
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exact (hxy (hx.trans hy.symm)).elim

private theorem normalized_orbit_iff (d e : Nonzero H) :
    AddAction.orbitRel H (TwoSubsets H) (normalizedPair d) (normalizedPair e) ↔
      (signSetoid H).r d e := by
  change (∃ g : H, g +ᵥ normalizedPair e = normalizedPair d) ↔
    (d = e ∨ d = opposite e)
  constructor
  · rintro ⟨g, h⟩
    have he : ({g, g + e.1} : Finset H) = {0, d.1} := by
      have hv := congrArg Subtype.val h
      rw [normalizedPair, translate_pair, add_zero] at hv
      exact hv
    have hne : g ≠ g + e.1 := by
      intro h
      exact e.2 (add_left_cancel (show g + e.1 = g + 0 by simpa using h.symm))
    obtain ⟨hg, hge⟩ | ⟨hg, hge⟩ := pair_eq_pair hne he
    · exact Or.inl (Subtype.ext (by simpa [hg] using hge.symm))
    · exact Or.inr (Subtype.ext (eq_neg_iff_add_eq_zero.mpr (hg ▸ hge)))
  · rintro (rfl | rfl)
    · exact ⟨0, zero_vadd H _⟩
    · refine ⟨-e.1, Subtype.ext ?_⟩
      rw [normalizedPair, translate_pair, add_zero, neg_add_cancel]
      exact Finset.pair_comm (-e.1) (0 : H)

private def fromDifference : DifferenceClasses H → PairOrbits H :=
  Quotient.lift
    (fun d => Quotient.mk (AddAction.orbitRel H (TwoSubsets H)) (normalizedPair d))
    (fun d e h => Quotient.sound ((normalized_orbit_iff d e).2 h))

/-- The equivalence sends the class of `d` to the translation orbit of `{0,d}`. -/
noncomputable def differenceEquivPairOrbits : DifferenceClasses H ≃ PairOrbits H :=
  Equiv.ofBijective fromDifference <| by
    constructor
    · intro q r
      refine Quotient.inductionOn₂ q r ?_
      intro d e h
      exact Quotient.sound ((normalized_orbit_iff d e).1 (Quotient.exact h))
    · intro q
      refine Quotient.inductionOn q ?_
      intro s
      obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.2
      have hd : y - x ≠ 0 := by simpa [sub_eq_zero] using hxy.symm
      refine ⟨Quotient.mk (signSetoid H) ⟨y - x, hd⟩, Quotient.sound ?_⟩
      refine ⟨-x, Subtype.ext ?_⟩
      change (-x +ᵥ s.1 : Finset H) = _
      rw [hs]
      change ((-x +ᵥ labelPair x y hxy : TwoSubsets H).1 : Finset H) = _
      rw [translate_pair, neg_add_cancel, neg_add_eq_sub]
      rfl

/-- On a representative, the equivalence is the orbit of the normalized pair. -/
theorem differenceEquivPairOrbits_apply (d : Nonzero H) :
    differenceEquivPairOrbits (Quotient.mk (signSetoid H) d) =
      Quotient.mk (AddAction.orbitRel H (TwoSubsets H))
        ⟨{0, d.1}, Finset.card_pair_eq_two_iff.mpr (Ne.symm d.2)⟩ := rfl

end Translation

section Residues

variable (a : ℕ) (ha : 0 < a)

/-- Every sign class has a unique representative with integer value in `[1,a]`. -/
noncomputable def differenceEquivFin : DifferenceClasses (ZMod (2 * a)) ≃ Fin a := by
  letI : NeZero (2 * a) := ⟨by omega⟩
  let distance (d : Nonzero (ZMod (2 * a))) := min d.1.val (2 * a - d.1.val)
  have hval (d : Nonzero (ZMod (2 * a))) : 0 < d.1.val ∧ d.1.val < 2 * a :=
    ⟨ZMod.val_pos.mpr d.2, ZMod.val_lt d.1⟩
  have hneg (d : Nonzero (ZMod (2 * a))) : (opposite d).1.val = 2 * a - d.1.val := by
    exact ZMod.neg_val d.1 |>.trans (ite_eq_right d.2)
  have hdist (d : Nonzero (ZMod (2 * a))) : 0 < distance d ∧ distance d ≤ a := by
    have := hval d
    dsimp only [distance]
    omega
  let index (d : Nonzero (ZMod (2 * a))) : Fin a :=
    ⟨distance d - 1, by have := hdist d; omega⟩
  have hindex (d e : Nonzero (ZMod (2 * a))) :
      index d = index e ↔ (signSetoid _).r d e := by
    constructor
    · intro h
      have hde : distance d = distance e := by
        have hh := congrArg Fin.val h
        change distance d - 1 = distance e - 1 at hh
        have := hdist d
        have := hdist e
        omega
      have hd := hval d
      have he := hval e
      have hcases : d.1.val = e.1.val ∨ d.1.val = 2 * a - e.1.val := by
        dsimp only [distance] at hde
        omega
      rcases hcases with h | h
      · exact Or.inl (Subtype.ext (ZMod.val_injective _ h))
      · rw [← hneg e] at h
        exact Or.inr (Subtype.ext (ZMod.val_injective _ h))
    · rintro (rfl | rfl)
      · rfl
      · apply Fin.ext
        change distance (opposite e) - 1 = distance e - 1
        have := hval e
        dsimp only [distance]
        rw [hneg]
        omega
  refine Equiv.ofBijective (Quotient.lift index (fun d e h => (hindex d e).2 h)) ?_
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro d e h
    exact Quotient.sound ((hindex d e).1 h)
  · intro i
    have hi : i.val + 1 < 2 * a := by have := i.isLt; omega
    have hv : (((i.val + 1 : ℕ) : ZMod (2 * a))).val = i.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    let d : Nonzero (ZMod (2 * a)) := ⟨(i.val + 1 : ℕ), by
      intro hz
      rw [hz, ZMod.val_zero] at hv
      omega⟩
    refine ⟨Quotient.mk (signSetoid _) d, Fin.ext ?_⟩
    change min ((d : ZMod (2 * a)).val) (2 * a - ((d : ZMod (2 * a)).val)) - 1 = i.val
    have hi' := i.isLt
    have hdv : (d : ZMod (2 * a)).val = i.val + 1 := hv
    rw [hdv]
    omega

/-- The midpoint is the unique nonzero self-opposite residue. -/
theorem zmod_self_opposite_iff (ha : 0 < a) (d : Nonzero (ZMod (2 * a))) :
    d = opposite d ↔ d.1 = (a : ZMod (2 * a)) := by
  let : NeZero (2 * a) := ⟨by omega⟩
  have hav : (a : ZMod (2 * a)).val = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hmid : d.1.val = a ↔ d.1 = (a : ZMod (2 * a)) := by
    have hh : d.1.val = (a : ZMod (2 * a)).val ↔ d.1 = (a : ZMod (2 * a)) :=
      (ZMod.val_injective _).eq_iff
    simpa only [hav] using hh
  rw [← hmid]
  constructor
  · intro h
    have h' : -d.1 = d.1 := (congrArg Subtype.val h).symm
    rcases (ZMod.neg_eq_self_iff d.1).1 h' with hz | he
    · exact (d.2 hz).elim
    · omega
  · intro h
    apply Subtype.ext
    exact ((ZMod.neg_eq_self_iff d.1).2 (Or.inr (by omega))).symm

theorem zmod_unique_self_opposite (ha : 0 < a) : ∃! d : Nonzero (ZMod (2 * a)), d = opposite d := by
  have hav : (a : ZMod (2 * a)).val = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have haz : (a : ZMod (2 * a)) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at hav
    omega
  let middle : Nonzero (ZMod (2 * a)) := ⟨a, haz⟩
  exact ⟨middle, (zmod_self_opposite_iff a ha middle).2 rfl,
    fun d hd => Subtype.ext ((zmod_self_opposite_iff a ha d).1 hd)⟩

end Residues

private def nonzeroCongr {K : Type*} [AddCommGroup K] (e : H ≃+ K) :
    Nonzero H ≃ Nonzero K :=
  e.toEquiv.subtypeEquiv fun x => by change x ≠ 0 ↔ e x ≠ 0; simp

private theorem nonzeroCongr_opposite {K : Type*} [AddCommGroup K]
    (e : H ≃+ K) (d : Nonzero H) :
    nonzeroCongr e (opposite d) = opposite (nonzeroCongr e d) :=
  Subtype.ext (e.map_neg d.1)

private def differenceCongr {K : Type*} [AddCommGroup K] (e : H ≃+ K) :
    DifferenceClasses H ≃ DifferenceClasses K :=
  Quotient.congr (nonzeroCongr e) fun d f => by
    change (d = f ∨ d = opposite f) ↔
      (nonzeroCongr e d = nonzeroCongr e f ∨
        nonzeroCongr e d = opposite (nonzeroCongr e f))
    rw [← nonzeroCongr_opposite, (nonzeroCongr e).injective.eq_iff,
      (nonzeroCongr e).injective.eq_iff]

private noncomputable def cyclicCoordinates [IsAddCyclic H] {a : ℕ}
    (hcard : Nat.card H = 2 * a) : H ≃+ ZMod (2 * a) :=
  hcard ▸ (zmodAddCyclicAddEquiv (G := H) inferInstance).symm

/-- The sign involution has one fixed nonzero difference in any cyclic group of order `2*a`. -/
theorem unique_self_opposite [IsAddCyclic H] {a : ℕ}
    (ha : 0 < a) (hcard : Nat.card H = 2 * a) :
    ∃! d : Nonzero H, d = opposite d := by
  let e := cyclicCoordinates hcard
  have he (d : Nonzero H) : d = opposite d ↔
      nonzeroCongr e d = opposite (nonzeroCongr e d) := by
    rw [← nonzeroCongr_opposite, (nonzeroCongr e).injective.eq_iff]
  obtain ⟨m, hm, huniq⟩ := zmod_unique_self_opposite a ha
  refine ⟨(nonzeroCongr e).symm m, (he _).2 (by simpa only [Equiv.apply_symm_apply] using hm), ?_⟩
  intro d hd
  apply (nonzeroCongr e).injective
  rw [Equiv.apply_symm_apply]
  exact huniq _ ((he _).1 hd)

/-- Cardinality of the quotient of nonzero differences by sign. -/
theorem card_difference_classes [IsAddCyclic H] {a : ℕ}
    (ha : 0 < a) (hcard : Nat.card H = 2 * a) :
    Nat.card (DifferenceClasses H) = a := by
  let e := (differenceCongr (cyclicCoordinates hcard)).trans (differenceEquivFin a ha)
  simpa using Nat.card_congr e

/-- Cardinality of unordered distinct-label pair orbits in a cyclic group of order `2*a`. -/
theorem card_pair_orbits [DecidableEq H] [IsAddCyclic H] {a : ℕ}
    (ha : 0 < a) (hcard : Nat.card H = 2 * a) :
    Nat.card (PairOrbits H) = a :=
  (Nat.card_congr (differenceEquivPairOrbits (H := H)).symm).trans
    (card_difference_classes ha hcard)

/-- The single-block and repeated-block types are each a copy of the regular label set. -/
abbrev RegularOrbits (H : Type*) [AddCommGroup H] :=
  Quotient (AddAction.orbitRel H H)

theorem card_regular_orbits : Nat.card (RegularOrbits H) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, ⟨Quotient.mk (AddAction.orbitRel H H) 0⟩⟩
  intro q r
  refine Quotient.inductionOn₂ q r ?_
  intro x y
  exact Quotient.sound ⟨x - y, sub_add_cancel x y⟩

/-- Three disjoint label types: a single block, a repeated block, or two distinct blocks. -/
abbrev BlockTypes (H : Type*) [AddCommGroup H] [DecidableEq H] :=
  PairOrbits H ⊕ (RegularOrbits H ⊕ RegularOrbits H)

theorem card_block_types [DecidableEq H] [Finite H] [IsAddCyclic H] {a : ℕ}
    (ha : 0 < a) (hcard : Nat.card H = 2 * a) :
    Nat.card (BlockTypes H) = a + 2 := by
  simp only [BlockTypes, Nat.card_sum, card_regular_orbits, card_pair_orbits ha hcard]

section Prime

/-- The multiplicative label group modulo the subgroup generated by `-1`. -/
abbrev PrimeLabels (x : ℕ) := (ZMod x)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod x)ˣ)

private theorem primeLabel_card {a : ℕ} (ha : 0 < a) [Fact (Nat.Prime (4 * a + 1))] :
    Nat.card (PrimeLabels (4 * a + 1)) = 2 * a := by
  let x := 4 * a + 1
  let : Fact (2 < x) := ⟨by dsimp [x]; omega⟩
  have hne : (-1 : (ZMod x)ˣ) ≠ 1 := by
    intro h
    exact ZMod.neg_one_ne_one (congrArg Units.val h)
  have horder : orderOf (-1 : (ZMod x)ˣ) = 2 :=
    orderOf_eq_prime (by simp) hne
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (-1 : (ZMod x)ˣ))
  have hunits : Nat.card (ZMod x)ˣ = x - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  change Nat.card (ZMod x)ˣ =
    Nat.card (PrimeLabels x) * Nat.card (Subgroup.zpowers (-1 : (ZMod x)ˣ)) at h
  have hx : x - 1 = 4 * a := rfl
  rw [Nat.card_zpowers, horder, hunits, hx] at h
  change Nat.card (PrimeLabels x) = 2 * a
  omega

/-- When `x = 4*a+1` is prime, the label quotient is additively cyclic of size `2*a`. -/
theorem prime_labels_cyclic_card {a : ℕ} (ha : 0 < a) [Fact (Nat.Prime (4 * a + 1))] :
    IsAddCyclic (Additive (PrimeLabels (4 * a + 1))) ∧
      Nat.card (Additive (PrimeLabels (4 * a + 1))) = 2 * a := by
  constructor
  · apply isAddCyclic_additive_iff.mpr
    exact isCyclic_of_surjective _ (QuotientGroup.mk'_surjective _)
  · exact primeLabel_card ha

theorem card_prime_pair_orbits {a : ℕ} (ha : 0 < a) [Fact (Nat.Prime (4 * a + 1))] :
    Nat.card (PairOrbits (Additive (PrimeLabels (4 * a + 1)))) = a := by
  let := (prime_labels_cyclic_card ha).1
  exact card_pair_orbits ha (prime_labels_cyclic_card ha).2

theorem card_prime_block_types {a : ℕ} (ha : 0 < a) [Fact (Nat.Prime (4 * a + 1))] :
    Nat.card (BlockTypes (Additive (PrimeLabels (4 * a + 1)))) = a + 2 := by
  let := (prime_labels_cyclic_card ha).1
  exact card_block_types ha (prime_labels_cyclic_card ha).2

end Prime

end F5DegreeTwoOrbit
