import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A13: RootCoordinates

For `F = ZMod R` (`R` prime), `A > 0` (`[NeZero A]`) with `Nat.Coprime R A`,
`P = X^A - 1 ∈ F[X]`, and `E = P.SplittingField`:
- the `A`-th roots of unity in `E` form a cyclic subgroup of `Eˣ` of cardinal `A`;
- there exists a primitive `A`-th root `ζ ∈ E` of exact order `A`, parametrizing all roots of `P`
  by `t ↦ ζ ^ t.val` for `t : ZMod A` (and any two choices of `ζ` differ by a unit in `(ZMod A)ˣ`);
- every monic irreducible divisor `f` of `P` splits in `E`, has a root in `E`, and equals
  `minpoly F z` for any root `z ∈ E`;
- `minpoly F (ζ ^ t.val) = minpoly F (ζ ^ t'.val)` iff `∃ k : ℕ, t' = (R : ZMod A) ^ k * t`,
  giving the bijection `rootFactorEquiv` between Frobenius orbits in `ZMod A` and monic irreducible
  divisors of `P`;
- `(minpoly F (ζ ^ t.val)).natDegree` equals the Frobenius orbit cardinality, the least positive
  return time, the multiplicative order `orderOf (R : ZMod (addOrderOf t))` (equivalently
  `orderOf (R : ZMod (A / Nat.gcd A t.val))`), and in the squarefree / distinct-primes case the
  `lcm` of `orderOf (R : ZMod p)` over active prime coordinates;
- raising a root to the `b`-th power maps exponent `t ↦ b * t` and descends canonically to monic
  irreducible divisors (independent of the root choice), acting simultaneously on all prime
  coordinates with no independent coordinate shifts.
-/

namespace Kourovka1599.RootCoordinates

open Polynomial
open scoped BigOperators

section Setup

variable (R A : ℕ)

/-- The polynomial `X^A - 1` over `ZMod R`. -/
noncomputable abbrev rootPoly : Polynomial (ZMod R) :=
  Polynomial.X ^ A - 1

/-- The splitting field `E = (X^A - 1).SplittingField` over `ZMod R`. -/
abbrev SplitField [Fact R.Prime] : Type :=
  (rootPoly R A).SplittingField

/-- The subtype of monic irreducible divisors of `X^A - 1` over `ZMod R`. -/
abbrev FactorDivisor : Type :=
  { f : Polynomial (ZMod R) // f.Monic ∧ Irreducible f ∧ f ∣ rootPoly R A }

/-- Frobenius orbit relation on `ZMod A`: `t' = R^k * t` for some `k : ℕ`. -/
def frobRel (t t' : ZMod A) : Prop :=
  ∃ k : ℕ, t' = (R : ZMod A) ^ k * t

lemma rootPoly_eq_X_pow_sub_C :
    rootPoly R A = Polynomial.X ^ A - Polynomial.C (1 : ZMod R) := by
  simp [rootPoly]

lemma rootPoly_monic [Fact R.Prime] [NeZero A] :
    (rootPoly R A).Monic := by
  rw [rootPoly_eq_X_pow_sub_C]
  exact Polynomial.monic_X_pow_sub_C (1 : ZMod R) (NeZero.ne A)

lemma rootPoly_ne_zero [Fact R.Prime] [NeZero A] :
    rootPoly R A ≠ 0 :=
  (rootPoly_monic R A).ne_zero

lemma rootPoly_natDegree [Fact R.Prime] [NeZero A] :
    (rootPoly R A).natDegree = A := by
  rw [rootPoly_eq_X_pow_sub_C]
  exact Polynomial.natDegree_X_pow_sub_C

lemma not_dvd_of_coprime [hp : Fact R.Prime] {A : ℕ} (hcop : Nat.Coprime R A) :
    ¬ R ∣ A := by
  intro hd
  exact hp.out.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hd)

lemma rootPoly_separable [Fact R.Prime] (hcop : Nat.Coprime R A) :
    (rootPoly R A).Separable := by
  rw [rootPoly_eq_X_pow_sub_C]
  exact Polynomial.separable_X_pow_sub_C' R A (1 : ZMod R)
    (not_dvd_of_coprime R hcop) one_ne_zero

lemma rootPoly_squarefree [Fact R.Prime] (hcop : Nat.Coprime R A) :
    Squarefree (rootPoly R A) :=
  (rootPoly_separable R A hcop).squarefree

lemma rootPoly_splits [Fact R.Prime] :
    ((rootPoly R A).map (algebraMap (ZMod R) (SplitField R A))).Splits :=
  Polynomial.SplittingField.splits (rootPoly R A)

instance splitField_finite [Fact R.Prime] : Finite (SplitField R A) :=
  Module.finite_of_finite (ZMod R)

lemma mem_rootSet_rootPoly_iff [Fact R.Prime] [NeZero A] (z : SplitField R A) :
    z ∈ (rootPoly R A).rootSet (SplitField R A) ↔ z ^ A = 1 := by
  rw [Polynomial.mem_rootSet_of_ne (rootPoly_ne_zero R A)]
  simp [rootPoly, sub_eq_zero]

lemma card_rootSet_rootPoly [Fact R.Prime] [NeZero A] (hcop : Nat.Coprime R A) :
    Fintype.card ((rootPoly R A).rootSet (SplitField R A)) = A := by
  have h := Polynomial.card_rootSet_eq_natDegree (K := SplitField R A)
    (rootPoly_separable R A hcop) (rootPoly_splits R A)
  simpa [rootPoly_natDegree R A] using h

end Setup

section RootsAndParametrization

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- The `A`-th roots of unity in `SplitField R A` form a cyclic subgroup of `(SplitField R A)ˣ`. -/
theorem rootsOfUnity_isCyclic :
    IsCyclic (rootsOfUnity A (SplitField R A)) := by
  infer_instance

/-- The bijection between `rootsOfUnity A E` and `(rootPoly R A).rootSet E`. -/
noncomputable def rootsOfUnityEquivRootSet :
    rootsOfUnity A (SplitField R A) ≃ (rootPoly R A).rootSet (SplitField R A) where
  toFun u := ⟨((u : (SplitField R A)ˣ) : SplitField R A), by
    rw [mem_rootSet_rootPoly_iff]
    exact (mem_rootsOfUnity' A _).mp u.2⟩
  invFun z := ⟨Units.mk0 z.1 (by
    intro hz
    have h1 : z.1 ^ A = 1 := (mem_rootSet_rootPoly_iff R A z.1).mp z.2
    rw [hz, zero_pow (NeZero.ne A)] at h1
    exact zero_ne_one h1), by
    rw [mem_rootsOfUnity]
    ext
    simpa using (mem_rootSet_rootPoly_iff R A z.1).mp z.2⟩
  left_inv u := by
    ext
    rfl
  right_inv z := by
    ext
    rfl

/-- The subgroup of `A`-th roots of unity in `SplitField R A` has cardinality `A`. -/
theorem card_rootsOfUnity [Fintype (rootsOfUnity A (SplitField R A))]
    (hcop : Nat.Coprime R A) :
    Fintype.card (rootsOfUnity A (SplitField R A)) = A := by
  classical
  rw [Fintype.card_congr (rootsOfUnityEquivRootSet (R := R) (A := A))]
  exact card_rootSet_rootPoly R A hcop

theorem natCard_rootsOfUnity (hcop : Nat.Coprime R A) :
    Nat.card (rootsOfUnity A (SplitField R A)) = A := by
  classical
  let _ : Fintype (rootsOfUnity A (SplitField R A)) :=
    Fintype.ofEquiv _ (rootsOfUnityEquivRootSet (R := R) (A := A)).symm
  rw [Nat.card_eq_fintype_card]
  exact card_rootsOfUnity hcop

/-- There exists a primitive `A`-th root of unity `ζ` in `SplitField R A` of exact order `A`. -/
theorem exists_primitiveRoot (hcop : Nat.Coprime R A) :
    ∃ ζ : SplitField R A, IsPrimitiveRoot ζ A ∧ orderOf ζ = A := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity A (SplitField R A))
  have hord_g : orderOf g = A := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, natCard_rootsOfUnity hcop]
  let ζ : SplitField R A := ((g : (SplitField R A)ˣ) : SplitField R A)
  have hord_u : orderOf (g : (SplitField R A)ˣ) = A := by
    simpa [Subgroup.orderOf_coe] using hord_g
  have hord_ζ : orderOf ζ = A := by
    have hinj : Function.Injective (Units.coeHom (SplitField R A)) := Units.val_injective
    simpa [ζ, Units.coeHom_apply] using
      (orderOf_injective (Units.coeHom (SplitField R A)) hinj (g : (SplitField R A)ˣ)).trans hord_u
  refine ⟨ζ, ?_, hord_ζ⟩
  exact IsPrimitiveRoot.iff_orderOf.mpr hord_ζ

/-- A chosen primitive `A`-th root of unity in `SplitField R A`. -/
noncomputable def primitiveRoot (R A : ℕ) [Fact R.Prime] [NeZero A] (hcop : Nat.Coprime R A) :
    SplitField R A :=
  Classical.choose (exists_primitiveRoot (R := R) (A := A) hcop)

theorem isPrimitiveRoot_primitiveRoot (hcop : Nat.Coprime R A) :
    IsPrimitiveRoot (primitiveRoot R A hcop) A :=
  (Classical.choose_spec (exists_primitiveRoot (R := R) (A := A) hcop)).1

theorem orderOf_primitiveRoot (hcop : Nat.Coprime R A) :
    orderOf (primitiveRoot R A hcop) = A :=
  (Classical.choose_spec (exists_primitiveRoot (R := R) (A := A) hcop)).2

/-- Parametrization of `A`-th roots of unity by `ZMod A`: `t ↦ ζ ^ t.val`. -/
noncomputable def rootCoord (ζ : SplitField R A) (t : ZMod A) : SplitField R A :=
  ζ ^ t.val

omit [NeZero A] in
lemma rootCoord_natCast {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (n : ℕ) :
    rootCoord ζ (n : ZMod A) = ζ ^ n := by
  unfold rootCoord
  have hmod : n % A = n % orderOf ζ := congrArg (n % ·) hζ.eq_orderOf
  rw [ZMod.val_natCast, hmod, pow_mod_orderOf]

omit [NeZero A] in
lemma rootCoord_zero (ζ : SplitField R A) :
    rootCoord ζ (0 : ZMod A) = 1 := by
  simp [rootCoord]

lemma rootCoord_add {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t₁ t₂ : ZMod A) :
    rootCoord ζ (t₁ + t₂) = rootCoord ζ t₁ * rootCoord ζ t₂ := by
  unfold rootCoord
  have hmod : (t₁.val + t₂.val) % A = (t₁.val + t₂.val) % orderOf ζ :=
    congrArg ((t₁.val + t₂.val) % ·) hζ.eq_orderOf
  rw [ZMod.val_add, hmod, pow_mod_orderOf, pow_add]

omit [NeZero A] in
lemma rootCoord_pow_eq_one {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    (rootCoord ζ t) ^ A = 1 := by
  unfold rootCoord
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

lemma rootCoord_mem_rootSet {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    rootCoord ζ t ∈ (rootPoly R A).rootSet (SplitField R A) :=
  (mem_rootSet_rootPoly_iff R A _).mpr (rootCoord_pow_eq_one hζ t)

/-- Raising a root `ζ ^ t.val` to the `b`-th power maps exponent `t ↦ (b : ZMod A) * t`. -/
theorem rootCoord_pow_nat {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) (b : ℕ) :
    (rootCoord ζ t) ^ b = rootCoord ζ ((b : ZMod A) * t) := by
  have h1 : ((b : ZMod A) * t) = ((b * t.val : ℕ) : ZMod A) := by
    simp [Nat.cast_mul]
  rw [h1, rootCoord_natCast hζ, rootCoord, ← pow_mul, mul_comm]

/-- Raising a root `ζ ^ t.val` to `b.val` maps exponent `t ↦ b * t`. -/
theorem rootCoord_pow_zmod {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t b : ZMod A) :
    (rootCoord ζ t) ^ b.val = rootCoord ζ (b * t) := by
  simpa [ZMod.natCast_zmod_val] using rootCoord_pow_nat hζ t b.val

theorem rootCoord_injective {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) :
    Function.Injective (rootCoord ζ) := by
  intro t₁ t₂ h
  have hv : t₁.val = t₂.val :=
    hζ.pow_inj (ZMod.val_lt t₁) (ZMod.val_lt t₂) h
  exact ZMod.val_injective A hv

/-- Bijection between `ZMod A` and the root set `(X^A - 1).rootSet E`. -/
noncomputable def rootEquiv (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) :
    ZMod A ≃ (rootPoly R A).rootSet (SplitField R A) := by
  classical
  refine Equiv.ofBijective (fun t => ⟨rootCoord ζ t, rootCoord_mem_rootSet hζ t⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ h
    exact rootCoord_injective hζ (congrArg Subtype.val h)
  · rw [ZMod.card A, card_rootSet_rootPoly R A hcop]

@[simp] lemma rootEquiv_apply (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    (rootEquiv hcop hζ t).1 = rootCoord ζ t := rfl

theorem rootCoord_surjective_rootSet (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) {z : SplitField R A}
    (hz : z ∈ (rootPoly R A).rootSet (SplitField R A)) :
    ∃ t : ZMod A, rootCoord ζ t = z := by
  obtain ⟨t, ht⟩ := (rootEquiv hcop hζ).surjective ⟨z, hz⟩
  exact ⟨t, congrArg Subtype.val ht⟩

/-- Group isomorphism `Multiplicative (ZMod A) ≃* rootsOfUnity A E`. -/
noncomputable def rootsOfUnityEquiv (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) :
    Multiplicative (ZMod A) ≃* rootsOfUnity A (SplitField R A) :=
  MulEquiv.ofBijective
    ({ toFun := fun x =>
         (rootsOfUnityEquivRootSet (R := R) (A := A)).symm
           (rootEquiv hcop hζ (Multiplicative.toAdd x))
       map_one' := by
         ext
         simp [rootsOfUnityEquivRootSet, rootCoord_zero]
       map_mul' := fun x y => by
         ext
         simp [rootsOfUnityEquivRootSet, rootCoord_add hζ] } :
      Multiplicative (ZMod A) →* rootsOfUnity A (SplitField R A))
    ((rootsOfUnityEquivRootSet (R := R) (A := A)).symm.bijective.comp
      ((rootEquiv hcop hζ).bijective.comp Multiplicative.toAdd.bijective))

/-- Any two primitive `A`-th roots of unity in `E` differ by a unique unit in `(ZMod A)ˣ`. -/
theorem exists_unique_unit_of_isPrimitiveRoot (hcop : Nat.Coprime R A)
    {ζ₁ ζ₂ : SplitField R A} (hζ₁ : IsPrimitiveRoot ζ₁ A) (hζ₂ : IsPrimitiveRoot ζ₂ A) :
    ∃! u : (ZMod A)ˣ, ζ₂ = rootCoord ζ₁ (u : ZMod A) := by
  have hz₂ : ζ₂ ∈ (rootPoly R A).rootSet (SplitField R A) :=
    (mem_rootSet_rootPoly_iff R A ζ₂).mpr hζ₂.pow_eq_one
  have hz₁ : ζ₁ ∈ (rootPoly R A).rootSet (SplitField R A) :=
    (mem_rootSet_rootPoly_iff R A ζ₁).mpr hζ₁.pow_eq_one
  obtain ⟨t, ht⟩ := rootCoord_surjective_rootSet hcop hζ₁ hz₂
  obtain ⟨s, hs⟩ := rootCoord_surjective_rootSet hcop hζ₂ hz₁
  have hts : s * t = 1 := by
    apply rootCoord_injective hζ₁
    calc
      rootCoord ζ₁ (s * t) = (rootCoord ζ₁ t) ^ s.val := (rootCoord_pow_zmod hζ₁ t s).symm
      _ = ζ₂ ^ s.val := by rw [ht]
      _ = rootCoord ζ₂ s := rfl
      _ = ζ₁ := hs
      _ = rootCoord ζ₁ (1 : ZMod A) := by
        simpa using (rootCoord_natCast hζ₁ 1).symm
  let u : (ZMod A)ˣ :=
    { val := t
      inv := s
      val_inv := by rw [mul_comm]; exact hts
      inv_val := hts }
  refine ⟨u, ht.symm, ?_⟩
  intro v hv
  ext
  exact rootCoord_injective hζ₁ (hv.symm.trans ht.symm)

/-- Changing the chosen primitive root from `ζ₁` to `ζ₂ = ζ₁ ^ u.val` rescales coordinates by `u`. -/
theorem rootCoord_change_primitiveRoot {ζ₁ ζ₂ : SplitField R A}
    (hζ₁ : IsPrimitiveRoot ζ₁ A) (u : (ZMod A)ˣ)
    (h : ζ₂ = rootCoord ζ₁ (u : ZMod A)) (t : ZMod A) :
    rootCoord ζ₂ t = rootCoord ζ₁ ((u : ZMod A) * t) := by
  calc
    rootCoord ζ₂ t = ζ₂ ^ t.val := rfl
    _ = (rootCoord ζ₁ (u : ZMod A)) ^ t.val := by rw [h]
    _ = rootCoord ζ₁ (t * (u : ZMod A)) := rootCoord_pow_zmod hζ₁ (u : ZMod A) t
    _ = rootCoord ζ₁ ((u : ZMod A) * t) := by rw [mul_comm]

theorem orderOf_rootCoord {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    orderOf (rootCoord ζ t) = addOrderOf t := by
  have hiff : ∀ k : ℕ, (rootCoord ζ t) ^ k = 1 ↔ k • t = 0 := by
    intro k
    rw [rootCoord_pow_nat hζ t k, ← rootCoord_zero ζ, (rootCoord_injective hζ).eq_iff, nsmul_eq_mul]
  have hfin_add : IsOfFinAddOrder t := isOfFinAddOrder_of_finite t
  have hfin_mul : IsOfFinOrder (rootCoord ζ t) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨A, NeZero.pos A, rootCoord_pow_eq_one hζ t⟩
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, hiff]
    exact addOrderOf_nsmul_eq_zero t
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← hiff]
    exact pow_orderOf_eq_one _

omit [Fact R.Prime] in
theorem addOrderOf_zmod_eq (t : ZMod A) :
    addOrderOf t = A / Nat.gcd A t.val := by
  have hiff : ∀ k : ℕ, k • t = 0 ↔ A / Nat.gcd A t.val ∣ k := by
    intro k
    rw [nsmul_eq_mul]
    have hcast : ((k : ZMod A) * t) = ((k * t.val : ℕ) : ZMod A) := by
      simp [Nat.cast_mul]
    rw [hcast, ZMod.natCast_eq_zero_iff]
    constructor
    · intro hd
      have hcop : Nat.Coprime (A / Nat.gcd A t.val) (t.val / Nat.gcd A t.val) :=
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left t.val (NeZero.pos A))
      have hd' : (A / Nat.gcd A t.val) * Nat.gcd A t.val ∣
          k * ((t.val / Nat.gcd A t.val) * Nat.gcd A t.val) := by
        simpa [Nat.div_mul_cancel (Nat.gcd_dvd_left A t.val),
          Nat.div_mul_cancel (Nat.gcd_dvd_right A t.val)] using hd
      have hd'' : A / Nat.gcd A t.val ∣ k * (t.val / Nat.gcd A t.val) :=
        (mul_dvd_mul_iff_right (Nat.gcd_pos_of_pos_left t.val (NeZero.pos A)).ne').mp
          (by simpa [mul_assoc] using hd')
      exact hcop.dvd_of_dvd_mul_right hd''
    · intro ⟨m, hm⟩
      refine ⟨m * (t.val / Nat.gcd A t.val), ?_⟩
      calc
        k * t.val = (A / Nat.gcd A t.val * m) * ((t.val / Nat.gcd A t.val) * Nat.gcd A t.val) := by
          rw [hm, Nat.div_mul_cancel (Nat.gcd_dvd_right A t.val)]
        _ = ((A / Nat.gcd A t.val) * Nat.gcd A t.val) * (m * (t.val / Nat.gcd A t.val)) := by
          ring
        _ = A * (m * (t.val / Nat.gcd A t.val)) := by
          rw [Nat.div_mul_cancel (Nat.gcd_dvd_left A t.val)]
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, hiff]
  · rw [← hiff]
    exact addOrderOf_nsmul_eq_zero t

end RootsAndParametrization

section MinpolyAndFrobenius

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

omit [NeZero A] in
lemma isIntegral_splitField (z : SplitField R A) :
    IsIntegral (ZMod R) z :=
  Algebra.IsIntegral.isIntegral z

omit [NeZero A] in
private lemma aeval_eq_zero_of_dvd {p q : Polynomial (ZMod R)} {z : SplitField R A}
    (hp : Polynomial.aeval z p = 0) (hd : p ∣ q) :
    Polynomial.aeval z q = 0 := by
  obtain ⟨r, rfl⟩ := hd
  rw [map_mul, hp, zero_mul]

lemma factorDivisor_splits (f : FactorDivisor R A) :
    (f.1.map (algebraMap (ZMod R) (SplitField R A))).Splits :=
  Polynomial.Splits.of_dvd (rootPoly_splits R A)
    (Polynomial.map_ne_zero (rootPoly_ne_zero R A))
    (Polynomial.map_dvd (algebraMap (ZMod R) (SplitField R A)) f.2.2.2)

lemma factorDivisor_exists_root (f : FactorDivisor R A) :
    ∃ z : SplitField R A, Polynomial.aeval z f.1 = 0 := by
  have hdeg : (f.1.map (algebraMap (ZMod R) (SplitField R A))).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    intro h0
    have hunit : IsUnit f.1 := by
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      exact h0
    exact f.2.2.1.not_isUnit hunit
  obtain ⟨z, hz⟩ := Polynomial.Splits.exists_eval_eq_zero (factorDivisor_splits f) hdeg
  refine ⟨z, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact hz

omit [NeZero A] in
/-- For any monic irreducible divisor `f` of `X^A - 1` and any root `z ∈ E` of `f`,
the minimal polynomial of `z` over `ZMod R` equals `f`. -/
theorem minpoly_eq_of_root (f : FactorDivisor R A) {z : SplitField R A}
    (hz : Polynomial.aeval z f.1 = 0) :
    minpoly (ZMod R) z = f.1 :=
  (minpoly.eq_of_irreducible_of_monic f.2.2.1 hz f.2.1).symm

omit [NeZero A] in
lemma minpoly_rootCoord_monic {ζ : SplitField R A} (t : ZMod A) :
    (minpoly (ZMod R) (rootCoord ζ t)).Monic :=
  minpoly.monic (isIntegral_splitField (rootCoord ζ t))

omit [NeZero A] in
lemma minpoly_rootCoord_irreducible {ζ : SplitField R A} (t : ZMod A) :
    Irreducible (minpoly (ZMod R) (rootCoord ζ t)) :=
  minpoly.irreducible (isIntegral_splitField (rootCoord ζ t))

lemma minpoly_rootCoord_dvd {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    minpoly (ZMod R) (rootCoord ζ t) ∣ rootPoly R A := by
  apply minpoly.dvd
  exact (Polynomial.mem_rootSet_of_ne (rootPoly_ne_zero R A)).mp (rootCoord_mem_rootSet hζ t)

/-- The monic irreducible divisor of `X^A - 1` attached to root coordinate `t : ZMod A`. -/
noncomputable def factorOfCoord {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    FactorDivisor R A :=
  ⟨minpoly (ZMod R) (rootCoord ζ t),
    minpoly_rootCoord_monic t,
    minpoly_rootCoord_irreducible t,
    minpoly_rootCoord_dvd hζ t⟩

theorem factorOfCoord_surjective (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) :
    Function.Surjective (factorOfCoord hζ) := by
  intro f
  obtain ⟨z, hz⟩ := factorDivisor_exists_root f
  have hzP : z ∈ (rootPoly R A).rootSet (SplitField R A) := by
    rw [Polynomial.mem_rootSet_of_ne (rootPoly_ne_zero R A)]
    exact aeval_eq_zero_of_dvd hz f.2.2.2
  obtain ⟨t, ht⟩ := rootCoord_surjective_rootSet hcop hζ hzP
  refine ⟨t, Subtype.ext ?_⟩
  change minpoly (ZMod R) (rootCoord ζ t) = f.1
  rw [ht]
  exact minpoly_eq_of_root f hz

omit [Fact R.Prime] in
/-- `frobRel` is an equivalence relation on `ZMod A` when `Nat.Coprime R A`. -/
theorem frobRel_equivalence (hcop : Nat.Coprime R A) :
    Equivalence (frobRel R A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact ⟨0, by simp⟩
  · intro t t' ⟨k, hk⟩
    let u : (ZMod A)ˣ := ZMod.unitOfCoprime R hcop
    have hu_coe : (u : ZMod A) = (R : ZMod A) := ZMod.coe_unitOfCoprime R hcop
    have hord : 0 < orderOf u := orderOf_pos u
    have hpow : (R : ZMod A) ^ orderOf u = 1 := by
      rw [← hu_coe, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    refine ⟨orderOf u * k - k, ?_⟩
    have hle : k ≤ orderOf u * k := Nat.le_mul_of_pos_left k hord
    calc
      t = 1 * t := (one_mul t).symm
      _ = ((R : ZMod A) ^ orderOf u) ^ k * t := by rw [hpow, one_pow]
      _ = (R : ZMod A) ^ (orderOf u * k) * t := by rw [pow_mul]
      _ = (R : ZMod A) ^ ((orderOf u * k - k) + k) * t := by rw [Nat.sub_add_cancel hle]
      _ = (R : ZMod A) ^ (orderOf u * k - k) * ((R : ZMod A) ^ k * t) := by
        rw [pow_add, mul_assoc]
      _ = (R : ZMod A) ^ (orderOf u * k - k) * t' := by rw [hk]
  · intro t₁ t₂ t₃ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    exact ⟨k₂ + k₁, by rw [h₂, h₁, ← mul_assoc, ← pow_add]⟩

/-- The Frobenius orbit setoid on `ZMod A`. -/
def frobSetoid (R A : ℕ) [NeZero A] (hcop : Nat.Coprime R A) : Setoid (ZMod A) where
  r := frobRel R A
  iseqv := frobRel_equivalence hcop

/-- Quotient of `ZMod A` by Frobenius multiplication `t ↦ R * t`. -/
abbrev FrobOrbit (R A : ℕ) [NeZero A] (hcop : Nat.Coprime R A) : Type :=
  Quotient (frobSetoid R A hcop)

omit [NeZero A] in
/-- Two elements of the finite normal extension `E / ZMod R` have the same minimal polynomial
iff one is a Frobenius power `x ^ (R ^ k)` of the other. -/
theorem minpoly_eq_iff_exists_frobenius_pow (x y : SplitField R A) :
    minpoly (ZMod R) x = minpoly (ZMod R) y ↔ ∃ k : ℕ, y = x ^ (R ^ k) := by
  have hconj : minpoly (ZMod R) x = minpoly (ZMod R) y ↔
      ∃ σ : SplitField R A ≃ₐ[ZMod R] SplitField R A, σ x = y := by
    rw [eq_comm, ← isConjRoot_def, isConjRoot_iff_exists_algEquiv]
  rw [hconj]
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod R) (SplitField R A)
  have hpow_apply : ∀ k : ℕ, (φ ^ k) x = x ^ (R ^ k) := by
    intro k
    have hiter : ((φ ^ k : SplitField R A ≃ₐ[ZMod R] SplitField R A) : SplitField R A → SplitField R A) =
        (⇑φ)^[k] := by
      induction k with
      | zero => rfl
      | succ n ih =>
        ext z
        rw [pow_succ', AlgEquiv.mul_apply, ih, Function.iterate_succ_apply']
    rw [congrFun hiter x]
    have hcoe := FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate (ZMod R) (SplitField R A) k
    rw [congrFun hcoe x, ZMod.card R]
  constructor
  · rintro ⟨σ, rfl⟩
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod R) (SplitField R A)).2 σ
    refine ⟨(n : ℕ), ?_⟩
    rw [← hn, hpow_apply]
  · rintro ⟨k, rfl⟩
    exact ⟨φ ^ k, hpow_apply k⟩

/-- Two root coordinates `t, t' : ZMod A` yield the same minimal polynomial over `ZMod R`
iff `t' = R^k * t` in `ZMod A` for some `k : ℕ`. -/
theorem minpoly_rootCoord_eq_iff {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A)
    (t t' : ZMod A) :
    minpoly (ZMod R) (rootCoord ζ t) = minpoly (ZMod R) (rootCoord ζ t') ↔
      frobRel R A t t' := by
  rw [minpoly_eq_iff_exists_frobenius_pow]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply rootCoord_injective hζ
    rw [hk, rootCoord_pow_nat hζ t (R ^ k), Nat.cast_pow]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, rootCoord_pow_nat hζ t (R ^ k), Nat.cast_pow]

/-- `rootFactorEquiv`: bijection from Frobenius orbits in `ZMod A` to monic irreducible
divisors of `X^A - 1` over `ZMod R`. -/
noncomputable def rootFactorEquiv (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) :
    FrobOrbit R A hcop ≃ FactorDivisor R A :=
  Equiv.ofBijective
    (Quotient.lift (factorOfCoord hζ) fun t₁ t₂ h =>
      Subtype.ext ((minpoly_rootCoord_eq_iff hζ t₁ t₂).mpr h))
    ⟨by
      intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with
      | h t₁ =>
        induction q₂ using Quotient.inductionOn with
        | h t₂ =>
          apply Quotient.sound
          exact (minpoly_rootCoord_eq_iff hζ t₁ t₂).mp (congrArg Subtype.val h),
     by
      intro f
      obtain ⟨t, ht⟩ := factorOfCoord_surjective hcop hζ f
      exact ⟨Quotient.mk (frobSetoid R A hcop) t, ht⟩⟩

@[simp] theorem rootFactorEquiv_mk (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    (rootFactorEquiv hcop hζ (Quotient.mk (frobSetoid R A hcop) t)).1 =
      minpoly (ZMod R) (rootCoord ζ t) := rfl

theorem mem_rootSet_minpoly_rootCoord_iff (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) (z : SplitField R A) :
    z ∈ (minpoly (ZMod R) (rootCoord ζ t)).rootSet (SplitField R A) ↔
      ∃ t' : ZMod A, frobRel R A t t' ∧ z = rootCoord ζ t' := by
  have hne : minpoly (ZMod R) (rootCoord ζ t) ≠ 0 :=
    (minpoly_rootCoord_monic t).ne_zero
  rw [Polynomial.mem_rootSet_of_ne hne]
  constructor
  · intro hz
    have hzP : z ∈ (rootPoly R A).rootSet (SplitField R A) := by
      rw [Polynomial.mem_rootSet_of_ne (rootPoly_ne_zero R A)]
      exact aeval_eq_zero_of_dvd hz (minpoly_rootCoord_dvd hζ t)
    obtain ⟨t', ht'⟩ := rootCoord_surjective_rootSet hcop hζ hzP
    refine ⟨t', ?_, ht'.symm⟩
    rw [← minpoly_rootCoord_eq_iff hζ t t', ht']
    exact (minpoly_eq_of_root (factorOfCoord hζ t) hz).symm
  · rintro ⟨t', hrel, rfl⟩
    rw [(minpoly_rootCoord_eq_iff hζ t t').mpr hrel]
    exact minpoly.aeval (ZMod R) (rootCoord ζ t')

end MinpolyAndFrobenius

section DegreeAndReturn

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- The finite Frobenius orbit `{ t' : ZMod A | ∃ k, t' = R^k * t }`. -/
noncomputable def frobOrbitFinset (R A : ℕ) [NeZero A] (t : ZMod A) : Finset (ZMod A) := by
  classical
  exact Finset.univ.filter (fun t' => frobRel R A t t')

omit [Fact R.Prime] in
lemma mem_frobOrbitFinset {t t' : ZMod A} :
    t' ∈ frobOrbitFinset R A t ↔ frobRel R A t t' := by
  classical
  simp [frobOrbitFinset]

/-- The degree of `minpoly (ZMod R) (ζ ^ t.val)` equals the cardinality of the Frobenius orbit of `t`. -/
theorem natDegree_minpoly_eq_card_frobOrbit (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    (minpoly (ZMod R) (rootCoord ζ t)).natDegree = (frobOrbitFinset R A t).card := by
  classical
  let f := factorOfCoord hζ t
  have hsep : f.1.Separable :=
    (rootPoly_separable R A hcop).of_dvd f.2.2.2
  have hsplit : (f.1.map (algebraMap (ZMod R) (SplitField R A))).Splits :=
    factorDivisor_splits f
  have hcard : Fintype.card (f.1.rootSet (SplitField R A)) = f.1.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep hsplit
  have hsymm_val : ∀ z : (rootPoly R A).rootSet (SplitField R A),
      rootCoord ζ ((rootEquiv hcop hζ).symm z) = z.1 := by
    intro z
    exact congrArg Subtype.val ((rootEquiv hcop hζ).apply_symm_apply z)
  have heq : (frobOrbitFinset R A t : Type) ≃ f.1.rootSet (SplitField R A) :=
    { toFun := fun x => ⟨rootCoord ζ x.1, by
        change rootCoord ζ x.1 ∈ (minpoly (ZMod R) (rootCoord ζ t)).rootSet (SplitField R A)
        rw [mem_rootSet_minpoly_rootCoord_iff hcop hζ t]
        exact ⟨x.1, mem_frobOrbitFinset.mp x.2, rfl⟩⟩
      invFun := fun z =>
        let zP : (rootPoly R A).rootSet (SplitField R A) := ⟨z.1, by
          rw [Polynomial.mem_rootSet_of_ne (rootPoly_ne_zero R A)]
          have hz := (Polynomial.mem_rootSet_of_ne f.2.1.ne_zero).mp z.2
          exact aeval_eq_zero_of_dvd hz f.2.2.2⟩
        let t' := (rootEquiv hcop hζ).symm zP
        ⟨t', by
          rw [mem_frobOrbitFinset]
          have hz' : z.1 ∈ (minpoly (ZMod R) (rootCoord ζ t)).rootSet (SplitField R A) := z.2
          obtain ⟨t'', ht'', hzt''⟩ := (mem_rootSet_minpoly_rootCoord_iff hcop hζ t z.1).mp hz'
          have htteq : t' = t'' := by
            apply rootCoord_injective hζ
            exact (hsymm_val zP).trans hzt''
          simpa [htteq] using ht''⟩
      left_inv := fun x => by
        ext
        apply rootCoord_injective hζ
        exact hsymm_val ⟨rootCoord ζ x.1, _⟩
      right_inv := fun z => by
        ext
        exact hsymm_val ⟨z.1, _⟩ }
  change f.1.natDegree = (frobOrbitFinset R A t).card
  rw [← hcard, ← Fintype.card_congr heq, Fintype.card_coe]

omit [Fact R.Prime] in
lemma exists_pos_return (hcop : Nat.Coprime R A) (t : ZMod A) :
    ∃ k : ℕ, 0 < k ∧ (R : ZMod A) ^ k * t = t := by
  let u : (ZMod A)ˣ := ZMod.unitOfCoprime R hcop
  refine ⟨orderOf u, orderOf_pos u, ?_⟩
  have hpow : (R : ZMod A) ^ orderOf u = 1 := by
    rw [← ZMod.coe_unitOfCoprime R hcop, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  rw [hpow, one_mul]

/-- The least positive return time `d > 0` such that `R^d * t = t` in `ZMod A`. -/
noncomputable def leastReturn (R A : ℕ) [NeZero A] (hcop : Nat.Coprime R A) (t : ZMod A) : ℕ :=
  Nat.find (exists_pos_return (R := R) (A := A) hcop t)

omit [Fact R.Prime] in
lemma leastReturn_pos (hcop : Nat.Coprime R A) (t : ZMod A) :
    0 < leastReturn R A hcop t :=
  (Nat.find_spec (exists_pos_return (R := R) (A := A) hcop t)).1

omit [Fact R.Prime] in
lemma leastReturn_spec (hcop : Nat.Coprime R A) (t : ZMod A) :
    (R : ZMod A) ^ (leastReturn R A hcop t) * t = t :=
  (Nat.find_spec (exists_pos_return (R := R) (A := A) hcop t)).2

omit [Fact R.Prime] in
lemma leastReturn_le (hcop : Nat.Coprime R A) (t : ZMod A) {k : ℕ}
    (hk0 : 0 < k) (hk : (R : ZMod A) ^ k * t = t) :
    leastReturn R A hcop t ≤ k :=
  Nat.find_min' (exists_pos_return (R := R) (A := A) hcop t) ⟨hk0, hk⟩

omit [Fact R.Prime] in
/-- Return times of `t` under multiplication by `R` are precisely multiples of `leastReturn`. -/
theorem return_iff_leastReturn_dvd (hcop : Nat.Coprime R A) (t : ZMod A) (k : ℕ) :
    (R : ZMod A) ^ k * t = t ↔ leastReturn R A hcop t ∣ k := by
  set L := leastReturn R A hcop t
  have hLpos : 0 < L := leastReturn_pos hcop t
  have hL : (R : ZMod A) ^ L * t = t := leastReturn_spec hcop t
  have hmul : ∀ m : ℕ, (R : ZMod A) ^ (L * m) * t = t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, mul_assoc, hL, ih]
  constructor
  · intro hk
    have hmod : (R : ZMod A) ^ (k % L) * t = t := by
      have hdiv : L * (k / L) + k % L = k := Nat.div_add_mod k L
      calc
        (R : ZMod A) ^ (k % L) * t
            = (R : ZMod A) ^ (k % L) * ((R : ZMod A) ^ (L * (k / L)) * t) := by rw [hmul]
        _ = (R : ZMod A) ^ (k % L + L * (k / L)) * t := by rw [← mul_assoc, ← pow_add]
        _ = (R : ZMod A) ^ k * t := by rw [add_comm, hdiv]
        _ = t := hk
    by_contra hndvd
    have hrem_pos : 0 < k % L := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : k % L < L := Nat.mod_lt k hLpos
    exact (not_le_of_gt hrem_lt) (leastReturn_le hcop t hrem_pos hmod)
  · rintro ⟨m, rfl⟩
    exact hmul m

omit [Fact R.Prime] in
/-- The Frobenius orbit cardinality equals the least positive return time. -/
theorem card_frobOrbit_eq_leastReturn (hcop : Nat.Coprime R A) (t : ZMod A) :
    (frobOrbitFinset R A t).card = leastReturn R A hcop t := by
  classical
  set L := leastReturn R A hcop t
  have hLpos : 0 < L := leastReturn_pos hcop t
  let u : (ZMod A)ˣ := ZMod.unitOfCoprime R hcop
  have hu : (u : ZMod A) = (R : ZMod A) := ZMod.coe_unitOfCoprime R hcop
  let f : Fin L → frobOrbitFinset R A t :=
    fun i => ⟨(R : ZMod A) ^ i.val * t, mem_frobOrbitFinset.mpr ⟨i.val, rfl⟩⟩
  have hbij : Function.Bijective f := by
    have hinj_le : ∀ a b : Fin L, a.val ≤ b.val → f a = f b → a = b := by
      intro a b hle hab
      have hval : (R : ZMod A) ^ a.val * t = (R : ZMod A) ^ b.val * t := congrArg Subtype.val hab
      have hdiff : (R : ZMod A) ^ (b.val - a.val) * t = t := by
        have hmul : (u : ZMod A) ^ a.val * ((R : ZMod A) ^ (b.val - a.val) * t) =
            (u : ZMod A) ^ a.val * t := by
          rw [hu, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, ← hval]
        have hunit : IsUnit ((u : ZMod A) ^ a.val) := (u ^ a.val).isUnit
        exact hunit.mul_left_cancel hmul
      have hdvd : L ∣ b.val - a.val := (return_iff_leastReturn_dvd hcop t (b.val - a.val)).mp hdiff
      have hlt : b.val - a.val < L := lt_of_le_of_lt (Nat.sub_le _ _) b.isLt
      have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    refine ⟨?_, ?_⟩
    · intro i j hij
      rcases le_total i.val j.val with hle | hle
      · exact hinj_le i j hle hij
      · exact (hinj_le j i hle hij.symm).symm
    · rintro ⟨t', ht'⟩
      obtain ⟨k, rfl⟩ := mem_frobOrbitFinset.mp ht'
      refine ⟨⟨k % L, Nat.mod_lt k hLpos⟩, Subtype.ext ?_⟩
      change (R : ZMod A) ^ (k % L) * t = (R : ZMod A) ^ k * t
      have hmul : (R : ZMod A) ^ (L * (k / L)) * t = t :=
        (return_iff_leastReturn_dvd hcop t (L * (k / L))).mpr (dvd_mul_right L _)
      calc
        (R : ZMod A) ^ (k % L) * t
            = (R : ZMod A) ^ (k % L) * ((R : ZMod A) ^ (L * (k / L)) * t) := by rw [hmul]
        _ = (R : ZMod A) ^ (k % L + L * (k / L)) * t := by rw [← mul_assoc, ← pow_add]
        _ = (R : ZMod A) ^ k * t := by rw [add_comm, Nat.div_add_mod]
  have hc := Fintype.card_of_bijective hbij
  simpa [Fintype.card_fin, Fintype.card_coe] using hc.symm

/-- The degree of `minpoly (ZMod R) (ζ ^ t.val)` equals the least positive return time. -/
theorem natDegree_minpoly_eq_leastReturn (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    (minpoly (ZMod R) (rootCoord ζ t)).natDegree = leastReturn R A hcop t :=
  (natDegree_minpoly_eq_card_frobOrbit hcop hζ t).trans (card_frobOrbit_eq_leastReturn hcop t)

omit [NeZero A] in
/-- Return condition in terms of the multiplicative order of `R` modulo `addOrderOf t`. -/
theorem return_iff_orderOf_addOrderOf_dvd (t : ZMod A) (k : ℕ) :
    (R : ZMod A) ^ k * t = t ↔ orderOf (R : ZMod (addOrderOf t)) ∣ k := by
  have hRpos : 0 < R := (Fact.out : R.Prime).pos
  have hRk : 1 ≤ R ^ k := Nat.one_le_pow k R hRpos
  have h1 : (R : ZMod A) ^ k * t = t ↔ (R ^ k - 1) • t = 0 := by
    rw [nsmul_eq_mul]
    have hcast : ((R ^ k - 1 : ℕ) : ZMod A) = (R : ZMod A) ^ k - 1 := by
      rw [Nat.cast_sub hRk, Nat.cast_pow, Nat.cast_one]
    rw [hcast, sub_mul, one_mul, sub_eq_zero]
  rw [h1, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  have h2 : addOrderOf t ∣ R ^ k - 1 ↔ R ^ k ≡ 1 [MOD addOrderOf t] :=
    (Nat.modEq_iff_dvd' hRk).symm.trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  rw [h2, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, orderOf_dvd_iff_pow_eq_one]

/-- Exact multiplicative-order formula for the least return time (for all `A > 0` coprime to `R`). -/
theorem leastReturn_eq_orderOf_addOrderOf (hcop : Nat.Coprime R A) (t : ZMod A) :
    leastReturn R A hcop t = orderOf (R : ZMod (addOrderOf t)) := by
  have hadd_pos : 0 < addOrderOf t := (isOfFinAddOrder_of_finite t).addOrderOf_pos
  have : NeZero (addOrderOf t) := ⟨hadd_pos.ne'⟩
  have hdvdA : addOrderOf t ∣ A := by
    rw [addOrderOf_zmod_eq]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left A t.val)
  have hcop_m : Nat.Coprime R (addOrderOf t) := hcop.coprime_dvd_right hdvdA
  have hord_pos : 0 < orderOf (R : ZMod (addOrderOf t)) := by
    let u : (ZMod (addOrderOf t))ˣ := ZMod.unitOfCoprime R hcop_m
    have hfin : IsOfFinOrder (R : ZMod (addOrderOf t)) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨orderOf u, orderOf_pos u, ?_⟩
      rw [← ZMod.coe_unitOfCoprime R hcop_m, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    exact hfin.orderOf_pos
  apply Nat.dvd_antisymm
  · rw [← return_iff_leastReturn_dvd hcop t, return_iff_orderOf_addOrderOf_dvd t]
  · rw [← return_iff_orderOf_addOrderOf_dvd t, return_iff_leastReturn_dvd hcop t]

/-- Degree formula via `addOrderOf t`:
`deg(minpoly (ZMod R) (ζ ^ t.val)) = orderOf (R : ZMod (addOrderOf t))`. -/
theorem natDegree_minpoly_eq_orderOf_addOrderOf (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    (minpoly (ZMod R) (rootCoord ζ t)).natDegree = orderOf (R : ZMod (addOrderOf t)) :=
  (natDegree_minpoly_eq_leastReturn hcop hζ t).trans (leastReturn_eq_orderOf_addOrderOf hcop t)

/-- Degree formula via `A / gcd(A, t.val)`:
`deg(minpoly (ZMod R) (ζ ^ t.val)) = orderOf (R : ZMod (A / Nat.gcd A t.val))`. -/
theorem natDegree_minpoly_eq_orderOf_div_gcd (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    (minpoly (ZMod R) (rootCoord ζ t)).natDegree = orderOf (R : ZMod (A / Nat.gcd A t.val)) := by
  have hord : ∀ {m n : ℕ}, m = n → orderOf (R : ZMod m) = orderOf (R : ZMod n) := by
    rintro m _ rfl
    rfl
  exact (natDegree_minpoly_eq_orderOf_addOrderOf hcop hζ t).trans (hord (addOrderOf_zmod_eq t))

end DegreeAndReturn

section PowerAction

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- Raising a root `ζ ^ t.val` to `b.val` produces `minpoly` at coordinate `b * t`. -/
theorem minpoly_rootCoord_pow_zmod {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A)
    (t b : ZMod A) :
    minpoly (ZMod R) ((rootCoord ζ t) ^ b.val) = minpoly (ZMod R) (rootCoord ζ (b * t)) := by
  rw [rootCoord_pow_zmod hζ t b]

omit [Fact R.Prime] [NeZero A] in
/-- Multiplication by any `b : ZMod A` commutes with Frobenius and respects `frobRel`. -/
theorem frobRel_mul_left (b : ZMod A) {t t' : ZMod A} (h : frobRel R A t t') :
    frobRel R A (b * t) (b * t') := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, by ring⟩

omit [Fact R.Prime] [NeZero A] in
/-- Multiplication by a unit `u : (ZMod A)ˣ` preserves and reflects `frobRel`. -/
theorem frobRel_mul_unit_iff (u : (ZMod A)ˣ) (t t' : ZMod A) :
    frobRel R A ((u : ZMod A) * t) ((u : ZMod A) * t') ↔ frobRel R A t t' := by
  constructor
  · intro h
    have h' := frobRel_mul_left (R := R) (A := A) (↑u⁻¹ : ZMod A) h
    simpa [← mul_assoc] using h'
  · exact frobRel_mul_left (R := R) (A := A) (u : ZMod A)

/-- Power action `b` on Frobenius orbits `ZMod A / frobRel`: sends `[t]` to `[b * t]`. -/
def frobOrbitPow (hcop : Nat.Coprime R A) (b : ZMod A) :
    FrobOrbit R A hcop → FrobOrbit R A hcop :=
  Quotient.map (fun t => b * t) (fun _ _ h => frobRel_mul_left b h)

omit [Fact R.Prime] in
@[simp] theorem frobOrbitPow_mk (hcop : Nat.Coprime R A) (b t : ZMod A) :
    frobOrbitPow hcop b (Quotient.mk (frobSetoid R A hcop) t) =
      Quotient.mk (frobSetoid R A hcop) (b * t) := rfl

omit [NeZero A] in
/-- If two roots of `X^A - 1` have the same minimal polynomial, then their `b`-th powers do too. -/
theorem minpoly_pow_eq_of_minpoly_eq (b : ℕ) {z₁ z₂ : SplitField R A}
    (h : minpoly (ZMod R) z₁ = minpoly (ZMod R) z₂) :
    minpoly (ZMod R) (z₁ ^ b) = minpoly (ZMod R) (z₂ ^ b) := by
  rw [minpoly_eq_iff_exists_frobenius_pow] at h ⊢
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, by rw [← pow_mul, mul_comm, pow_mul]⟩

/-- Canonical power action `b : ZMod A` on monic irreducible divisors `FactorDivisor R A`:
maps `f` to `minpoly (ZMod R) (z ^ b.val)` for any root `z ∈ E` of `f`. -/
noncomputable def factorPow (b : ZMod A) (f : FactorDivisor R A) :
    FactorDivisor R A :=
  let z := Classical.choose (factorDivisor_exists_root f)
  ⟨minpoly (ZMod R) (z ^ b.val),
    minpoly.monic (isIntegral_splitField _),
    minpoly.irreducible (isIntegral_splitField _),
    by
      apply minpoly.dvd
      have hz : Polynomial.aeval z f.1 = 0 := Classical.choose_spec (factorDivisor_exists_root f)
      have hzP : z ^ A = 1 := by
        rw [← mem_rootSet_rootPoly_iff R A z, Polynomial.mem_rootSet_of_ne (rootPoly_ne_zero R A)]
        exact aeval_eq_zero_of_dvd hz f.2.2.2
      rw [← Polynomial.mem_rootSet_of_ne (rootPoly_ne_zero R A), mem_rootSet_rootPoly_iff R A]
      rw [← pow_mul, mul_comm, pow_mul, hzP, one_pow]⟩

/-- `factorPow b f` equals `minpoly (ZMod R) (z ^ b.val)` for EVERY root `z ∈ E` of `f`,
independent of the choice of root `z` and independent of `ζ`. -/
theorem factorPow_eq_minpoly_pow (b : ZMod A) (f : FactorDivisor R A)
    {z : SplitField R A} (hz : Polynomial.aeval z f.1 = 0) :
    (factorPow b f).1 = minpoly (ZMod R) (z ^ b.val) := by
  dsimp [factorPow]
  have hz0 : Polynomial.aeval (Classical.choose (factorDivisor_exists_root f)) f.1 = 0 :=
    Classical.choose_spec (factorDivisor_exists_root f)
  apply minpoly_pow_eq_of_minpoly_eq b.val
  rw [minpoly_eq_of_root f hz0, minpoly_eq_of_root f hz]

/-- `rootFactorEquiv` intertwines `frobOrbitPow hcop b` (`t ↦ b * t`) with `factorPow b`. -/
theorem rootFactorEquiv_frobOrbitPow (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) (b : ZMod A) (q : FrobOrbit R A hcop) :
    rootFactorEquiv hcop hζ (frobOrbitPow hcop b q) =
      factorPow b (rootFactorEquiv hcop hζ q) := by
  induction q using Quotient.inductionOn with
  | h t =>
    apply Subtype.ext
    rw [frobOrbitPow_mk, rootFactorEquiv_mk]
    have hroot : Polynomial.aeval (rootCoord ζ t) (rootFactorEquiv hcop hζ (Quotient.mk _ t)).1 = 0 := by
      rw [rootFactorEquiv_mk]
      exact minpoly.aeval (ZMod R) (rootCoord ζ t)
    rw [factorPow_eq_minpoly_pow b _ hroot, rootCoord_pow_zmod hζ t b]

/-- Changing the chosen primitive root from `ζ₁` to `ζ₂ = ζ₁ ^ u.val` precomposes
`rootFactorEquiv` by the unit orbit action `frobOrbitPow hcop u`. -/
theorem rootFactorEquiv_change_primitiveRoot (hcop : Nat.Coprime R A)
    {ζ₁ ζ₂ : SplitField R A} (hζ₁ : IsPrimitiveRoot ζ₁ A) (hζ₂ : IsPrimitiveRoot ζ₂ A)
    (u : (ZMod A)ˣ) (h : ζ₂ = rootCoord ζ₁ (u : ZMod A)) (q : FrobOrbit R A hcop) :
    rootFactorEquiv hcop hζ₂ q = rootFactorEquiv hcop hζ₁ (frobOrbitPow hcop (u : ZMod A) q) := by
  induction q using Quotient.inductionOn with
  | h t =>
    apply Subtype.ext
    rw [frobOrbitPow_mk, rootFactorEquiv_mk, rootFactorEquiv_mk,
      rootCoord_change_primitiveRoot hζ₁ u h t]

theorem factorPow_one (f : FactorDivisor R A) :
    factorPow (1 : ZMod A) f = f := by
  obtain ⟨z, hz⟩ := factorDivisor_exists_root f
  apply Subtype.ext
  rw [factorPow_eq_minpoly_pow 1 f hz]
  have hzA : z ^ A = 1 := by
    rw [← mem_rootSet_rootPoly_iff R A z, Polynomial.mem_rootSet_of_ne (rootPoly_ne_zero R A)]
    exact aeval_eq_zero_of_dvd hz f.2.2.2
  have h1 : z ^ (1 : ZMod A).val = z := by
    by_cases hA1 : A = 1
    · subst hA1
      have hz1 : z = 1 := by simpa using hzA
      simp [hz1]
    · have hv : (1 : ZMod A).val = 1 := ZMod.val_one'' hA1
      rw [hv, pow_one]
  rw [h1, minpoly_eq_of_root f hz]

theorem factorPow_mul (hcop : Nat.Coprime R A) (b₁ b₂ : ZMod A) (f : FactorDivisor R A) :
    factorPow (b₁ * b₂) f = factorPow b₁ (factorPow b₂ f) := by
  let ζ := primitiveRoot R A hcop
  have hζ := isPrimitiveRoot_primitiveRoot (R := R) (A := A) hcop
  obtain ⟨t, ht⟩ := factorOfCoord_surjective hcop hζ f
  have hq : rootFactorEquiv hcop hζ (Quotient.mk (frobSetoid R A hcop) t) = f := ht
  rw [← hq, ← rootFactorEquiv_frobOrbitPow hcop hζ (b₁ * b₂),
    ← rootFactorEquiv_frobOrbitPow hcop hζ b₂,
    ← rootFactorEquiv_frobOrbitPow hcop hζ b₁]
  congr 1
  rw [frobOrbitPow_mk, frobOrbitPow_mk, frobOrbitPow_mk, mul_assoc]

/-- Raising to a unit power `u : (ZMod A)ˣ` preserves `natDegree` of every monic irreducible divisor. -/
theorem factorPow_unit_natDegree (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ) (f : FactorDivisor R A) :
    (factorPow (u : ZMod A) f).1.natDegree = f.1.natDegree := by
  let ζ := primitiveRoot R A hcop
  have hζ := isPrimitiveRoot_primitiveRoot (R := R) (A := A) hcop
  obtain ⟨t, rfl⟩ := factorOfCoord_surjective hcop hζ f
  have hroot : Polynomial.aeval (rootCoord ζ t) (factorOfCoord hζ t).1 = 0 :=
    minpoly.aeval (ZMod R) (rootCoord ζ t)
  rw [factorPow_eq_minpoly_pow (u : ZMod A) _ hroot, rootCoord_pow_zmod hζ t (u : ZMod A)]
  change (minpoly (ZMod R) (rootCoord ζ ((u : ZMod A) * t))).natDegree =
    (minpoly (ZMod R) (rootCoord ζ t)).natDegree
  rw [natDegree_minpoly_eq_leastReturn hcop hζ, natDegree_minpoly_eq_leastReturn hcop hζ]
  have hret : ∀ k : ℕ, (R : ZMod A) ^ k * ((u : ZMod A) * t) = (u : ZMod A) * t ↔
      (R : ZMod A) ^ k * t = t := by
    intro k
    constructor
    · intro h
      have h' : (u : ZMod A) * ((R : ZMod A) ^ k * t) = (u : ZMod A) * t := by
        simpa [mul_left_comm] using h
      exact u.isUnit.mul_left_cancel h'
    · intro h
      calc
        (R : ZMod A) ^ k * ((u : ZMod A) * t) = (u : ZMod A) * ((R : ZMod A) ^ k * t) := by ring
        _ = (u : ZMod A) * t := by rw [h]
  apply Nat.dvd_antisymm
  · rw [← return_iff_leastReturn_dvd hcop ((u : ZMod A) * t), hret, return_iff_leastReturn_dvd hcop t]
  · rw [← return_iff_leastReturn_dvd hcop t, ← hret, return_iff_leastReturn_dvd hcop ((u : ZMod A) * t)]

end PowerAction

section PrimeCoordinatesAndNoIndependentShifts

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- Coordinate projection `ZMod A →+* ZMod (p i)` when `A = ∏ i, p i`. -/
def primeCoord {ι : Type*} [Fintype ι] {p : ι → ℕ} (hA : A = ∏ i, p i) (i : ι) :
    ZMod A →+* ZMod (p i) :=
  ZMod.castHom (hA ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i))

/-- Active prime coordinates of `t : ZMod A`: `{ i | primeCoord hA i t ≠ 0 }`. -/
def activeSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hA : A = ∏ i, p i) (t : ZMod A) : Finset ι :=
  Finset.univ.filter (fun i => primeCoord hA i t ≠ 0)

omit [Fact R.Prime] [NeZero A] in
/-- Simultaneous Frobenius action in prime coordinates (one single `k` across all `i`). -/
theorem primeCoord_frob {ι : Type*} [Fintype ι] {p : ι → ℕ} (hA : A = ∏ i, p i)
    (i : ι) (k : ℕ) (t : ZMod A) :
    primeCoord hA i ((R : ZMod A) ^ k * t) = (R : ZMod (p i)) ^ k * primeCoord hA i t := by
  simp [primeCoord, map_mul, map_pow, map_natCast]

omit [NeZero A] in
/-- Simultaneous power action `b` in prime coordinates. -/
theorem primeCoord_mul {ι : Type*} [Fintype ι] {p : ι → ℕ} (hA : A = ∏ i, p i)
    (i : ι) (b t : ZMod A) :
    primeCoord hA i (b * t) = primeCoord hA i b * primeCoord hA i t :=
  map_mul (primeCoord hA i) b t

omit [Fact R.Prime] in
/-- Two elements of `ZMod A` coincide iff all their prime coordinates coincide (for `A = ∏ i, p i`
with distinct primes `p i`). -/
theorem eq_iff_forall_primeCoord {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (t₁ t₂ : ZMod A) :
    t₁ = t₂ ↔ ∀ i, primeCoord hA i t₁ = primeCoord hA i t₂ := by
  constructor
  · rintro rfl _; rfl
  · intro h
    rw [← sub_eq_zero]
    set u := t₁ - t₂
    have hu : ∀ i, p i ∣ u.val := by
      intro i
      have hi : primeCoord hA i u = 0 := by
        rw [show u = t₁ - t₂ from rfl, map_sub, h i, sub_self]
      have hcast : (u.val : ZMod (p i)) = 0 := by
        simpa [primeCoord, ZMod.castHom_apply, ZMod.natCast_zmod_val] using hi
      exact (ZMod.natCast_eq_zero_iff u.val (p i)).mp hcast
    have hdvdFinset : ∀ s : Finset ι, (∏ i ∈ s, p i) ∣ u.val := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        have hcop_is : Nat.Coprime (p i) (∏ j ∈ s, p j) :=
          Nat.Coprime.prod_right fun j hj =>
            (Nat.coprime_primes (hp i) (hp j)).mpr (fun heq => hi (hinj heq ▸ hj))
        exact hcop_is.mul_dvd_of_dvd_of_dvd (hu i) ih
    have hdvdA : A ∣ u.val := hA.symm ▸ hdvdFinset Finset.univ
    have hval0 : u.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvdA (ZMod.val_lt u)
    exact (ZMod.val_eq_zero u).mp hval0

omit [Fact R.Prime] in
/-- Simultaneous Frobenius equivalence in prime coordinates: one single `k` for ALL `i`. -/
theorem frobRel_iff_simultaneous_primeCoord {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (t t' : ZMod A) :
    frobRel R A t t' ↔ ∃ k : ℕ, ∀ i, primeCoord hA i t' = (R : ZMod (p i)) ^ k * primeCoord hA i t := by
  unfold frobRel
  refine exists_congr (fun k => ?_)
  rw [eq_iff_forall_primeCoord hp hinj hA]
  simp_rw [primeCoord_frob]

/-- Restricting `ζ ^ t.val` to the `i`-th prime actor power `A / p i` gives `(ζ ^ (A / p i)) ^ tᵢ`. -/
theorem rootCoord_pow_div_prime {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hA : A = ∏ i, p i) {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A)
    (i : ι) (t : ZMod A) :
    (rootCoord ζ t) ^ (A / p i) = (ζ ^ (A / p i)) ^ (primeCoord hA i t).val := by
  have hdvd : p i ∣ A := hA ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  have hcoord_val : (primeCoord hA i t).val = t.val % p i := by
    have hcast : primeCoord hA i t = ((t.val : ℕ) : ZMod (p i)) := by
      have : (t.val : ZMod A) = t := ZMod.natCast_zmod_val t
      conv_lhs => rw [← this]
      simp [primeCoord]
    rw [hcast, ZMod.val_natCast]
  rw [hcoord_val, rootCoord, ← pow_mul, ← pow_mul]
  have hdiv := (Nat.div_add_mod t.val (p i)).symm
  calc
    ζ ^ (t.val * (A / p i))
        = ζ ^ ((p i * (t.val / p i) + t.val % p i) * (A / p i)) := by rw [← hdiv]
    _ = ζ ^ (A * (t.val / p i) + (A / p i) * (t.val % p i)) := by
      congr 1
      have hmul : p i * (A / p i) = A := Nat.mul_div_cancel' hdvd
      calc
        (p i * (t.val / p i) + t.val % p i) * (A / p i)
            = (p i * (A / p i)) * (t.val / p i) + (A / p i) * (t.val % p i) := by ring
        _ = A * (t.val / p i) + (A / p i) * (t.val % p i) := by rw [hmul]
    _ = (ζ ^ A) ^ (t.val / p i) * ζ ^ ((A / p i) * (t.val % p i)) := by
      rw [pow_add, pow_mul]
    _ = ζ ^ ((A / p i) * (t.val % p i)) := by rw [hζ.pow_eq_one, one_pow, one_mul]

/-- The `i`-th prime actor acts nontrivially on `ζ ^ t.val` iff `primeCoord hA i t ≠ 0`. -/
theorem rootCoord_pow_div_prime_ne_one_iff {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) (i : ι) (t : ZMod A) :
    (rootCoord ζ t) ^ (A / p i) ≠ 1 ↔ primeCoord hA i t ≠ 0 := by
  have hdvd : p i ∣ A := hA ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  have : NeZero (p i) := ⟨(hp i).ne_zero⟩
  have hprim_i : IsPrimitiveRoot (ζ ^ (A / p i)) (p i) := by
    have hmul : A = (A / p i) * p i := (Nat.div_mul_cancel hdvd).symm
    exact hζ.pow (NeZero.pos A) hmul
  rw [rootCoord_pow_div_prime hA hζ i t, not_iff_not]
  constructor
  · intro h1
    have hd : p i ∣ (primeCoord hA i t).val := hprim_i.dvd_of_pow_eq_one _ h1
    have h0 : (primeCoord hA i t).val = 0 := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)
    exact (ZMod.val_eq_zero _).mp h0
  · intro h0
    simp [h0]

omit [Fact R.Prime] in
/-- Return condition in prime coordinates: `R^k * t = t` iff `orderOf (R : ZMod (p i)) ∣ k`
for every active prime coordinate `i`. -/
theorem return_iff_forall_active {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (t : ZMod A) (k : ℕ) :
    (R : ZMod A) ^ k * t = t ↔
      ∀ i ∈ activeSupport hA t, orderOf (R : ZMod (p i)) ∣ k := by
  rw [eq_iff_forall_primeCoord hp hinj hA]
  simp_rw [primeCoord_frob]
  constructor
  · intro h i hi
    have hne : primeCoord hA i t ≠ 0 := (Finset.mem_filter.mp hi).2
    have : Fact (p i).Prime := ⟨hp i⟩
    have h1 : (R : ZMod (p i)) ^ k = 1 := by
      have hmul := h i
      exact mul_right_cancel₀ hne (by simpa using hmul)
    exact orderOf_dvd_iff_pow_eq_one.mpr h1
  · intro h i
    by_cases h0 : primeCoord hA i t = 0
    · simp [h0]
    · have hi : i ∈ activeSupport hA t := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
      have hpow : (R : ZMod (p i)) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp (h i hi)
      rw [hpow, one_mul]

omit [Fact R.Prime] in
/-- Squarefree / distinct-primes actor CRT `lcm` formula for `leastReturn`. -/
theorem leastReturn_eq_lcm_active {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (t : ZMod A) :
    leastReturn R A hcop t = (activeSupport hA t).lcm (fun i => orderOf (R : ZMod (p i))) := by
  apply Nat.dvd_antisymm
  · rw [← return_iff_leastReturn_dvd hcop t, return_iff_forall_active hp hinj hA]
    intro i hi
    exact Finset.dvd_lcm hi
  · rw [Finset.lcm_dvd_iff]
    intro i hi
    exact (return_iff_forall_active hp hinj hA t (leastReturn R A hcop t)).mp
      (leastReturn_spec hcop t) i hi

/-- Squarefree / distinct-primes actor CRT `lcm` formula for the degree of the minimal polynomial. -/
theorem natDegree_minpoly_eq_lcm_active {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    (minpoly (ZMod R) (rootCoord ζ t)).natDegree =
      (activeSupport hA t).lcm (fun i => orderOf (R : ZMod (p i))) :=
  (natDegree_minpoly_eq_leastReturn hcop hζ t).trans (leastReturn_eq_lcm_active hcop hp hinj hA t)

/-- Active prime factors of a squarefree `A` for coordinate `t : ZMod A`. -/
def activePrimeFactors (A : ℕ) (t : ZMod A) : Finset ℕ :=
  A.primeFactors.filter (fun p => (t.val : ZMod p) ≠ 0)

/-- Corollary for any `Squarefree A`: `deg(minpoly (ZMod R) (ζ ^ t.val))` equals the `lcm`
of `orderOf (R : ZMod p)` over all `p ∈ A.primeFactors` with `p ∤ t.val`. -/
theorem natDegree_minpoly_eq_lcm_primeFactors (hcop : Nat.Coprime R A) (hsq : Squarefree A)
    {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    (minpoly (ZMod R) (rootCoord ζ t)).natDegree =
      (activePrimeFactors A t).lcm (fun p => orderOf (R : ZMod p)) := by
  let p : { q : ℕ // q ∈ A.primeFactors } → ℕ := Subtype.val
  have hp : ∀ i, (p i).Prime := fun i => Nat.prime_of_mem_primeFactors i.2
  have hinj : Function.Injective p := Subtype.val_injective
  have hA : A = ∏ i : { q : ℕ // q ∈ A.primeFactors }, p i := by
    change A = ∏ i : { q : ℕ // q ∈ A.primeFactors }, (i : ℕ)
    rw [Finset.prod_coe_sort A.primeFactors (fun q => q)]
    exact (Nat.prod_primeFactors_of_squarefree hsq).symm
  rw [natDegree_minpoly_eq_lcm_active hcop hp hinj hA hζ t]
  have hmem : ∀ q : ℕ, q ∈ activePrimeFactors A t ↔
      ∃ hq : q ∈ A.primeFactors, (⟨q, hq⟩ : { q : ℕ // q ∈ A.primeFactors }) ∈ activeSupport hA t := by
    intro q
    simp only [activePrimeFactors, activeSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hq, hne⟩
      refine ⟨hq, ?_⟩
      have hcast : primeCoord hA ⟨q, hq⟩ t = (t.val : ZMod q) := by
        have ht : (t.val : ZMod A) = t := ZMod.natCast_zmod_val t
        conv_lhs => rw [← ht]
        simp [primeCoord]
      simpa [hcast] using hne
    · rintro ⟨hq, hne⟩
      refine ⟨hq, ?_⟩
      have hcast : primeCoord hA ⟨q, hq⟩ t = (t.val : ZMod q) := by
        have ht : (t.val : ZMod A) = t := ZMod.natCast_zmod_val t
        conv_lhs => rw [← ht]
        simp [primeCoord]
      simpa [hcast] using hne
  apply Nat.dvd_antisymm
  · rw [Finset.lcm_dvd_iff]
    intro i hi
    exact Finset.dvd_lcm ((hmem i.1).mpr ⟨i.2, hi⟩)
  · rw [Finset.lcm_dvd_iff]
    intro q hq
    obtain ⟨hq', hi⟩ := (hmem q).mp hq
    exact Finset.dvd_lcm (f := fun i : { q : ℕ // q ∈ A.primeFactors } => orderOf (R : ZMod (p i))) hi

omit [NeZero A] in
/-- Active prime coordinates are preserved by unit powers `u : (ZMod A)ˣ`. -/
theorem activeSupport_mul_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i) (u : (ZMod A)ˣ) (t : ZMod A) :
    activeSupport hA ((u : ZMod A) * t) = activeSupport hA t := by
  ext i
  simp only [activeSupport, Finset.mem_filter, Finset.mem_univ, true_and, primeCoord_mul]
  have : Fact (p i).Prime := ⟨hp i⟩
  have hu : primeCoord hA i (u : ZMod A) ≠ 0 := by
    intro h0
    have h1 : primeCoord hA i ((u : ZMod A) * (↑u⁻¹ : ZMod A)) = 1 := by
      simp
    rw [map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_ne_zero_iff_left hu

omit [Fact R.Prime] [NeZero A] in
/-- Obstruction to independent coordinate shifts: if `t` and `t'` satisfy coordinatewise Frobenius
equations with exponents `k₁, k₂` at two active prime coordinates `i₁, i₂`, then a global Frobenius
relation `frobRel R A t t'` forces `k₁ ≡ k₂ [MOD gcd(d₁, d₂)]`. -/
theorem no_independent_shifts_modEq {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    {t t' : ZMod A} {i₁ i₂ : ι}
    (h1_ne : primeCoord hA i₁ t ≠ 0) (h2_ne : primeCoord hA i₂ t ≠ 0)
    {k₁ k₂ : ℕ}
    (h1 : primeCoord hA i₁ t' = (R : ZMod (p i₁)) ^ k₁ * primeCoord hA i₁ t)
    (h2 : primeCoord hA i₂ t' = (R : ZMod (p i₂)) ^ k₂ * primeCoord hA i₂ t)
    (hrel : frobRel R A t t') :
    k₁ ≡ k₂ [MOD Nat.gcd (orderOf (R : ZMod (p i₁))) (orderOf (R : ZMod (p i₂)))] := by
  obtain ⟨k, rfl⟩ := hrel
  have hmod : ∀ (i : ι) (ki : ℕ), primeCoord hA i t ≠ 0 →
      (R : ZMod (p i)) ^ k * primeCoord hA i t = (R : ZMod (p i)) ^ ki * primeCoord hA i t →
      k ≡ ki [MOD orderOf (R : ZMod (p i))] := by
    intro i ki hne heq
    have : Fact (p i).Prime := ⟨hp i⟩
    have hpow : (R : ZMod (p i)) ^ k = (R : ZMod (p i)) ^ ki := mul_right_cancel₀ hne heq
    have hdvdA : p i ∣ A := hA ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    have hcop_i : Nat.Coprime R (p i) := hcop.coprime_dvd_right hdvdA
    let u : (ZMod (p i))ˣ := ZMod.unitOfCoprime R hcop_i
    have hu_coe : (u : ZMod (p i)) = (R : ZMod (p i)) := ZMod.coe_unitOfCoprime R hcop_i
    have hu_pow : u ^ k = u ^ ki := by
      ext
      simpa [hu_coe] using hpow
    have hord_eq : orderOf u = orderOf (R : ZMod (p i)) := by
      simpa [hu_coe, Units.coeHom_apply] using
        (orderOf_injective (Units.coeHom (ZMod (p i))) Units.val_injective u).symm
    rw [← hord_eq]
    exact pow_eq_pow_iff_modEq.mp hu_pow
  have hm1 := hmod i₁ k₁ h1_ne (by simpa [primeCoord_frob] using h1)
  have hm2 := hmod i₂ k₂ h2_ne (by simpa [primeCoord_frob] using h2)
  exact (hm1.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (hm2.of_dvd (Nat.gcd_dvd_right _ _))

/-- Explicit witness that independent coordinate shifts do NOT preserve minimal polynomials:
for `R = 2`, `A = 15 = 3 * 5`, `t = 1`, `t' = 11`, each prime coordinate of `t'` is a Frobenius
power of the corresponding coordinate of `t` (`k = 1` mod 3, `k = 0` mod 5), yet no single `k`
works simultaneously and `minpoly (ZMod 2) (ζ ^ 1) ≠ minpoly (ZMod 2) (ζ ^ 11)`. -/
theorem exists_coordwise_frob_not_minpoly_eq :
    Nat.Coprime 2 15 ∧
    ∃ (p : Fin 2 → ℕ) (hA : (15 : ℕ) = ∏ i, p i)
      (t t' : ZMod 15),
      (∀ i, (p i).Prime) ∧
      Function.Injective p ∧
      (∀ i, ∃ k : ℕ, primeCoord hA i t' = (2 : ZMod (p i)) ^ k * primeCoord hA i t) ∧
      ¬ frobRel 2 15 t t' ∧
      ∀ {ζ : SplitField 2 15}, IsPrimitiveRoot ζ 15 →
        minpoly (ZMod 2) (rootCoord ζ t) ≠ minpoly (ZMod 2) (rootCoord ζ t') := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcop : Nat.Coprime 2 15 := by decide
  let p : Fin 2 → ℕ := fun i => if i.val = 0 then 3 else 5
  have hA : (15 : ℕ) = ∏ i : Fin 2, p i := by
    simp [p, Fin.prod_univ_two]
  have hnot : ¬ frobRel 2 15 (1 : ZMod 15) (11 : ZMod 15) := by
    intro hrel
    obtain ⟨k, hk⟩ := hrel
    have h4 : (2 : ZMod 15) ^ 4 = 1 := by decide
    have hk' : (2 : ZMod 15) ^ (k % 4) = (11 : ZMod 15) := by
      have hmul : (2 : ZMod 15) ^ (4 * (k / 4)) = 1 := by
        rw [pow_mul, h4, one_pow]
      have hdiv := Nat.div_add_mod k 4
      calc
        (2 : ZMod 15) ^ (k % 4)
            = (2 : ZMod 15) ^ (4 * (k / 4)) * (2 : ZMod 15) ^ (k % 4) := by rw [hmul, one_mul]
        _ = (2 : ZMod 15) ^ (4 * (k / 4) + k % 4) := (pow_add _ _ _).symm
        _ = (2 : ZMod 15) ^ k * 1 := by rw [hdiv, mul_one]
        _ = 11 := hk.symm
    have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
    rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h
    · rw [h] at hk'; exact absurd hk' (by decide)
    · rw [h] at hk'; exact absurd hk' (by decide)
    · rw [h] at hk'; exact absurd hk' (by decide)
    · rw [h] at hk'; exact absurd hk' (by decide)
  refine ⟨hcop, p, hA, (1 : ZMod 15), (11 : ZMod 15), ?_, ?_, ?_, hnot, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  · rintro ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · refine ⟨1, ?_⟩
      rw [show (11 : ZMod 15) = ((11 : ℕ) : ZMod 15) from rfl, map_natCast, map_one]
      exact (by decide : ((11 : ℕ) : ZMod 3) = (2 : ZMod 3) ^ 1 * (1 : ZMod 3))
    · refine ⟨0, ?_⟩
      rw [show (11 : ZMod 15) = ((11 : ℕ) : ZMod 15) from rfl, map_natCast, map_one]
      exact (by decide : ((11 : ℕ) : ZMod 5) = (2 : ZMod 5) ^ 0 * (1 : ZMod 5))
  · intro ζ hζ hmp
    exact hnot ((minpoly_rootCoord_eq_iff hζ 1 11).mp hmp)

end PrimeCoordinatesAndNoIndependentShifts

end Kourovka1599.RootCoordinates
