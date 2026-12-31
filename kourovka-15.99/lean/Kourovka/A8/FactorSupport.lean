import Kourovka.RootCoordinates
import Kourovka.A8.RootBlockLink

/-!
# G8: FactorSupport — Marked support of an actual simple factor

For a prime `R` (`[Fact R.Prime]`), a positive integer `A` (`[NeZero A]`) coprime to `R`, and a
finite family of distinct actor primes `p : ι → ℕ` with `A = ∏ i, p i`:

1. **Explicit CRT bijection (`crtRingEquiv`, `crtEquiv`)**: the family of projections
   `primeCoord hA : ∀ i, ZMod A →+* ZMod (p i)` assembles into a ring equivalence
   `ZMod A ≃+* ∀ i, ZMod (p i)` (injective via `eq_iff_forall_primeCoord`, surjective by
   cardinality). Every `S : Finset ι` is realized by `coordOfSupport hp hinj hA S : ZMod A`,
   which evaluates to `1` on `S` and `0` outside `S`, hence has `activeSupport = S`.

2. **Marked support of an actual irreducible divisor (`factorSupport`)**: for every
   `f : FactorDivisor R A`, `factorSupport hcop hp hA f : Finset ι` is defined via the
   Frobenius-orbit bijection `rootFactorEquiv`. It is independent of both the Frobenius orbit
   representative and the choice of primitive `A`-th root `ζ`, satisfies
   - `factorSupport hcop hp hA (factorOfCoord hζ t) = activeSupport hA t`,
   - `f.1.natDegree = (factorSupport hcop hp hA f).lcm (fun i => orderOf (R : ZMod (p i)))`,
   - `i ∈ factorSupport hcop hp hA f ↔ z ^ (A / p i) ≠ 1` for every root `z` of `f` in
     `SplitField R A`,
   - `factorSupport hcop hp hA f = ∅ ↔ f = trivialFactor R A` (`f.1 = X - 1`), with
     `f.1.natDegree = 1`, uniqueness of the empty-support divisor, and the degree-1 converse
     whenever every actor prime has `1 < orderOf (R : ZMod (p i))`,
   - surjectivity: every `S : Finset ι` is realized by `factorOfSupport hcop hp hinj hA S`.

3. **Unit power invariance**: raising a factor to any actor unit `u : (ZMod A)ˣ` via
   `factorPow (u : ZMod A)` (and `RootBlockLink.unitBlockEquiv hcop u`) preserves `factorSupport`.
-/

noncomputable section

namespace Kourovka.A8.FactorSupport

open Polynomial
open scoped BigOperators
open Kourovka1599.RootCoordinates
open Kourovka.A8.SimpleSplit
open Kourovka.A8.RootBlockLink

section CRTBijection

variable {A : ℕ} [NeZero A]

/-- The explicit CRT ring homomorphism `ZMod A →+* ∀ i, ZMod (p i)` given coordinatewise by
`primeCoord hA i`. -/
def crtHom {ι : Type*} [Fintype ι] {p : ι → ℕ} (hA : A = ∏ i, p i) :
    ZMod A →+* ∀ i, ZMod (p i) :=
  RingHom.pi (primeCoord hA)

omit [NeZero A] in
@[simp]
theorem crtHom_apply {ι : Type*} [Fintype ι] {p : ι → ℕ} (hA : A = ∏ i, p i)
    (t : ZMod A) (i : ι) :
    crtHom hA t i = primeCoord hA i t :=
  rfl

theorem crtHom_injective {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i) :
    Function.Injective (crtHom hA) := by
  intro t₁ t₂ h
  exact (eq_iff_forall_primeCoord hp hinj hA t₁ t₂).mpr (fun i => congrFun h i)

theorem crtHom_bijective {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i) :
    Function.Bijective (crtHom hA) := by
  classical
  have : ∀ i, NeZero (p i) := fun i => ⟨(hp i).ne_zero⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨crtHom_injective hp hinj hA, ?_⟩
  rw [ZMod.card A, Fintype.card_pi]
  simpa [ZMod.card] using hA

/-- Explicit CRT ring isomorphism `ZMod A ≃+* ∀ i, ZMod (p i)` whose forward map is
`t ↦ (fun i => primeCoord hA i t)`. -/
def crtRingEquiv {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i) :
    ZMod A ≃+* ∀ i, ZMod (p i) :=
  RingEquiv.ofBijective (crtHom hA) (crtHom_bijective hp hinj hA)

/-- Explicit CRT bijection `ZMod A ≃ ∀ i, ZMod (p i)` given by `primeCoord hA`. -/
def crtEquiv {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i) :
    ZMod A ≃ ∀ i, ZMod (p i) :=
  (crtRingEquiv hp hinj hA).toEquiv

@[simp]
theorem crtRingEquiv_apply {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (t : ZMod A) (i : ι) :
    crtRingEquiv hp hinj hA t i = primeCoord hA i t :=
  rfl

@[simp]
theorem crtEquiv_apply {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (t : ZMod A) (i : ι) :
    crtEquiv hp hinj hA t i = primeCoord hA i t :=
  rfl

@[simp]
theorem primeCoord_crtRingEquiv_symm {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (v : ∀ i, ZMod (p i)) (i : ι) :
    primeCoord hA i ((crtRingEquiv hp hinj hA).symm v) = v i :=
  congrFun ((crtRingEquiv hp hinj hA).apply_symm_apply v) i

@[simp]
theorem primeCoord_crtEquiv_symm {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (v : ∀ i, ZMod (p i)) (i : ι) :
    primeCoord hA i ((crtEquiv hp hinj hA).symm v) = v i :=
  congrFun ((crtEquiv hp hinj hA).apply_symm_apply v) i

@[simp]
theorem crtEquiv_symm_primeCoord {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (t : ZMod A) :
    (crtEquiv hp hinj hA).symm (fun i => primeCoord hA i t) = t :=
  (crtEquiv hp hinj hA).symm_apply_apply t

/-- Indicator tuple in `∏ i, ZMod (p i)` equal to `1` on `S` and `0` outside `S`. -/
def indicatorTuple {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι) :
    ∀ i, ZMod (p i) :=
  fun i => if i ∈ S then 1 else 0

/-- The unique coordinate in `ZMod A` whose `i`-th prime coordinate is `1` for `i ∈ S`
and `0` for `i ∉ S`. -/
def coordOfSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (S : Finset ι) : ZMod A :=
  (crtEquiv hp hinj hA).symm (indicatorTuple p S)

@[simp]
theorem primeCoord_coordOfSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (S : Finset ι) (i : ι) :
    primeCoord hA i (coordOfSupport hp hinj hA S) = if i ∈ S then 1 else 0 :=
  primeCoord_crtEquiv_symm hp hinj hA (indicatorTuple p S) i

@[simp]
theorem activeSupport_coordOfSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (S : Finset ι) :
    activeSupport hA (coordOfSupport hp hinj hA S) = S := by
  ext i
  have : Fact (p i).Prime := ⟨hp i⟩
  simp only [activeSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    primeCoord_coordOfSupport]
  split_ifs with hi
  · simp [hi]
  · simp [hi]

theorem exists_coord_activeSupport_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (S : Finset ι) :
    ∃ t : ZMod A, (∀ i, primeCoord hA i t = if i ∈ S then 1 else 0) ∧
      activeSupport hA t = S :=
  ⟨coordOfSupport hp hinj hA S,
    primeCoord_coordOfSupport hp hinj hA S,
    activeSupport_coordOfSupport hp hinj hA S⟩

end CRTBijection

section FactorSupportDefinition

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

omit [Fact R.Prime] [NeZero A] in
/-- Multiplying by `R ^ k` preserves `activeSupport`, because `R` is a unit at every prime `p i`. -/
theorem activeSupport_frob_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    (k : ℕ) (t : ZMod A) :
    activeSupport hA ((R : ZMod A) ^ k * t) = activeSupport hA t := by
  let u : (ZMod A)ˣ := ZMod.unitOfCoprime R hcop
  have hu : ((u ^ k : (ZMod A)ˣ) : ZMod A) = (R : ZMod A) ^ k := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  rw [← hu]
  exact activeSupport_mul_unit hp hA (u ^ k) t

omit [Fact R.Prime] [NeZero A] in
/-- Frobenius-equivalent coordinates in `ZMod A` have the same `activeSupport`. -/
theorem activeSupport_eq_of_frobRel {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    {t t' : ZMod A} (hrel : frobRel R A t t') :
    activeSupport hA t' = activeSupport hA t := by
  obtain ⟨k, rfl⟩ := hrel
  exact activeSupport_frob_pow hcop hp hA k t

/-- Coordinates producing the same minimal polynomial over `ZMod R` have the same `activeSupport`,
for any primitive `A`-th root `ζ`. -/
theorem activeSupport_eq_of_minpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) {t t' : ZMod A}
    (hmp : minpoly (ZMod R) (rootCoord ζ t) = minpoly (ZMod R) (rootCoord ζ t')) :
    activeSupport hA t = activeSupport hA t' :=
  (activeSupport_eq_of_frobRel hcop hp hA ((minpoly_rootCoord_eq_iff hζ t t').mp hmp)).symm

/-- Marked support descended to Frobenius orbits `FrobOrbit R A hcop`. -/
def orbitSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i) :
    FrobOrbit R A hcop → Finset ι :=
  Quotient.lift (activeSupport hA) (fun _ _ h => (activeSupport_eq_of_frobRel hcop hp hA h).symm)

omit [Fact R.Prime] in
@[simp]
theorem orbitSupport_mk {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i) (t : ZMod A) :
    orbitSupport hcop hp hA (Quotient.mk (frobSetoid R A hcop) t) = activeSupport hA t :=
  rfl

/-- Marked support of an actual monic irreducible divisor `f : FactorDivisor R A`, defined via
the Frobenius-orbit bijection `rootFactorEquiv`. Independent of the choice of primitive root `ζ`. -/
def factorSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    (f : FactorDivisor R A) : Finset ι :=
  orbitSupport hcop hp hA ((rootFactorEquiv hcop (isPrimitiveRoot_primitiveRoot hcop)).symm f)

/-- `factorSupport` agrees with `orbitSupport` under `rootFactorEquiv hcop hζ` for EVERY primitive
`A`-th root `ζ` in `SplitField R A` (primitive-root invariance). -/
theorem factorSupport_rootFactorEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (q : FrobOrbit R A hcop) :
    factorSupport hcop hp hA (rootFactorEquiv hcop hζ q) = orbitSupport hcop hp hA q := by
  let ζ₀ := primitiveRoot R A hcop
  have hζ₀ : IsPrimitiveRoot ζ₀ A := isPrimitiveRoot_primitiveRoot hcop
  obtain ⟨u, hu, -⟩ := exists_unique_unit_of_isPrimitiveRoot hcop hζ₀ hζ
  rw [rootFactorEquiv_change_primitiveRoot hcop hζ₀ hζ u hu q]
  unfold factorSupport
  rw [(rootFactorEquiv hcop hζ₀).symm_apply_apply]
  induction q using Quotient.inductionOn with
  | h t =>
    rw [frobOrbitPow_mk, orbitSupport_mk, orbitSupport_mk]
    exact activeSupport_mul_unit hp hA u t

/-- Exact coordinate evaluation theorem: `factorSupport (factorOfCoord hζ t) = activeSupport hA t`
for any primitive `A`-th root `ζ` and any coordinate `t : ZMod A`. -/
@[simp]
theorem factorSupport_factorOfCoord {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) (t : ZMod A) :
    factorSupport hcop hp hA (factorOfCoord hζ t) = activeSupport hA t := by
  have hf : factorOfCoord hζ t = rootFactorEquiv hcop hζ (Quotient.mk (frobSetoid R A hcop) t) :=
    rfl
  rw [hf, factorSupport_rootFactorEquiv hcop hp hA hζ, orbitSupport_mk]

/-- Intrinsic, coordinate-free characterization of `factorSupport`: an index `i` lies in
`factorSupport hcop hp hA f` iff the `i`-th prime actor power `A / p i` acts nontrivially on
any (equivalently every) root `z ∈ SplitField R A` of `f`. -/
theorem mem_factorSupport_iff_root_pow_div_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℕ} (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    (f : FactorDivisor R A) {z : SplitField R A} (hz : Polynomial.aeval z f.1 = 0) (i : ι) :
    i ∈ factorSupport hcop hp hA f ↔ z ^ (A / p i) ≠ 1 := by
  let ζ := primitiveRoot R A hcop
  have hζ : IsPrimitiveRoot ζ A := isPrimitiveRoot_primitiveRoot hcop
  have hzP : z ∈ (rootPoly R A).rootSet (SplitField R A) := by
    rw [Polynomial.mem_rootSet_of_ne (rootPoly_ne_zero R A)]
    obtain ⟨q, hq⟩ := f.2.2.2
    have hmul := congrArg (Polynomial.aeval z) hq
    rw [map_mul, hz, zero_mul] at hmul
    exact hmul
  obtain ⟨t, ht⟩ := rootCoord_surjective_rootSet hcop hζ hzP
  have hf : f = factorOfCoord hζ t := by
    apply Subtype.ext
    change f.1 = minpoly (ZMod R) (rootCoord ζ t)
    rw [ht]
    exact (minpoly_eq_of_root f hz).symm
  rw [hf, factorSupport_factorOfCoord hcop hp hA hζ t, ← ht,
    rootCoord_pow_div_prime_ne_one_iff hp hA hζ i t]
  simp [activeSupport]

/-- Exact degree formula for an actual monic irreducible divisor in terms of its marked support:
`f.1.natDegree = (factorSupport f).lcm (fun i => orderOf (R : ZMod (p i)))`. -/
theorem natDegree_eq_lcm_factorSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (f : FactorDivisor R A) :
    f.1.natDegree = (factorSupport hcop hp hA f).lcm (fun i => orderOf (R : ZMod (p i))) := by
  let ζ := primitiveRoot R A hcop
  have hζ : IsPrimitiveRoot ζ A := isPrimitiveRoot_primitiveRoot hcop
  obtain ⟨t, rfl⟩ := factorOfCoord_surjective hcop hζ f
  rw [factorSupport_factorOfCoord hcop hp hA hζ t]
  exact natDegree_minpoly_eq_lcm_active hcop hp hinj hA hζ t

end FactorSupportDefinition

section TrivialFactorAndRealization

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- The trivial linear factor `X - 1` as an actual element of `FactorDivisor R A`. -/
def trivialFactor (R A : ℕ) [Fact R.Prime] [NeZero A] : FactorDivisor R A :=
  ⟨Polynomial.X - 1,
    by simpa [Polynomial.C_1] using Polynomial.monic_X_sub_C (1 : ZMod R),
    by simpa [Polynomial.C_1] using Polynomial.irreducible_X_sub_C (1 : ZMod R),
    by
      rw [show (Polynomial.X - 1 : Polynomial (ZMod R)) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.dvd_iff_isRoot]
      simp [rootPoly]⟩

@[simp]
theorem trivialFactor_val : (trivialFactor R A).1 = Polynomial.X - 1 :=
  rfl

@[simp]
theorem trivialFactor_natDegree : (trivialFactor R A).1.natDegree = 1 := by
  simpa [trivialFactor_val, Polynomial.C_1] using Polynomial.natDegree_X_sub_C (1 : ZMod R)

@[simp]
theorem factorOfCoord_zero {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A) :
    factorOfCoord hζ 0 = trivialFactor R A := by
  apply Subtype.ext
  change minpoly (ZMod R) (rootCoord ζ 0) = (trivialFactor R A).1
  rw [rootCoord_zero]
  exact minpoly_eq_of_root (trivialFactor R A) (by simp [trivialFactor_val])

omit [Fact R.Prime] in
theorem activeSupport_eq_empty_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
    (t : ZMod A) :
    activeSupport hA t = ∅ ↔ t = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [activeSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  rw [eq_iff_forall_primeCoord hp hinj hA t 0]
  simp

@[simp]
theorem factorSupport_trivialFactor {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i) :
    factorSupport hcop hp hA (trivialFactor R A) = ∅ := by
  let ζ := primitiveRoot R A hcop
  have hζ : IsPrimitiveRoot ζ A := isPrimitiveRoot_primitiveRoot hcop
  rw [← factorOfCoord_zero hζ, factorSupport_factorOfCoord hcop hp hA hζ 0]
  ext i
  simp [activeSupport]

/-- A factor divisor has empty marked support iff it is the trivial factor `X - 1`. -/
theorem factorSupport_eq_empty_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (f : FactorDivisor R A) :
    factorSupport hcop hp hA f = ∅ ↔ f = trivialFactor R A := by
  let ζ := primitiveRoot R A hcop
  have hζ : IsPrimitiveRoot ζ A := isPrimitiveRoot_primitiveRoot hcop
  obtain ⟨t, rfl⟩ := factorOfCoord_surjective hcop hζ f
  rw [factorSupport_factorOfCoord hcop hp hA hζ t, activeSupport_eq_empty_iff hp hinj hA t]
  constructor
  · rintro rfl
    exact factorOfCoord_zero hζ
  · intro h
    have hmp : minpoly (ZMod R) (rootCoord ζ 0) = minpoly (ZMod R) (rootCoord ζ t) :=
      congrArg Subtype.val ((factorOfCoord_zero hζ).trans h.symm)
    obtain ⟨k, hk⟩ := (minpoly_rootCoord_eq_iff hζ 0 t).mp hmp
    simpa using hk

/-- Equivalent polynomial-level form: empty marked support iff `f.1 = X - 1`. -/
theorem factorSupport_eq_empty_iff_eq_X_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℕ} (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (f : FactorDivisor R A) :
    factorSupport hcop hp hA f = ∅ ↔ f.1 = Polynomial.X - 1 := by
  rw [factorSupport_eq_empty_iff hcop hp hinj hA f, Subtype.ext_iff, trivialFactor_val]

/-- Empty marked support forces degree `1`. -/
theorem natDegree_eq_one_of_factorSupport_eq_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℕ} (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) {f : FactorDivisor R A} (hempty : factorSupport hcop hp hA f = ∅) :
    f.1.natDegree = 1 := by
  rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA f, hempty, Finset.lcm_empty]

/-- Uniqueness of the trivial factor: `trivialFactor R A` (`X - 1`) is the unique element of
`FactorDivisor R A` with empty marked support. -/
theorem existsUnique_factorSupport_eq_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℕ} (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) :
    ∃! f : FactorDivisor R A, factorSupport hcop hp hA f = ∅ :=
  ⟨trivialFactor R A, factorSupport_trivialFactor hcop hp hA,
    fun f hf => (factorSupport_eq_empty_iff hcop hp hinj hA f).mp hf⟩

/-- Degree-1 converse under the hypothesis that no actor prime has multiplicative order `1`
(equivalently, `(R : ZMod (p i)) ≠ 1` for all `i`): `f.1.natDegree = 1` iff `factorSupport f = ∅`. -/
theorem natDegree_eq_one_iff_factorSupport_eq_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℕ} (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hord : ∀ i, 1 < orderOf (R : ZMod (p i)))
    (f : FactorDivisor R A) :
    f.1.natDegree = 1 ↔ factorSupport hcop hp hA f = ∅ := by
  constructor
  · intro hdeg
    rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA f] at hdeg
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hdvd : orderOf (R : ZMod (p i)) ∣ 1 := hdeg ▸ Finset.dvd_lcm hi
    have hle : orderOf (R : ZMod (p i)) ≤ 1 := Nat.le_of_dvd one_pos hdvd
    exact (not_le_of_gt (hord i)) hle
  · exact natDegree_eq_one_of_factorSupport_eq_empty hcop hp hinj hA

/-- Under `∀ i, 1 < orderOf (R : ZMod (p i))`, `trivialFactor R A` (`X - 1`) is the unique
degree-1 factor in `FactorDivisor R A`. -/
theorem natDegree_eq_one_iff_eq_trivialFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℕ} (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (hord : ∀ i, 1 < orderOf (R : ZMod (p i)))
    (f : FactorDivisor R A) :
    f.1.natDegree = 1 ↔ f = trivialFactor R A :=
  (natDegree_eq_one_iff_factorSupport_eq_empty hcop hp hinj hA hord f).trans
    (factorSupport_eq_empty_iff hcop hp hinj hA f)

/-- Concrete factor divisor realizing a chosen support `S : Finset ι`, built from
`coordOfSupport hp hinj hA S` (which has coordinate `1` on `S` and `0` elsewhere). -/
def factorOfSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (S : Finset ι) : FactorDivisor R A :=
  factorOfCoord (isPrimitiveRoot_primitiveRoot hcop) (coordOfSupport hp hinj hA S)

@[simp]
theorem factorSupport_factorOfSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (S : Finset ι) :
    factorSupport hcop hp hA (factorOfSupport hcop hp hinj hA S) = S := by
  unfold factorOfSupport
  rw [factorSupport_factorOfCoord hcop hp hA (isPrimitiveRoot_primitiveRoot hcop),
    activeSupport_coordOfSupport hp hinj hA S]

theorem factorSupport_surjective {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) :
    Function.Surjective (factorSupport hcop hp hA) :=
  fun S => ⟨factorOfSupport hcop hp hinj hA S, factorSupport_factorOfSupport hcop hp hinj hA S⟩

/-- Every chosen support `S : Finset ι` is realized by an actual factor `f : FactorDivisor R A`
of degree `S.lcm (fun i => orderOf (R : ZMod (p i)))`. -/
theorem exists_factor_with_support {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hA : A = ∏ i, p i) (S : Finset ι) :
    ∃ f : FactorDivisor R A,
      factorSupport hcop hp hA f = S ∧
      f.1.natDegree = S.lcm (fun i => orderOf (R : ZMod (p i))) := by
  refine ⟨factorOfSupport hcop hp hinj hA S, factorSupport_factorOfSupport hcop hp hinj hA S, ?_⟩
  rw [natDegree_eq_lcm_factorSupport hcop hp hinj hA, factorSupport_factorOfSupport]

end TrivialFactorAndRealization

section PowerActionPreservation

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- Raising a factor to any `b : ZMod A` intersects its marked support with `activeSupport hA b`. -/
theorem factorSupport_factorPow {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    (b : ZMod A) (f : FactorDivisor R A) :
    factorSupport hcop hp hA (factorPow b f) =
      activeSupport hA b ∩ factorSupport hcop hp hA f := by
  let ζ := primitiveRoot R A hcop
  have hζ : IsPrimitiveRoot ζ A := isPrimitiveRoot_primitiveRoot hcop
  obtain ⟨t, rfl⟩ := factorOfCoord_surjective hcop hζ f
  have hpow : factorPow b (factorOfCoord hζ t) = factorOfCoord hζ (b * t) := by
    have hq := rootFactorEquiv_frobOrbitPow hcop hζ b (Quotient.mk (frobSetoid R A hcop) t)
    exact hq.symm
  rw [hpow, factorSupport_factorOfCoord hcop hp hA hζ, factorSupport_factorOfCoord hcop hp hA hζ]
  ext i
  have : Fact (p i).Prime := ⟨hp i⟩
  simp [activeSupport, primeCoord_mul]

/-- Raising any factor `f : FactorDivisor R A` to any actor unit `u : (ZMod A)ˣ` via A13
`factorPow` preserves `factorSupport`. -/
@[simp]
theorem factorSupport_factorPow_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    (u : (ZMod A)ˣ) (f : FactorDivisor R A) :
    factorSupport hcop hp hA (factorPow (u : ZMod A) f) = factorSupport hcop hp hA f := by
  let ζ := primitiveRoot R A hcop
  have hζ : IsPrimitiveRoot ζ A := isPrimitiveRoot_primitiveRoot hcop
  obtain ⟨t, rfl⟩ := factorOfCoord_surjective hcop hζ f
  have hpow : factorPow (u : ZMod A) (factorOfCoord hζ t) = factorOfCoord hζ ((u : ZMod A) * t) := by
    have hq := rootFactorEquiv_frobOrbitPow hcop hζ (u : ZMod A)
      (Quotient.mk (frobSetoid R A hcop) t)
    exact hq.symm
  rw [hpow, factorSupport_factorOfCoord hcop hp hA hζ, factorSupport_factorOfCoord hcop hp hA hζ]
  exact activeSupport_mul_unit hp hA u t

/-- Equivalent form for `RootBlockLink.unitBlockEquiv hcop u` on `SimpleSplit.Divisor (ZMod R) A`. -/
@[simp]
theorem factorSupport_unitBlockEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (hcop : Nat.Coprime R A) (hp : ∀ i, (p i).Prime) (hA : A = ∏ i, p i)
    (u : (ZMod A)ˣ) (f : Divisor (ZMod R) A) :
    factorSupport hcop hp hA (unitBlockEquiv hcop u f) = factorSupport hcop hp hA f :=
  factorSupport_factorPow_unit hcop hp hA u f

end PowerActionPreservation

end Kourovka.A8.FactorSupport
