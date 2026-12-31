import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple summand splitting for finite-order linear endomorphisms (`A12: SimpleSplit`)

For a field `F`, a finite-dimensional `F`-vector space `V`, and a linear endomorphism
`T : Module.End F V` satisfying `T ^ A = 1` with `(A : F) ≠ 0` (equivalently `X ^ A - 1`
separable over `F`, which for a finite field `F` holds whenever `Nat.Coprime A (ringChar F)`):

* `X ^ A - 1` is separable and squarefree, so `T` is semisimple via
  `Module.End.isSemisimple_of_squarefree_aeval_eq_zero`.
* Factoring `X ^ A - 1` into monic irreducibles yields a monic irreducible divisor `f`
  and a nonzero vector `v : V` killed by `aeval T f`.
* The `F`-linear map `q ↦ aeval T q v` descends to an injective `F`-linear map
  `blockHom : AdjoinRoot f →ₗ[F] V` (injective by Bézout's identity) intertwining
  multiplication by `AdjoinRoot.root f` with `T`, whose range is a simple `T`-invariant
  submodule.
* By `Module.End.isSemisimple_iff` and `Submodule.prodEquivOfIsCompl`, `splitOne` produces
  a `T`-invariant complement `W` with `V ≃ₗ[F] AdjoinRoot f × W`, restricted `(T.restrict hW) ^ A = 1`,
  and strictly smaller `Module.finrank F W < Module.finrank F V`.
* By strong induction on `Module.finrank F V`, `decomp_exists` produces a finite list `L` of
  monic irreducible divisors of `X ^ A - 1` whose degrees sum to `Module.finrank F V` and whose
  nested product block operator intertwines `T`. Conversely, `decomp_realize` realizes every
  such list on any space of matching dimension.
-/

noncomputable section

open Polynomial

namespace Kourovka.A8.SimpleSplit

universe u v w

section PolynomialAndCoprime

/-- The annihilating polynomial `X ^ A - 1` over `F`. -/
def polyPowSubOne (F : Type u) [CommRing F] (A : ℕ) : F[X] :=
  X ^ A - 1

theorem pos_of_cast_ne_zero {F : Type u} [Field F] {A : ℕ} (hA : (A : F) ≠ 0) : 0 < A := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  exact hA (by simp)

theorem monic_polyPowSubOne {F : Type u} [CommRing F] {A : ℕ} (hA : 0 < A) :
    (polyPowSubOne F A).Monic := by
  simpa [polyPowSubOne, Polynomial.C_1] using Polynomial.monic_X_pow_sub_C (1 : F) hA.ne'

theorem polyPowSubOne_ne_zero {F : Type u} [Field F] {A : ℕ} (hA : 0 < A) :
    polyPowSubOne F A ≠ 0 :=
  (monic_polyPowSubOne hA).ne_zero

theorem cast_ne_zero_iff_not_ringChar_dvd {F : Type u} [Field F] {A : ℕ} :
    (A : F) ≠ 0 ↔ ¬ ringChar F ∣ A := by
  rw [ne_eq, CharP.cast_eq_zero_iff F (ringChar F) A]

theorem cast_ne_zero_of_coprime_charP {F : Type u} [Field F] (p : ℕ) [CharP F p]
    [Fact p.Prime] {A : ℕ} (hcop : Nat.Coprime A p) : (A : F) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff F p A]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hcop.symm

theorem cast_ne_zero_of_finite_coprime_ringChar {F : Type u} [Field F] [Finite F]
    {A : ℕ} (hcop : Nat.Coprime A (ringChar F)) : (A : F) ≠ 0 := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact cast_ne_zero_of_coprime_charP (ringChar F) hcop

theorem pos_of_finite_coprime_ringChar {F : Type u} [Field F] [Finite F]
    {A : ℕ} (hcop : Nat.Coprime A (ringChar F)) : 0 < A :=
  pos_of_cast_ne_zero (cast_ne_zero_of_finite_coprime_ringChar hcop)

theorem separable_polyPowSubOne_iff {F : Type u} [Field F] {A : ℕ} :
    (polyPowSubOne F A).Separable ↔ (A : F) ≠ 0 :=
  Polynomial.X_pow_sub_one_separable_iff

theorem separable_polyPowSubOne {F : Type u} [Field F] {A : ℕ} (hA : (A : F) ≠ 0) :
    (polyPowSubOne F A).Separable :=
  separable_polyPowSubOne_iff.mpr hA

theorem squarefree_polyPowSubOne {F : Type u} [Field F] {A : ℕ} (hA : (A : F) ≠ 0) :
    Squarefree (polyPowSubOne F A) :=
  (separable_polyPowSubOne hA).squarefree

theorem separable_polyPowSubOne_of_coprime {F : Type u} [Field F] [Finite F]
    {A : ℕ} (hcop : Nat.Coprime A (ringChar F)) :
    (polyPowSubOne F A).Separable :=
  separable_polyPowSubOne (cast_ne_zero_of_finite_coprime_ringChar hcop)

theorem squarefree_polyPowSubOne_of_coprime {F : Type u} [Field F] [Finite F]
    {A : ℕ} (hcop : Nat.Coprime A (ringChar F)) :
    Squarefree (polyPowSubOne F A) :=
  (separable_polyPowSubOne_of_coprime hcop).squarefree

theorem aeval_polyPowSubOne_eq_zero {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] {A : ℕ} {T : Module.End F V} (hT : T ^ A = 1) :
    Polynomial.aeval T (polyPowSubOne F A) = 0 := by
  simp [polyPowSubOne, hT]

theorem isSemisimple_of_pow_eq_one {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] {A : ℕ} (hA : (A : F) ≠ 0)
    {T : Module.End F V} (hT : T ^ A = 1) :
    T.IsSemisimple :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (squarefree_polyPowSubOne hA) (aeval_polyPowSubOne_eq_zero hT)

end PolynomialAndCoprime

section Intertwining

/-- A linear equivalence `e : V ≃ₗ[F] W` intertwines endomorphisms `T` and `S`
when `e ∘ T = S ∘ e`. -/
def Intertwines {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) (T : Module.End F V) (S : Module.End F W) : Prop :=
  e.toLinearMap ∘ₗ T = S ∘ₗ e.toLinearMap

theorem Intertwines.apply {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {e : V ≃ₗ[F] W} {T : Module.End F V} {S : Module.End F W}
    (h : Intertwines e T S) (x : V) :
    e (T x) = S (e x) :=
  LinearMap.congr_fun h x

theorem Intertwines.of_apply {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {e : V ≃ₗ[F] W} {T : Module.End F V} {S : Module.End F W}
    (h : ∀ x : V, e (T x) = S (e x)) :
    Intertwines e T S :=
  LinearMap.ext h

theorem Intertwines.refl {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] (T : Module.End F V) :
    Intertwines (LinearEquiv.refl F V) T T :=
  rfl

theorem Intertwines.symm {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {e : V ≃ₗ[F] W} {T : Module.End F V} {S : Module.End F W}
    (h : Intertwines e T S) :
    Intertwines e.symm S T := by
  refine Intertwines.of_apply fun y => ?_
  apply e.injective
  rw [e.apply_symm_apply, h.apply, e.apply_symm_apply]

theorem Intertwines.trans {F : Type u} [Field F] {V : Type v} {W : Type w} {Z : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {e₁ : V ≃ₗ[F] W} {e₂ : W ≃ₗ[F] Z}
    {T : Module.End F V} {S : Module.End F W} {U : Module.End F Z}
    (h₁ : Intertwines e₁ T S) (h₂ : Intertwines e₂ S U) :
    Intertwines (e₁.trans e₂) T U := by
  refine Intertwines.of_apply fun x => ?_
  simp [h₁.apply, h₂.apply]

theorem Intertwines.prodCongr {F : Type u} [Field F]
    {V₁ : Type*} {W₁ : Type*} {V₂ : Type*} {W₂ : Type*}
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup V₂] [Module F V₂] [AddCommGroup W₂] [Module F W₂]
    {e₁ : V₁ ≃ₗ[F] W₁} {e₂ : V₂ ≃ₗ[F] W₂}
    {T₁ : Module.End F V₁} {S₁ : Module.End F W₁}
    {T₂ : Module.End F V₂} {S₂ : Module.End F W₂}
    (h₁ : Intertwines e₁ T₁ S₁) (h₂ : Intertwines e₂ T₂ S₂) :
    Intertwines (e₁.prodCongr e₂) (T₁.prodMap T₂) (S₁.prodMap S₂) := by
  refine Intertwines.of_apply fun x => ?_
  ext <;> simp [h₁.apply, h₂.apply]

theorem Intertwines.pow {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {e : V ≃ₗ[F] W} {T : Module.End F V} {S : Module.End F W}
    (h : Intertwines e T S) (n : ℕ) :
    Intertwines e (T ^ n) (S ^ n) := by
  induction n with
  | zero =>
    exact Intertwines.of_apply fun x => by simp
  | succ n ih =>
    refine Intertwines.of_apply fun x => ?_
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h.apply, ih.apply]

theorem Intertwines.aeval {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {e : V ≃ₗ[F] W} {T : Module.End F V} {S : Module.End F W}
    (h : Intertwines e T S) (q : F[X]) :
    Intertwines e (Polynomial.aeval T q) (Polynomial.aeval S q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine Intertwines.of_apply fun x => ?_
    simp [hp.apply, hq.apply]
  | monomial n a =>
    refine Intertwines.of_apply fun x => ?_
    simp [Polynomial.aeval_monomial, (h.pow n).apply]

end Intertwining

section Blocks

/-- Monic irreducible divisors of `X ^ A - 1` over `F`. -/
abbrev Divisor (F : Type u) [Field F] (A : ℕ) : Type u :=
  { f : F[X] // f.Monic ∧ Irreducible f ∧ f ∣ polyPowSubOne F A }

/-- The cyclic block module `B(f) = F[X] / (f) = AdjoinRoot f`. -/
abbrev Block (F : Type u) [Field F] (f : F[X]) : Type u :=
  AdjoinRoot f

/-- The companion endomorphism on `AdjoinRoot f`, given by multiplication by `AdjoinRoot.root f`. -/
def blockOp (F : Type u) [Field F] (f : F[X]) : Module.End F (AdjoinRoot f) where
  toFun x := AdjoinRoot.root f * x
  map_add' x y := mul_add _ _ _
  map_smul' c x := by simp

@[simp]
theorem blockOp_apply {F : Type u} [Field F] (f : F[X]) (x : AdjoinRoot f) :
    blockOp F f x = AdjoinRoot.root f * x :=
  rfl

theorem blockOp_pow_apply {F : Type u} [Field F] (f : F[X]) (n : ℕ) (x : AdjoinRoot f) :
    (blockOp F f ^ n) x = AdjoinRoot.root f ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, blockOp_apply, ih, pow_succ', mul_assoc]

theorem aeval_blockOp_apply {F : Type u} [Field F] (f : F[X]) (q : F[X]) (x : AdjoinRoot f) :
    Polynomial.aeval (blockOp F f) q x = AdjoinRoot.mk f q * x := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [hp, hq, add_mul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      blockOp_pow_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def,
      smul_mul_assoc]

theorem blockOp_pow_eq_one {F : Type u} [Field F] {A : ℕ} {f : F[X]}
    (hf : f ∣ polyPowSubOne F A) :
    blockOp F f ^ A = 1 := by
  have hzero : Polynomial.aeval (blockOp F f) (polyPowSubOne F A) = 0 := by
    ext x
    rw [aeval_blockOp_apply, AdjoinRoot.mk_eq_zero.mpr hf, zero_mul, LinearMap.zero_apply]
  have hsub : blockOp F f ^ A - 1 = 0 := by
    simpa [polyPowSubOne] using hzero
  exact sub_eq_zero.mp hsub

theorem finrank_adjoinRoot {F : Type u} [Field F] (f : F[X]) :
    Module.finrank F (AdjoinRoot f) = f.natDegree :=
  finrank_quotient_span_eq_natDegree

theorem finite_adjoinRoot {F : Type u} [Field F] {f : F[X]} (hf : f ≠ 0) :
    Module.Finite F (AdjoinRoot f) :=
  (AdjoinRoot.powerBasis hf).finite

theorem mem_invtSubmodule_aeval {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] {T : Module.End F V}
    {U : Submodule F V} (hU : U ∈ T.invtSubmodule) (q : F[X]) :
    U ∈ (Polynomial.aeval T q).invtSubmodule := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact U.add_mem (hp x hx) (hq x hx)
  | monomial n a =>
    intro x hx
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact U.smul_mem a (Module.End.pow_apply_mem_of_forall_mem n hU x hx)

/-- Every `blockOp F f`-invariant `F`-submodule of `AdjoinRoot f` is trivial or the whole space
when `f` is irreducible. -/
theorem blockOp_invariant_eq_bot_or_top {F : Type u} [Field F] {f : F[X]}
    (hf : Irreducible f) {U : Submodule F (AdjoinRoot f)}
    (hU : U ∈ (blockOp F f).invtSubmodule) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨x, hxU, hx0⟩ : ∃ x ∈ U, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (le_antisymm (fun y hy => by simp [h y hy]) bot_le)
    have : Fact (Irreducible f) := ⟨hf⟩
    intro z
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (z * x⁻¹)
    have hmul : AdjoinRoot.mk f q * x ∈ U := by
      simpa [aeval_blockOp_apply] using mem_invtSubmodule_aeval hU q hxU
    simpa [hq, mul_assoc, inv_mul_cancel₀ hx0] using hmul

/-- The lattice of `blockOp F f`-invariant submodules of `AdjoinRoot f` is simple
whenever `f` is irreducible. -/
theorem blockOp_isSimpleOrder {F : Type u} [Field F] {f : F[X]}
    (hf : Irreducible f) :
    IsSimpleOrder (blockOp F f).invtSubmodule := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have hnt : Nontrivial (blockOp F f).invtSubmodule := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have hsub : (⊥ : Submodule F (AdjoinRoot f)) = ⊤ := congrArg Subtype.val h
    have h10 : (1 : AdjoinRoot f) = 0 := by
      have : (1 : AdjoinRoot f) ∈ (⊥ : Submodule F (AdjoinRoot f)) := by
        rw [hsub]
        trivial
      simp at this
    exact one_ne_zero h10
  exact
    { toNontrivial := hnt
      eq_bot_or_eq_top := fun ⟨U, hU⟩ => by
        rcases blockOp_invariant_eq_bot_or_top hf hU with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl }

/-- Equivalently, `AdjoinRoot f` with the induced `F[X]`-module action of `blockOp F f`
is a simple `F[X]`-module whenever `f` is irreducible. -/
theorem blockOp_isSimpleModule {F : Type u} [Field F] {f : F[X]}
    (hf : Irreducible f) :
    IsSimpleModule F[X] (Module.AEval' (blockOp F f)) :=
  (isSimpleModule_iff F[X] (Module.AEval' (blockOp F f))).mpr <|
    (Module.AEval.mapSubmodule F (AdjoinRoot f) (blockOp F f)).symm.isSimpleOrder_iff.mpr
      (blockOp_isSimpleOrder hf)

end Blocks

section KilledVectorAndBlockHom

private theorem exists_mem_killed_of_aeval_prod_eq_zero {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Nontrivial V] (T : Module.End F V) :
    ∀ m : Multiset F[X], Polynomial.aeval T m.prod = 0 →
      ∃ f ∈ m, ∃ v : V, v ≠ 0 ∧ Polynomial.aeval T f v = 0 := by
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h0 : v = 0 := by
      simpa using LinearMap.congr_fun h v
    exact absurd h0 hv
  | cons a s ih =>
    intro h
    rw [Multiset.prod_cons, map_mul] at h
    by_cases hs : Polynomial.aeval T s.prod = 0
    · obtain ⟨f, hfs, v, hv, hfv⟩ := ih hs
      exact ⟨f, Multiset.mem_cons_of_mem hfs, v, hv, hfv⟩
    · have hex : ∃ w : V, Polynomial.aeval T s.prod w ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hs (LinearMap.ext hall)
      obtain ⟨w, hw⟩ := hex
      refine ⟨a, Multiset.mem_cons_self a s, Polynomial.aeval T s.prod w, hw, ?_⟩
      simpa [Module.End.mul_apply] using LinearMap.congr_fun h w

/-- Factoring `X ^ A - 1` into monic irreducibles produces a monic irreducible divisor `f`
and a nonzero vector `v` killed by `aeval T f`. -/
theorem exists_divisor_and_killed_vector {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Nontrivial V] {A : ℕ} (hA : 0 < A)
    {T : Module.End F V} (hT : T ^ A = 1) :
    ∃ (f : Divisor F A) (v : V), v ≠ 0 ∧ Polynomial.aeval T f.1 v = 0 := by
  classical
  let P := polyPowSubOne F A
  have hPmonic : P.Monic := monic_polyPowSubOne hA
  have hPne : P ≠ 0 := hPmonic.ne_zero
  let facs := UniqueFactorizationMonoid.normalizedFactors P
  have hprod : facs.prod = P := by
    have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors P
    simpa [P, facs, hPmonic.leadingCoeff] using h
  have hkill : Polynomial.aeval T facs.prod = 0 := by
    rw [hprod]
    exact aeval_polyPowSubOne_eq_zero hT
  obtain ⟨f, hfm, v, hv, hfv⟩ := exists_mem_killed_of_aeval_prod_eq_zero T facs hkill
  obtain ⟨hfirr, hfmonic, hfdvd⟩ := (Polynomial.mem_normalizedFactors_iff hPne).mp hfm
  exact ⟨⟨f, hfmonic, hfirr, hfdvd⟩, v, hv, hfv⟩

/-- The `F`-linear map `q ↦ aeval T q v` from `F[X]` to `V`. -/
def evalVec {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (v : V) : F[X] →ₗ[F] V where
  toFun q := Polynomial.aeval T q v
  map_add' p q := by simp
  map_smul' c p := by simp

@[simp]
theorem evalVec_apply {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (v : V) (q : F[X]) :
    evalVec T v q = Polynomial.aeval T q v :=
  rfl

theorem span_le_ker_evalVec {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (f : F[X]) (v : V) (hfv : Polynomial.aeval T f v = 0) :
    (Ideal.span {f} : Ideal F[X]).restrictScalars F ≤ LinearMap.ker (evalVec T v) := by
  intro q hq
  rw [LinearMap.mem_ker, evalVec_apply]
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
  rw [mul_comm, map_mul, Module.End.mul_apply, hfv, map_zero]

/-- Descent of `q ↦ aeval T q v` along the linear quotient `F[X] ↠ AdjoinRoot f`. -/
def blockHom {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (f : F[X]) (v : V) (hfv : Polynomial.aeval T f v = 0) :
    AdjoinRoot f →ₗ[F] V :=
  (Submodule.liftQ ((Ideal.span {f} : Ideal F[X]).restrictScalars F) (evalVec T v)
    (span_le_ker_evalVec T f v hfv)).comp
    (Submodule.Quotient.restrictScalarsEquiv F (Ideal.span {f} : Ideal F[X])).symm.toLinearMap

@[simp]
theorem blockHom_mk {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (f : F[X]) (v : V) (hfv : Polynomial.aeval T f v = 0) (q : F[X]) :
    blockHom T f v hfv (AdjoinRoot.mk f q) = Polynomial.aeval T q v :=
  rfl

theorem blockHom_intertwine {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (f : F[X]) (v : V) (hfv : Polynomial.aeval T f v = 0) :
    T ∘ₗ blockHom T f v hfv = blockHom T f v hfv ∘ₗ blockOp F f := by
  ext x
  refine AdjoinRoot.induction_on f x fun q => ?_
  simp only [LinearMap.comp_apply, blockOp_apply, ← AdjoinRoot.mk_X, ← map_mul, blockHom_mk]
  rw [map_mul, Module.End.mul_apply, Polynomial.aeval_X]

/-- Injectivity of `blockHom` via Bézout's identity for an irreducible polynomial `f`
and nonzero killed vector `v`. -/
theorem blockHom_injective {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (T : Module.End F V) {f : F[X]} (hf : Irreducible f) {v : V} (hv : v ≠ 0)
    (hfv : Polynomial.aeval T f v = 0) :
    Function.Injective (blockHom T f v hfv) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine AdjoinRoot.induction_on f x (fun q hq => ?_) hx
  rw [blockHom_mk] at hq
  rw [AdjoinRoot.mk_eq_zero]
  by_contra hndvd
  obtain ⟨a, b, hab⟩ := hf.coprime_iff_not_dvd.mpr hndvd
  have hv0 : v = 0 := by
    have h1 := congrArg (fun p : F[X] => Polynomial.aeval T p v) hab
    simpa [map_add, map_mul, Module.End.mul_apply, hfv, hq] using h1.symm
  exact hv hv0

theorem range_blockHom_mem_invtSubmodule {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] (T : Module.End F V) (f : F[X]) (v : V)
    (hfv : Polynomial.aeval T f v = 0) :
    LinearMap.range (blockHom T f v hfv) ∈ T.invtSubmodule := by
  rintro _ ⟨x, rfl⟩
  refine ⟨blockOp F f x, ?_⟩
  exact (LinearMap.congr_fun (blockHom_intertwine T f v hfv) x).symm

/-- Linear equivalence from `AdjoinRoot f` onto the range of `blockHom`. -/
def blockHomEquivRange {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (T : Module.End F V) {f : F[X]} (hf : Irreducible f) {v : V} (hv : v ≠ 0)
    (hfv : Polynomial.aeval T f v = 0) :
    AdjoinRoot f ≃ₗ[F] LinearMap.range (blockHom T f v hfv) :=
  LinearEquiv.ofInjective (blockHom T f v hfv) (blockHom_injective T hf hv hfv)

theorem blockHomEquivRange_intertwine {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] (T : Module.End F V) {f : F[X]} (hf : Irreducible f)
    {v : V} (hv : v ≠ 0) (hfv : Polynomial.aeval T f v = 0) :
    Intertwines (blockHomEquivRange T hf hv hfv) (blockOp F f)
      (T.restrict (range_blockHom_mem_invtSubmodule T f v hfv)) := by
  refine Intertwines.of_apply fun x => Subtype.ext ?_
  change blockHom T f v hfv (blockOp F f x) = T (blockHom T f v hfv x)
  exact (LinearMap.congr_fun (blockHom_intertwine T f v hfv) x).symm

theorem restrict_range_blockHom_invariant_eq_bot_or_top {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] (T : Module.End F V) {f : F[X]} (hf : Irreducible f)
    {v : V} (hv : v ≠ 0) (hfv : Polynomial.aeval T f v = 0)
    {M : Submodule F (LinearMap.range (blockHom T f v hfv))}
    (hM : M ∈ Module.End.invtSubmodule
      (T.restrict (p := LinearMap.range (blockHom T f v hfv))
        (q := LinearMap.range (blockHom T f v hfv))
        (range_blockHom_mem_invtSubmodule T f v hfv))) :
    M = ⊥ ∨ M = ⊤ := by
  let e := blockHomEquivRange T hf hv hfv
  have he := blockHomEquivRange_intertwine T hf hv hfv
  have hpre : M.comap e.toLinearMap ∈ (blockOp F f).invtSubmodule := by
    intro x hx
    change e (blockOp F f x) ∈ M
    rw [he.apply]
    exact hM hx
  rcases blockOp_invariant_eq_bot_or_top hf hpre with hbot | htop
  · left
    ext y
    constructor
    · intro hy
      have : e.symm y ∈ M.comap e.toLinearMap := by simpa using hy
      rw [hbot, Submodule.mem_bot] at this
      have hy0 : y = 0 := by simpa using congrArg e this
      simp [hy0]
    · intro hy
      rw [Submodule.mem_bot] at hy
      simp [hy]
  · right
    rw [Submodule.eq_top_iff']
    intro y
    have : e.symm y ∈ M.comap e.toLinearMap := by rw [htop]; trivial
    simpa using this

end KilledVectorAndBlockHom

section SplitOne

/-- Existence of a simple `T`-invariant summand isomorphic to `AdjoinRoot f` with a `T`-invariant
complement, without requiring finite dimensionality of `V`. -/
theorem exists_simple_invariant_summand {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Nontrivial V] {A : ℕ} (hA : (A : F) ≠ 0)
    {T : Module.End F V} (hT : T ^ A = 1) :
    ∃ (f : Divisor F A) (U W : Submodule F V)
      (hU : U ∈ T.invtSubmodule) (eU : U ≃ₗ[F] AdjoinRoot f.1),
      W ∈ T.invtSubmodule ∧
      IsCompl U W ∧
      Intertwines eU (T.restrict hU) (blockOp F f.1) ∧
      (∀ M : Submodule F U, M ∈ Module.End.invtSubmodule (T.restrict hU) → M = ⊥ ∨ M = ⊤) ∧
      Nontrivial U := by
  obtain ⟨f, v, hv, hfv⟩ := exists_divisor_and_killed_vector (pos_of_cast_ne_zero hA) hT
  let U := LinearMap.range (blockHom T f.1 v hfv)
  have hU : U ∈ T.invtSubmodule := range_blockHom_mem_invtSubmodule T f.1 v hfv
  have hss : T.IsSemisimple := isSemisimple_of_pow_eq_one hA hT
  obtain ⟨W, hW, hcompl⟩ := (Module.End.isSemisimple_iff.mp hss) U hU
  let eB : AdjoinRoot f.1 ≃ₗ[F] U := blockHomEquivRange T f.2.2.1 hv hfv
  have heB : Intertwines eB (blockOp F f.1) (T.restrict hU) :=
    blockHomEquivRange_intertwine T f.2.2.1 hv hfv
  have hUnt : Nontrivial U := by
    have hvU : v ∈ U := by
      refine ⟨AdjoinRoot.mk f.1 1, ?_⟩
      rw [blockHom_mk, map_one, Module.End.one_apply]
    refine ⟨⟨⟨v, hvU⟩, 0, ?_⟩⟩
    intro h
    exact hv (congrArg Subtype.val h)
  exact ⟨f, U, W, hU, eB.symm, hW, hcompl, heB.symm,
    fun M hM => restrict_range_blockHom_invariant_eq_bot_or_top T f.2.2.1 hv hfv hM, hUnt⟩

/-- Version of `exists_simple_invariant_summand` taking separability of `X ^ A - 1` directly. -/
theorem exists_simple_invariant_summand_of_separable {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Nontrivial V]
    {A : ℕ} (hsep : (polyPowSubOne F A).Separable) {T : Module.End F V} (hT : T ^ A = 1) :
    ∃ (f : Divisor F A) (U W : Submodule F V)
      (hU : U ∈ T.invtSubmodule) (eU : U ≃ₗ[F] AdjoinRoot f.1),
      W ∈ T.invtSubmodule ∧
      IsCompl U W ∧
      Intertwines eU (T.restrict hU) (blockOp F f.1) ∧
      (∀ M : Submodule F U, M ∈ Module.End.invtSubmodule (T.restrict hU) → M = ⊥ ∨ M = ⊤) ∧
      Nontrivial U :=
  exists_simple_invariant_summand (separable_polyPowSubOne_iff.mp hsep) hT

/-- Finite-field specialization of `exists_simple_invariant_summand`. -/
theorem exists_simple_invariant_summand_finiteField {F : Type u} [Field F] [Finite F] {V : Type v}
    [AddCommGroup V] [Module F V] [Nontrivial V]
    {A : ℕ} (hcop : Nat.Coprime A (ringChar F)) {T : Module.End F V} (hT : T ^ A = 1) :
    ∃ (f : Divisor F A) (U W : Submodule F V)
      (hU : U ∈ T.invtSubmodule) (eU : U ≃ₗ[F] AdjoinRoot f.1),
      W ∈ T.invtSubmodule ∧
      IsCompl U W ∧
      Intertwines eU (T.restrict hU) (blockOp F f.1) ∧
      (∀ M : Submodule F U, M ∈ Module.End.invtSubmodule (T.restrict hU) → M = ⊥ ∨ M = ⊤) ∧
      Nontrivial U :=
  exists_simple_invariant_summand (cast_ne_zero_of_finite_coprime_ringChar hcop) hT

theorem restrict_pow_eq_one {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] {A : ℕ} {T : Module.End F V} (hT : T ^ A = 1)
    {W : Submodule F V} (hW : W ∈ T.invtSubmodule) :
    (T.restrict hW) ^ A = 1 := by
  ext w
  rw [Module.End.pow_restrict A hW, LinearMap.coe_restrict_apply, hT,
    Module.End.one_apply, Module.End.one_apply]

/-- Splitting off one simple cyclic block `AdjoinRoot f` from any nontrivial finite-dimensional
space with `T ^ A = 1` and `(A : F) ≠ 0`. -/
theorem splitOne {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hA : (A : F) ≠ 0) {T : Module.End F V} (hT : T ^ A = 1)
    (hV : 0 < Module.finrank F V) :
    ∃ (f : Divisor F A) (W : Submodule F V) (hW : W ∈ T.invtSubmodule)
      (e : V ≃ₗ[F] AdjoinRoot f.1 × W),
      Intertwines e T ((blockOp F f.1).prodMap (T.restrict hW)) ∧
      (T.restrict hW) ^ A = 1 ∧
      Module.finrank F W < Module.finrank F V ∧
      Module.finrank F V = f.1.natDegree + Module.finrank F W := by
  have : Nontrivial V := Module.finrank_pos_iff.mp hV
  obtain ⟨f, U, W, hU, eU, hW, hcompl, heU, -, -⟩ :=
    exists_simple_invariant_summand hA hT
  let eProd : (U × W) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl U W hcompl
  let e : V ≃ₗ[F] AdjoinRoot f.1 × W :=
    eProd.symm.trans (eU.prodCongr (LinearEquiv.refl F W))
  have hinterSymm : Intertwines e.symm ((blockOp F f.1).prodMap (T.restrict hW)) T := by
    refine Intertwines.of_apply fun ⟨x, w⟩ => ?_
    have hx : T (eU.symm x : V) = (eU.symm (blockOp F f.1 x) : V) := by
      have h := heU.symm.apply x
      exact (congrArg Subtype.val h).symm
    simp only [e, eProd, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
      LinearEquiv.refl_apply, LinearMap.prodMap_apply,
      Submodule.coe_prodEquivOfIsCompl', map_add, hx]
    rfl
  have hinter : Intertwines e T ((blockOp F f.1).prodMap (T.restrict hW)) :=
    hinterSymm.symm
  have hSA : (T.restrict hW) ^ A = 1 := restrict_pow_eq_one hT hW
  have : Module.Finite F (AdjoinRoot f.1) := finite_adjoinRoot f.2.1.ne_zero
  have hrank : Module.finrank F V = f.1.natDegree + Module.finrank F W := by
    rw [e.finrank_eq, Module.finrank_prod, finrank_adjoinRoot]
  have hfpos : 0 < f.1.natDegree := f.2.2.1.natDegree_pos
  have hlt : Module.finrank F W < Module.finrank F V := by
    omega
  exact ⟨f, W, hW, e, hinter, hSA, hlt, hrank⟩

/-- Version of `splitOne` taking separability of `X ^ A - 1` directly as hypothesis. -/
theorem splitOne_of_separable {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hsep : (polyPowSubOne F A).Separable) {T : Module.End F V} (hT : T ^ A = 1)
    (hV : 0 < Module.finrank F V) :
    ∃ (f : Divisor F A) (W : Submodule F V) (hW : W ∈ T.invtSubmodule)
      (e : V ≃ₗ[F] AdjoinRoot f.1 × W),
      Intertwines e T ((blockOp F f.1).prodMap (T.restrict hW)) ∧
      (T.restrict hW) ^ A = 1 ∧
      Module.finrank F W < Module.finrank F V ∧
      Module.finrank F V = f.1.natDegree + Module.finrank F W :=
  splitOne (separable_polyPowSubOne_iff.mp hsep) hT hV

/-- Finite-field specialization of `splitOne` under `Nat.Coprime A (ringChar F)`. -/
theorem splitOne_finiteField {F : Type u} [Field F] [Finite F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hcop : Nat.Coprime A (ringChar F)) {T : Module.End F V} (hT : T ^ A = 1)
    (hV : 0 < Module.finrank F V) :
    ∃ (f : Divisor F A) (W : Submodule F V) (hW : W ∈ T.invtSubmodule)
      (e : V ≃ₗ[F] AdjoinRoot f.1 × W),
      Intertwines e T ((blockOp F f.1).prodMap (T.restrict hW)) ∧
      (T.restrict hW) ^ A = 1 ∧
      Module.finrank F W < Module.finrank F V ∧
      Module.finrank F V = f.1.natDegree + Module.finrank F W :=
  splitOne (cast_ne_zero_of_finite_coprime_ringChar hcop) hT hV

end SplitOne

section BlockListAndDecomp

/-- Total degree of a finite list of divisor blocks. -/
def blockDim {F : Type u} [Field F] {A : ℕ} (L : List (Divisor F A)) : ℕ :=
  (L.map fun f => f.1.natDegree).sum

@[simp]
theorem blockDim_nil {F : Type u} [Field F] {A : ℕ} :
    blockDim ([] : List (Divisor F A)) = 0 :=
  rfl

@[simp]
theorem blockDim_cons {F : Type u} [Field F] {A : ℕ} (f : Divisor F A)
    (L : List (Divisor F A)) :
    blockDim (f :: L) = f.1.natDegree + blockDim L :=
  rfl

/-- Right-nested binary product of cyclic blocks `AdjoinRoot f` for a finite list `L`,
with the zero space `PUnit` for the empty list. -/
def BlockProd (F : Type u) [Field F] {A : ℕ} : List (Divisor F A) → Type u
  | [] => PUnit
  | f :: L => AdjoinRoot f.1 × BlockProd F L

instance instAddCommGroupBlockProd (F : Type u) [Field F] {A : ℕ} :
    ∀ L : List (Divisor F A), AddCommGroup (BlockProd F L)
  | [] => inferInstanceAs (AddCommGroup PUnit)
  | f :: L =>
    letI := instAddCommGroupBlockProd F L
    inferInstanceAs (AddCommGroup (AdjoinRoot f.1 × BlockProd F L))

instance instModuleBlockProd (F : Type u) [Field F] {A : ℕ} :
    ∀ L : List (Divisor F A), Module F (BlockProd F L)
  | [] => inferInstanceAs (Module F PUnit)
  | f :: L =>
    letI := instAddCommGroupBlockProd F L
    letI := instModuleBlockProd F L
    inferInstanceAs (Module F (AdjoinRoot f.1 × BlockProd F L))

instance instFiniteBlockProd (F : Type u) [Field F] {A : ℕ} :
    ∀ L : List (Divisor F A), Module.Finite F (BlockProd F L)
  | [] => inferInstanceAs (Module.Finite F PUnit)
  | f :: L =>
    letI := instAddCommGroupBlockProd F L
    letI := instModuleBlockProd F L
    letI := instFiniteBlockProd F L
    letI : Module.Finite F (AdjoinRoot f.1) := finite_adjoinRoot f.2.1.ne_zero
    inferInstanceAs (Module.Finite F (AdjoinRoot f.1 × BlockProd F L))

/-- Product companion operator on `BlockProd F L`. -/
def blockProdOp (F : Type u) [Field F] {A : ℕ} :
    ∀ L : List (Divisor F A), Module.End F (BlockProd F L)
  | [] => 1
  | f :: L => (blockOp F f.1).prodMap (blockProdOp F L)

@[simp]
theorem blockProdOp_nil {F : Type u} [Field F] {A : ℕ} :
    blockProdOp F ([] : List (Divisor F A)) = 1 :=
  rfl

@[simp]
theorem blockProdOp_cons {F : Type u} [Field F] {A : ℕ} (f : Divisor F A)
    (L : List (Divisor F A)) :
    blockProdOp F (f :: L) = (blockOp F f.1).prodMap (blockProdOp F L) :=
  rfl

theorem finrank_blockProd {F : Type u} [Field F] {A : ℕ} (L : List (Divisor F A)) :
    Module.finrank F (BlockProd F L) = blockDim L := by
  induction L with
  | nil =>
    change Module.finrank F PUnit = 0
    exact Module.finrank_eq_zero_of_subsingleton F PUnit
  | cons f L ih =>
    have : Module.Finite F (AdjoinRoot f.1) := finite_adjoinRoot f.2.1.ne_zero
    change Module.finrank F (AdjoinRoot f.1 × BlockProd F L) = f.1.natDegree + blockDim L
    rw [Module.finrank_prod, finrank_adjoinRoot, ih]

private theorem prodMap_pow {F : Type u} [Field F] {M₁ : Type*} {M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    (S₁ : Module.End F M₁) (S₂ : Module.End F M₂) (n : ℕ) :
    (S₁.prodMap S₂) ^ n = (S₁ ^ n).prodMap (S₂ ^ n) := by
  induction n with
  | zero =>
    exact LinearMap.prodMap_one.symm
  | succ n ih =>
    rw [pow_succ', ih, LinearMap.prodMap_mul, ← pow_succ', ← pow_succ']

theorem blockProdOp_pow_eq_one {F : Type u} [Field F] {A : ℕ} (L : List (Divisor F A)) :
    blockProdOp F L ^ A = 1 := by
  induction L with
  | nil =>
    simp [blockProdOp]
  | cons f L ih =>
    change ((blockOp F f.1).prodMap (blockProdOp F L)) ^ A = 1
    rw [prodMap_pow, blockOp_pow_eq_one f.2.2.2, ih, LinearMap.prodMap_one]

private def subsingletonEquivPUnit {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Subsingleton V] :
    V ≃ₗ[F] PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := 0
  left_inv x := Subsingleton.elim _ x
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem decomp_exists_of_finrank {F : Type u} [Field F] {A : ℕ} (hA : (A : F) ≠ 0) :
    ∀ n : ℕ, ∀ {V : Type v} [AddCommGroup V] [Module F V] [Module.Finite F V]
      (T : Module.End F V), T ^ A = 1 → Module.finrank F V = n →
      ∃ (L : List (Divisor F A)) (e : V ≃ₗ[F] BlockProd F L),
        blockDim L = Module.finrank F V ∧
        Intertwines e T (blockProdOp F L) := by
  intro n
  refine Nat.strong_induction_on
    (p := fun n => ∀ {V : Type v} [AddCommGroup V] [Module F V] [Module.Finite F V]
      (T : Module.End F V), T ^ A = 1 → Module.finrank F V = n →
      ∃ (L : List (Divisor F A)) (e : V ≃ₗ[F] BlockProd F L),
        blockDim L = Module.finrank F V ∧
        Intertwines e T (blockProdOp F L)) n ?_
  intro n ih V _ _ _ T hT hrank
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton V :=
      not_nontrivial_iff_subsingleton.mp fun h => (Module.finrank_pos_iff.mpr h).ne' hrank
    refine ⟨[], subsingletonEquivPUnit, ?_, ?_⟩
    · simp [hrank]
    · exact Intertwines.of_apply fun _ => rfl
  · have hVpos : 0 < Module.finrank F V := hrank.symm ▸ hn
    obtain ⟨f, W, hW, e₁, hinter₁, hSA, hWlt, hVeq⟩ := splitOne hA hT hVpos
    obtain ⟨L, e₂, hLdim, hinter₂⟩ :=
      ih (Module.finrank F W) (hrank ▸ hWlt) (T.restrict hW) hSA rfl
    let e : V ≃ₗ[F] BlockProd F (f :: L) :=
      e₁.trans ((LinearEquiv.refl F (AdjoinRoot f.1)).prodCongr e₂)
    have hdim : blockDim (f :: L) = Module.finrank F V := by
      rw [blockDim_cons, hLdim, hVeq]
    have hinter : Intertwines e T (blockProdOp F (f :: L)) :=
      hinter₁.trans ((Intertwines.refl (blockOp F f.1)).prodCongr hinter₂)
    exact ⟨f :: L, e, hdim, hinter⟩

/-- Strong-induction block decomposition: every `T : Module.End F V` with `T ^ A = 1`
on a finite-dimensional `F`-vector space (including dimension zero), with `(A : F) ≠ 0`,
intertwines the product block operator for a finite list of monic irreducible divisors
of `X ^ A - 1` whose degrees sum to `Module.finrank F V`. -/
theorem decomp_exists {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hA : (A : F) ≠ 0) {T : Module.End F V} (hT : T ^ A = 1) :
    ∃ (L : List (Divisor F A)) (e : V ≃ₗ[F] BlockProd F L),
      blockDim L = Module.finrank F V ∧
      Intertwines e T (blockProdOp F L) :=
  decomp_exists_of_finrank hA (Module.finrank F V) T hT rfl

/-- Version of `decomp_exists` taking separability of `X ^ A - 1` directly as hypothesis. -/
theorem decomp_exists_of_separable {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hsep : (polyPowSubOne F A).Separable) {T : Module.End F V} (hT : T ^ A = 1) :
    ∃ (L : List (Divisor F A)) (e : V ≃ₗ[F] BlockProd F L),
      blockDim L = Module.finrank F V ∧
      Intertwines e T (blockProdOp F L) :=
  decomp_exists (separable_polyPowSubOne_iff.mp hsep) hT

/-- Finite-field specialization of `decomp_exists` under `Nat.Coprime A (ringChar F)`. -/
theorem decomp_exists_finiteField {F : Type u} [Field F] [Finite F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hcop : Nat.Coprime A (ringChar F)) {T : Module.End F V} (hT : T ^ A = 1) :
    ∃ (L : List (Divisor F A)) (e : V ≃ₗ[F] BlockProd F L),
      blockDim L = Module.finrank F V ∧
      Intertwines e T (blockProdOp F L) :=
  decomp_exists (cast_ne_zero_of_finite_coprime_ringChar hcop) hT

/-- Converse realization: every finite list `L` of monic irreducible divisors of `X ^ A - 1`
is realized by an endomorphism `T : Module.End F V` with `T ^ A = 1` on any finite-dimensional
`F`-vector space `V` of dimension `blockDim L`. -/
theorem decomp_realize {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (L : List (Divisor F A)) (hdim : Module.finrank F V = blockDim L) :
    ∃ (T : Module.End F V) (e : V ≃ₗ[F] BlockProd F L),
      T ^ A = 1 ∧ Intertwines e T (blockProdOp F L) := by
  have hrank : Module.finrank F V = Module.finrank F (BlockProd F L) := by
    rw [hdim, finrank_blockProd]
  let e : V ≃ₗ[F] BlockProd F L := LinearEquiv.ofFinrankEq V (BlockProd F L) hrank
  let T : Module.End F V := e.symm.toLinearMap ∘ₗ blockProdOp F L ∘ₗ e.toLinearMap
  have hinter : Intertwines e T (blockProdOp F L) := by
    refine Intertwines.of_apply fun x => ?_
    simp [T]
  have hTA : T ^ A = 1 := by
    ext x
    apply e.injective
    rw [(hinter.pow A).apply, blockProdOp_pow_eq_one L, Module.End.one_apply, Module.End.one_apply]
  exact ⟨T, e, hTA, hinter⟩

end BlockListAndDecomp

end Kourovka.A8.SimpleSplit
