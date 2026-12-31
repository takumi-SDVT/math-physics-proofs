import Kourovka.A8.SimpleSplit

/-!
# Uniqueness of semisimple block decomposition (`G2: BlockInvariant`)

Given the `A12` (`Kourovka.A8.SimpleSplit`) API for a field `F`, a finite-dimensional
`F`-vector space `V`, and a linear endomorphism `T : Module.End F V` satisfying `T ^ A = 1`,
this module formalizes the uniqueness of the semisimple block decomposition:

1. **`factorNullity` on `BlockProd F L` and transport along `Intertwines`:**
   For every `f : Divisor F A` and finite list `L : List (Divisor F A)`,
   `Module.finrank F (LinearMap.ker (Polynomial.aeval (blockProdOp F L) f.1)) =
     f.1.natDegree * L.count f`,
   and the same formula holds for any `(V, T)` intertwined with `(BlockProd F L, blockProdOp F L)`.
2. **Permutation classification of `BlockProd`:**
   `Nonempty { e : BlockProd F L ≃ₗ[F] BlockProd F L' //
     Intertwines e (blockProdOp F L) (blockProdOp F L') } ↔ L.Perm L'`
   (and equivalently `(L : Multiset (Divisor F A)) = (L' : Multiset (Divisor F A))`),
   with the reverse direction constructed explicitly from product swaps and associators on
   `blockProdOp` and the forward direction proved by canceling `0 < f.1.natDegree` in
   `factorNullity` and applying `List.perm_iff_count`.
3. **GL-quotient equivalence on a fixed finite-dimensional `V` (under `(A : F) ≠ 0`):**
   Using `SimpleSplit.decomp_exists` and `SimpleSplit.decomp_realize`, the quotient of
   `{ T : Module.End F V // T ^ A = 1 }` by `V ≃ₗ[F] V` intertwining equivalence is in
   bijection with `{ m : Multiset (Divisor F A) // multisetDim m = Module.finrank F V }`.
-/

noncomputable section

open Polynomial
open Kourovka.A8.SimpleSplit

namespace Kourovka.A8.BlockInvariant

universe u v w

section KernelTransportAndProduct

/-- Evaluating a polynomial at a product endomorphism `S₁.prodMap S₂` acts componentwise. -/
theorem aeval_prodMap {F : Type u} [Field F]
    {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    (S₁ : Module.End F M₁) (S₂ : Module.End F M₂) (q : F[X]) :
    Polynomial.aeval (S₁.prodMap S₂) q =
      (Polynomial.aeval S₁ q).prodMap (Polynomial.aeval S₂ q) := by
  have hpow : ∀ n : ℕ, (S₁.prodMap S₂) ^ n = (S₁ ^ n).prodMap (S₂ ^ n) := by
    intro n
    induction n with
    | zero => exact LinearMap.prodMap_one.symm
    | succ n ih =>
      rw [pow_succ', ih, LinearMap.prodMap_mul, ← pow_succ', ← pow_succ']
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    ext x <;> simp [hp, hq]
  | monomial n a =>
    ext x <;> simp [Polynomial.aeval_monomial, hpow n]

/-- The kernel of `g₁.prodMap g₂` is linearly equivalent to `ker g₁ × ker g₂`. -/
def kerProdMapEquiv {F : Type u} [Field F]
    {M₁ : Type*} {N₁ : Type*} {M₂ : Type*} {N₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup N₁] [Module F N₁]
    [AddCommGroup M₂] [Module F M₂] [AddCommGroup N₂] [Module F N₂]
    (g₁ : M₁ →ₗ[F] N₁) (g₂ : M₂ →ₗ[F] N₂) :
    LinearMap.ker (g₁.prodMap g₂) ≃ₗ[F] LinearMap.ker g₁ × LinearMap.ker g₂ where
  toFun x :=
    (⟨x.1.1, by
        have h := x.2
        rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
        exact h.1⟩,
      ⟨x.1.2, by
        have h := x.2
        rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
        exact h.2⟩)
  invFun y :=
    ⟨(y.1.1, y.2.1), by
      rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero]
      exact ⟨y.1.2, y.2.2⟩⟩
  left_inv x := by
    ext <;> rfl
  right_inv y := by
    ext <;> rfl
  map_add' x y := by
    ext <;> rfl
  map_smul' c x := by
    ext <;> rfl

/-- Kernel dimensions add across binary product linear maps. -/
theorem finrank_ker_prodMap {F : Type u} [Field F]
    {M₁ : Type*} {N₁ : Type*} {M₂ : Type*} {N₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [Module.Finite F M₁]
    [AddCommGroup N₁] [Module F N₁]
    [AddCommGroup M₂] [Module F M₂] [Module.Finite F M₂]
    [AddCommGroup N₂] [Module F N₂]
    (g₁ : M₁ →ₗ[F] N₁) (g₂ : M₂ →ₗ[F] N₂) :
    Module.finrank F (LinearMap.ker (g₁.prodMap g₂)) =
      Module.finrank F (LinearMap.ker g₁) + Module.finrank F (LinearMap.ker g₂) := by
  rw [(kerProdMapEquiv g₁ g₂).finrank_eq, Module.finrank_prod]

/-- An intertwining linear equivalence restricts to a linear equivalence between kernels. -/
def kerEquivOfIntertwines {F : Type u} [Field F]
    {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {e : V ≃ₗ[F] W} {T : Module.End F V} {S : Module.End F W}
    (h : Intertwines e T S) :
    LinearMap.ker T ≃ₗ[F] LinearMap.ker S where
  toFun x :=
    ⟨e x.1, by
      rw [LinearMap.mem_ker, ← h.apply, LinearMap.mem_ker.mp x.2, map_zero]⟩
  invFun y :=
    ⟨e.symm y.1, by
      rw [LinearMap.mem_ker, ← h.symm.apply, LinearMap.mem_ker.mp y.2, map_zero]⟩
  left_inv x := by
    ext
    exact e.symm_apply_apply x.1
  right_inv y := by
    ext
    exact e.apply_symm_apply y.1
  map_add' x y := by
    ext
    exact map_add e x.1 y.1
  map_smul' c x := by
    ext
    exact map_smul e c x.1

/-- Intertwining linear equivalences preserve `finrank` of kernels of polynomial evaluations. -/
theorem finrank_ker_aeval_eq_of_intertwines {F : Type u} [Field F]
    {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {e : V ≃ₗ[F] W} {T : Module.End F V} {S : Module.End F W}
    (h : Intertwines e T S) (q : F[X]) :
    Module.finrank F (LinearMap.ker (Polynomial.aeval T q)) =
      Module.finrank F (LinearMap.ker (Polynomial.aeval S q)) :=
  (kerEquivOfIntertwines (h.aeval q)).finrank_eq

end KernelTransportAndProduct

section SingleBlockAndFactorNullity

/-- Two monic irreducible polynomials divide each other only when they are equal. -/
theorem eq_of_monic_irreducible_dvd {F : Type u} [Field F] {h f : F[X]}
    (hhm : h.Monic) (hfm : f.Monic) (hhi : Irreducible h) (hfi : Irreducible f)
    (hdvd : h ∣ f) : h = f := by
  rcases hdvd with ⟨q, rfl⟩
  rcases hfi.isUnit_or_isUnit rfl with hu | hq
  · exact absurd hu hhi.not_isUnit
  · exact Polynomial.eq_of_monic_of_associated hhm hfm (associated_mul_unit_right h q hq)

/-- On a single block `AdjoinRoot h`, `aeval (blockOp F h) h = 0`. -/
theorem aeval_blockOp_self {F : Type u} [Field F] (h : F[X]) :
    Polynomial.aeval (blockOp F h) h = 0 := by
  ext x
  rw [aeval_blockOp_apply, AdjoinRoot.mk_self, zero_mul, LinearMap.zero_apply]

/-- On a single block `AdjoinRoot h`, `ker (aeval (blockOp F h) h) = ⊤`. -/
theorem ker_aeval_blockOp_self {F : Type u} [Field F] (h : F[X]) :
    LinearMap.ker (Polynomial.aeval (blockOp F h) h) = ⊤ := by
  rw [aeval_blockOp_self, LinearMap.ker_zero]

/-- On a single block `AdjoinRoot h` for distinct monic irreducibles `h ≠ f`,
`aeval (blockOp F h) f` is injective (equivalently has trivial kernel). -/
theorem ker_aeval_blockOp_ne {F : Type u} [Field F] {h f : F[X]}
    (hhm : h.Monic) (hfm : f.Monic) (hhi : Irreducible h) (hfi : Irreducible f)
    (hne : h ≠ f) :
    LinearMap.ker (Polynomial.aeval (blockOp F h) f) = ⊥ := by
  have : Fact (Irreducible h) := ⟨hhi⟩
  have hndvd : ¬ h ∣ f := fun hdvd => hne (eq_of_monic_irreducible_dvd hhm hfm hhi hfi hdvd)
  have hmk : AdjoinRoot.mk h f ≠ 0 := by
    intro h0
    exact hndvd (AdjoinRoot.mk_eq_zero.mp h0)
  rw [LinearMap.ker_eq_bot']
  intro x hx
  rw [aeval_blockOp_apply] at hx
  exact (mul_eq_zero.mp hx).resolve_left hmk

/-- Nullity of `aeval (blockOp F h.1) f.1` on a single cyclic block `AdjoinRoot h.1`. -/
theorem finrank_ker_aeval_blockOp {F : Type u} [Field F] {A : ℕ}
    [DecidableEq (Divisor F A)] (h f : Divisor F A) :
    Module.finrank F (LinearMap.ker (Polynomial.aeval (blockOp F h.1) f.1)) =
      if h = f then f.1.natDegree else 0 := by
  by_cases hEq : h = f
  · subst hEq
    simp only [↓reduceIte]
    rw [ker_aeval_blockOp_self, finrank_top, finrank_adjoinRoot]
  · have hne : h.1 ≠ f.1 := fun hval => hEq (Subtype.ext hval)
    simp only [hEq, ↓reduceIte]
    rw [ker_aeval_blockOp_ne h.2.1 f.2.1 h.2.2.1 f.2.2.1 hne, finrank_bot]

/-- Factor nullity on the canonical block product `BlockProd F L` for any lawful `BEq`
(in particular `Classical.decEq` or any `DecidableEq` instance):
`finrank F (ker (aeval (blockProdOp F L) f.1)) = f.1.natDegree * L.count f`. -/
theorem factorNullity_blockProd {F : Type u} [Field F] {A : ℕ}
    [BEq (Divisor F A)] [LawfulBEq (Divisor F A)]
    (L : List (Divisor F A)) (f : Divisor F A) :
    Module.finrank F (LinearMap.ker (Polynomial.aeval (blockProdOp F L) f.1)) =
      f.1.natDegree * L.count f := by
  classical
  induction L with
  | nil =>
    have hsub :
        Subsingleton
          (LinearMap.ker (Polynomial.aeval (blockProdOp F ([] : List (Divisor F A))) f.1)) :=
      inferInstanceAs (Subsingleton (LinearMap.ker (Polynomial.aeval (1 : Module.End F PUnit) f.1)))
    rw [Module.finrank_eq_zero_of_subsingleton F _, List.count_nil, Nat.mul_zero]
  | cons h L ih =>
    have : Module.Finite F (AdjoinRoot h.1) := finite_adjoinRoot h.2.1.ne_zero
    change Module.finrank F
        (LinearMap.ker (Polynomial.aeval ((blockOp F h.1).prodMap (blockProdOp F L)) f.1)) =
      f.1.natDegree * (h :: L).count f
    rw [aeval_prodMap, finrank_ker_prodMap, finrank_ker_aeval_blockOp h f, ih, List.count_cons]
    by_cases hEq : h = f
    · subst hEq
      simp [Nat.mul_add, Nat.add_comm]
    · have hbeq : (h == f) = false := beq_false_of_ne hEq
      simp [hEq, hbeq]

/-- Classical-decidability specialization of `factorNullity_blockProd`. -/
theorem factorNullity_blockProd_classical {F : Type u} [Field F] {A : ℕ}
    (L : List (Divisor F A)) (f : Divisor F A) :
    letI := Classical.decEq (Divisor F A)
    Module.finrank F (LinearMap.ker (Polynomial.aeval (blockProdOp F L) f.1)) =
      f.1.natDegree * L.count f :=
  letI := Classical.decEq (Divisor F A)
  factorNullity_blockProd L f

/-- `factorNullity` transported along any intertwining linear equivalence `e : V ≃ₗ[F] BlockProd F L`. -/
theorem factorNullity {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] {A : ℕ} [BEq (Divisor F A)] [LawfulBEq (Divisor F A)]
    {T : Module.End F V} {L : List (Divisor F A)}
    {e : V ≃ₗ[F] BlockProd F L} (h : Intertwines e T (blockProdOp F L))
    (f : Divisor F A) :
    Module.finrank F (LinearMap.ker (Polynomial.aeval T f.1)) =
      f.1.natDegree * L.count f := by
  rw [finrank_ker_aeval_eq_of_intertwines h f.1, factorNullity_blockProd]

/-- Multiset-count form of `factorNullity` transported along `Intertwines`. -/
theorem factorNullity_multiset {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] {A : ℕ} [DecidableEq (Divisor F A)]
    {T : Module.End F V} {L : List (Divisor F A)}
    {e : V ≃ₗ[F] BlockProd F L} (h : Intertwines e T (blockProdOp F L))
    (f : Divisor F A) :
    Module.finrank F (LinearMap.ker (Polynomial.aeval T f.1)) =
      f.1.natDegree * (L : Multiset (Divisor F A)).count f := by
  rw [factorNullity h f, Multiset.coe_count]

end SingleBlockAndFactorNullity

section ProductPermEquiv

/-- Product associator intertwines nested `prodMap` endomorphisms. -/
theorem intertwines_prodAssoc {F : Type u} [Field F]
    {M₁ : Type*} {M₂ : Type*} {M₃ : Type*}
    [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂]
    [AddCommGroup M₃] [Module F M₃]
    (S₁ : Module.End F M₁) (S₂ : Module.End F M₂) (S₃ : Module.End F M₃) :
    Intertwines (LinearEquiv.prodAssoc F M₁ M₂ M₃)
      ((S₁.prodMap S₂).prodMap S₃) (S₁.prodMap (S₂.prodMap S₃)) := by
  refine Intertwines.of_apply fun ⟨⟨x, y⟩, z⟩ => ?_
  rfl

/-- Product swap intertwines `prodMap` endomorphisms. -/
theorem intertwines_prodComm {F : Type u} [Field F]
    {M₁ : Type*} {M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂]
    (S₁ : Module.End F M₁) (S₂ : Module.End F M₂) :
    Intertwines (LinearEquiv.prodComm F M₁ M₂)
      (S₁.prodMap S₂) (S₂.prodMap S₁) := by
  refine Intertwines.of_apply fun ⟨x, y⟩ => ?_
  rfl

/-- Concrete adjacent-block swap equivalence on `BlockProd`, built from product associators
and `LinearEquiv.prodComm`. -/
def blockProdSwapEquiv (F : Type u) [Field F] {A : ℕ}
    (x y : Divisor F A) (L : List (Divisor F A)) :
    BlockProd F (y :: x :: L) ≃ₗ[F] BlockProd F (x :: y :: L) :=
  ((LinearEquiv.prodAssoc F (AdjoinRoot y.1) (AdjoinRoot x.1) (BlockProd F L)).symm.trans
    ((LinearEquiv.prodComm F (AdjoinRoot y.1) (AdjoinRoot x.1)).prodCongr
      (LinearEquiv.refl F (BlockProd F L)))).trans
    (LinearEquiv.prodAssoc F (AdjoinRoot x.1) (AdjoinRoot y.1) (BlockProd F L))

/-- The adjacent-block swap equivalence intertwines the actual `blockProdOp` operators. -/
theorem blockProdSwapEquiv_intertwines (F : Type u) [Field F] {A : ℕ}
    (x y : Divisor F A) (L : List (Divisor F A)) :
    Intertwines (blockProdSwapEquiv F x y L)
      (blockProdOp F (y :: x :: L)) (blockProdOp F (x :: y :: L)) := by
  dsimp [blockProdSwapEquiv, blockProdOp]
  exact ((intertwines_prodAssoc (blockOp F y.1) (blockOp F x.1) (blockProdOp F L)).symm.trans
    ((intertwines_prodComm (blockOp F y.1) (blockOp F x.1)).prodCongr
      (Intertwines.refl (blockProdOp F L)))).trans
    (intertwines_prodAssoc (blockOp F x.1) (blockOp F y.1) (blockProdOp F L))

/-- Reverse direction: a list permutation yields an intertwining linear equivalence
between `BlockProd F L` and `BlockProd F L'`. -/
theorem nonempty_intertwines_blockProd_of_perm {F : Type u} [Field F] {A : ℕ}
    {L L' : List (Divisor F A)} (hperm : L.Perm L') :
    Nonempty { e : BlockProd F L ≃ₗ[F] BlockProd F L' //
      Intertwines e (blockProdOp F L) (blockProdOp F L') } := by
  induction hperm with
  | nil =>
    exact ⟨⟨LinearEquiv.refl F (BlockProd F []), Intertwines.refl (blockProdOp F [])⟩⟩
  | cons x _ ih =>
    rcases ih with ⟨⟨e, he⟩⟩
    exact ⟨⟨(LinearEquiv.refl F (AdjoinRoot x.1)).prodCongr e,
      (Intertwines.refl (blockOp F x.1)).prodCongr he⟩⟩
  | swap x y l =>
    exact ⟨⟨blockProdSwapEquiv F x y l, blockProdSwapEquiv_intertwines F x y l⟩⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨⟨e₁, he₁⟩⟩
    rcases ih₂ with ⟨⟨e₂, he₂⟩⟩
    exact ⟨⟨e₁.trans e₂, he₁.trans he₂⟩⟩

/-- Forward direction: an intertwining linear equivalence between `BlockProd F L` and
`BlockProd F L'` forces `L.Perm L'`, by canceling the strictly positive degree in
`factorNullity` and applying `List.perm_iff_count`. -/
theorem perm_of_intertwines_blockProd {F : Type u} [Field F] {A : ℕ}
    {L L' : List (Divisor F A)} {e : BlockProd F L ≃ₗ[F] BlockProd F L'}
    (h : Intertwines e (blockProdOp F L) (blockProdOp F L')) :
    L.Perm L' := by
  classical
  rw [List.perm_iff_count]
  intro f
  have hnull : f.1.natDegree * L.count f = f.1.natDegree * L'.count f := by
    calc
      f.1.natDegree * L.count f
          = Module.finrank F (LinearMap.ker (Polynomial.aeval (blockProdOp F L) f.1)) :=
            (factorNullity_blockProd L f).symm
      _ = Module.finrank F (LinearMap.ker (Polynomial.aeval (blockProdOp F L') f.1)) :=
            finrank_ker_aeval_eq_of_intertwines h f.1
      _ = f.1.natDegree * L'.count f :=
            factorNullity_blockProd L' f
  exact Nat.eq_of_mul_eq_mul_left f.2.2.1.natDegree_pos hnull

/-- Complete classification of `BlockProd` intertwining equivalences via `List.Perm`. -/
theorem nonempty_intertwines_blockProd_iff_perm {F : Type u} [Field F] {A : ℕ}
    (L L' : List (Divisor F A)) :
    Nonempty { e : BlockProd F L ≃ₗ[F] BlockProd F L' //
      Intertwines e (blockProdOp F L) (blockProdOp F L') } ↔ L.Perm L' :=
  ⟨fun ⟨⟨_, h⟩⟩ => perm_of_intertwines_blockProd h, nonempty_intertwines_blockProd_of_perm⟩

/-- Multiset-equality form of `nonempty_intertwines_blockProd_iff_perm`. -/
theorem nonempty_intertwines_blockProd_iff_multiset {F : Type u} [Field F] {A : ℕ}
    (L L' : List (Divisor F A)) :
    Nonempty { e : BlockProd F L ≃ₗ[F] BlockProd F L' //
      Intertwines e (blockProdOp F L) (blockProdOp F L') } ↔
      (L : Multiset (Divisor F A)) = (L' : Multiset (Divisor F A)) := by
  rw [nonempty_intertwines_blockProd_iff_perm, Multiset.coe_eq_coe]

/-- Existential form of `nonempty_intertwines_blockProd_iff_perm`. -/
theorem exists_intertwines_blockProd_iff_perm {F : Type u} [Field F] {A : ℕ}
    (L L' : List (Divisor F A)) :
    (∃ e : BlockProd F L ≃ₗ[F] BlockProd F L',
      Intertwines e (blockProdOp F L) (blockProdOp F L')) ↔ L.Perm L' := by
  rw [← nonempty_intertwines_blockProd_iff_perm]
  exact ⟨fun ⟨e, h⟩ => ⟨⟨e, h⟩⟩, fun ⟨⟨e, h⟩⟩ => ⟨e, h⟩⟩

end ProductPermEquiv

section GLQuotient

/-- Total degree of a multiset of monic irreducible divisors of `X ^ A - 1`. -/
def multisetDim {F : Type u} [Field F] {A : ℕ} (m : Multiset (Divisor F A)) : ℕ :=
  (m.map fun f => f.1.natDegree).sum

@[simp]
theorem multisetDim_coe {F : Type u} [Field F] {A : ℕ} (L : List (Divisor F A)) :
    multisetDim (L : Multiset (Divisor F A)) = blockDim L := by
  simp [multisetDim, blockDim]

/-- Operators `T : Module.End F V` satisfying `T ^ A = 1`. -/
abbrev FiniteOrderOp (F : Type u) [Field F] (V : Type v)
    [AddCommGroup V] [Module F V] (A : ℕ) : Type v :=
  { T : Module.End F V // T ^ A = 1 }

/-- GL-conjugacy (intertwining linear equivalence on `V`) for operators with `T ^ A = 1`. -/
def OpConj {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] {A : ℕ}
    (T₁ T₂ : FiniteOrderOp F V A) : Prop :=
  ∃ e : V ≃ₗ[F] V, Intertwines e T₁.1 T₂.1

/-- Setoid of `GL(V)`-conjugacy on `{ T : Module.End F V // T ^ A = 1 }`. -/
def opConjSetoid (F : Type u) [Field F] (V : Type v)
    [AddCommGroup V] [Module F V] (A : ℕ) : Setoid (FiniteOrderOp F V A) where
  r := OpConj
  iseqv :=
    { refl := fun T => ⟨LinearEquiv.refl F V, Intertwines.refl T.1⟩
      symm := fun ⟨e, h⟩ => ⟨e.symm, h.symm⟩
      trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ⟨e₁.trans e₂, h₁.trans h₂⟩ }

/-- Quotient of `{ T : Module.End F V // T ^ A = 1 }` by `GL(V)`-intertwining equivalence. -/
abbrev OpClasses (F : Type u) [Field F] (V : Type v)
    [AddCommGroup V] [Module F V] (A : ℕ) : Type v :=
  Quotient (opConjSetoid F V A)

/-- Multisets of monic irreducible divisors of `X ^ A - 1` with total degree `d`. -/
abbrev DivisorMultiset (F : Type u) [Field F] (A : ℕ) (d : ℕ) : Type u :=
  { m : Multiset (Divisor F A) // multisetDim m = d }

/-- Two operators with block decompositions `L₁` and `L₂` intertwine by a linear equivalence
`V₁ ≃ₗ[F] V₂` if and only if their block lists are permutations (equivalently have the same
multiset). -/
theorem gl_iff {F : Type u} [Field F] {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    {A : ℕ} {T₁ : Module.End F V₁} {T₂ : Module.End F V₂}
    {L₁ L₂ : List (Divisor F A)}
    {e₁ : V₁ ≃ₗ[F] BlockProd F L₁} {e₂ : V₂ ≃ₗ[F] BlockProd F L₂}
    (h₁ : Intertwines e₁ T₁ (blockProdOp F L₁))
    (h₂ : Intertwines e₂ T₂ (blockProdOp F L₂)) :
    (∃ e : V₁ ≃ₗ[F] V₂, Intertwines e T₁ T₂) ↔
      (L₁ : Multiset (Divisor F A)) = (L₂ : Multiset (Divisor F A)) := by
  constructor
  · rintro ⟨e, he⟩
    have hprod : Intertwines (e₁.symm.trans (e.trans e₂)) (blockProdOp F L₁) (blockProdOp F L₂) :=
      h₁.symm.trans (he.trans h₂)
    exact Multiset.coe_eq_coe.mpr (perm_of_intertwines_blockProd hprod)
  · intro hm
    rcases (nonempty_intertwines_blockProd_iff_multiset L₁ L₂).mpr hm with ⟨⟨eB, heB⟩⟩
    exact ⟨e₁.trans (eB.trans e₂.symm), h₁.trans (heB.trans h₂.symm)⟩

/-- Helper choosing the canonical divisor multiset of an operator `T ^ A = 1` via `decomp_exists`. -/
private def opToDivisorMultiset {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hA : (A : F) ≠ 0) (T : FiniteOrderOp F V A) :
    DivisorMultiset F A (Module.finrank F V) :=
  let h := decomp_exists hA T.2
  ⟨(h.choose : Multiset (Divisor F A)), by
    rw [multisetDim_coe]
    exact h.choose_spec.choose_spec.1⟩

private theorem opToDivisorMultiset_eq_of_intertwines {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hA : (A : F) ≠ 0) (T : FiniteOrderOp F V A)
    {L : List (Divisor F A)} {e : V ≃ₗ[F] BlockProd F L}
    (h : Intertwines e T.1 (blockProdOp F L)) :
    (opToDivisorMultiset hA T).1 = (L : Multiset (Divisor F A)) := by
  have hex := decomp_exists hA T.2
  have hchosen : Intertwines hex.choose_spec.choose T.1 (blockProdOp F hex.choose) :=
    hex.choose_spec.choose_spec.2
  exact (gl_iff hchosen h).mp ⟨LinearEquiv.refl F V, Intertwines.refl T.1⟩

/-- Quotient equivalence from `GL(V)`-conjugacy classes of operators `T ^ A = 1` on a fixed
finite-dimensional `F`-vector space `V` (with `(A : F) ≠ 0`) to multisets of monic irreducible
divisors of `X ^ A - 1` of total degree `Module.finrank F V`. -/
def glEquiv {F : Type u} [Field F] (V : Type v)
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hA : (A : F) ≠ 0) :
    OpClasses F V A ≃ DivisorMultiset F A (Module.finrank F V) := by
  let toFun : OpClasses F V A → DivisorMultiset F A (Module.finrank F V) :=
    Quotient.lift (opToDivisorMultiset hA) fun T₁ T₂ hconj => by
      have hex₁ := decomp_exists hA T₁.2
      have hex₂ := decomp_exists hA T₂.2
      apply Subtype.ext
      exact (gl_iff hex₁.choose_spec.choose_spec.2 hex₂.choose_spec.choose_spec.2).mp hconj
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro q₁ q₂ hEq
    refine Quotient.inductionOn₂ q₁ q₂ (fun T₁ T₂ hEq => ?_) hEq
    apply Quotient.sound
    have hex₁ := decomp_exists hA T₁.2
    have hex₂ := decomp_exists hA T₂.2
    exact (gl_iff hex₁.choose_spec.choose_spec.2 hex₂.choose_spec.choose_spec.2).mpr
      (congrArg Subtype.val hEq)
  · rintro ⟨m, hm⟩
    obtain ⟨L, rfl⟩ := Quotient.exists_rep m
    have hdim : Module.finrank F V = blockDim L := by
      simpa [multisetDim_coe] using hm.symm
    obtain ⟨T, e, hTA, hinter⟩ := decomp_realize (V := V) L hdim
    refine ⟨Quotient.mk (opConjSetoid F V A) ⟨T, hTA⟩, ?_⟩
    apply Subtype.ext
    exact opToDivisorMultiset_eq_of_intertwines hA ⟨T, hTA⟩ hinter

/-- Characterization of `glEquiv` on a class `⟦T⟧` via any block decomposition of `T`. -/
theorem glEquiv_mk_val_eq {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hA : (A : F) ≠ 0) (T : FiniteOrderOp F V A)
    {L : List (Divisor F A)} {e : V ≃ₗ[F] BlockProd F L}
    (h : Intertwines e T.1 (blockProdOp F L)) :
    (glEquiv V hA (Quotient.mk (opConjSetoid F V A) T)).1 = (L : Multiset (Divisor F A)) :=
  opToDivisorMultiset_eq_of_intertwines hA T h

/-- Complete characterization of `glEquiv V hA ⟦T⟧ = m` in terms of block decompositions. -/
theorem glEquiv_mk_eq_iff {F : Type u} [Field F] {V : Type v}
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hA : (A : F) ≠ 0) (T : FiniteOrderOp F V A)
    (m : DivisorMultiset F A (Module.finrank F V)) :
    glEquiv V hA (Quotient.mk (opConjSetoid F V A) T) = m ↔
      ∃ (L : List (Divisor F A)) (e : V ≃ₗ[F] BlockProd F L),
        (L : Multiset (Divisor F A)) = m.1 ∧ Intertwines e T.1 (blockProdOp F L) := by
  constructor
  · intro hEq
    obtain ⟨L, e, _, hinter⟩ := decomp_exists hA T.2
    refine ⟨L, e, ?_, hinter⟩
    have hval := glEquiv_mk_val_eq hA T hinter
    exact hval.symm.trans (congrArg Subtype.val hEq)
  · rintro ⟨L, e, hL, hinter⟩
    apply Subtype.ext
    exact (glEquiv_mk_val_eq hA T hinter).trans hL

/-- Version of `glEquiv` taking separability of `X ^ A - 1` directly. -/
def glEquiv_of_separable {F : Type u} [Field F] (V : Type v)
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hsep : (polyPowSubOne F A).Separable) :
    OpClasses F V A ≃ DivisorMultiset F A (Module.finrank F V) :=
  glEquiv V (separable_polyPowSubOne_iff.mp hsep)

/-- Finite-field specialization of `glEquiv` under `Nat.Coprime A (ringChar F)`. -/
def glEquiv_finiteField {F : Type u} [Field F] [Finite F] (V : Type v)
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : ℕ} (hcop : Nat.Coprime A (ringChar F)) :
    OpClasses F V A ≃ DivisorMultiset F A (Module.finrank F V) :=
  glEquiv V (cast_ne_zero_of_finite_coprime_ringChar hcop)

end GLQuotient

end Kourovka.A8.BlockInvariant
