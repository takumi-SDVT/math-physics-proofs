import Kourovka.A8.RootBlockLink

/-!
# Power transport for simple cyclic blocks (`W1599-17 G3: PowerTransport`)

For `F = ZMod R` (`[Fact R.Prime]`), `[NeZero A]`, `hcop : Nat.Coprime R A`,
`u : (ZMod A)ˣ`, and `f : SimpleSplit.Divisor (ZMod R) A`:

* Choosing a root `z ∈ SplitField R A` of `f.1` gives an injective `ZMod R`-algebra
  embedding `AdjoinRoot f.1 →ₐ[ZMod R] SplitField R A` sending `AdjoinRoot.root f.1` to `z`.
* By `RootCoordinates.factorPow_eq_minpoly_pow`, the polynomial
  `(RootBlockLink.unitBlockEquiv hcop u f).1` annihilates `z ^ (u : ZMod A).val`, hence by
  injectivity it annihilates `(AdjoinRoot.root f.1) ^ (u : ZMod A).val` in `AdjoinRoot f.1`.
* Lifting via `AdjoinRoot.liftAlgHom` produces an injective `ZMod R`-algebra homomorphism
  `AdjoinRoot (unitBlockEquiv hcop u f).1 →ₐ[ZMod R] AdjoinRoot f.1` sending the root to
  `(AdjoinRoot.root f.1) ^ (u : ZMod A).val`. Equality of `finrank` (from
  `RootBlockLink.unitBlock_degree` and `SimpleSplit.finrank_adjoinRoot`) yields bijectivity.
* Taking the inverse algebra equivalence gives
  `blockPowEquiv : AdjoinRoot f.1 ≃ₗ[ZMod R] AdjoinRoot (unitBlockEquiv hcop u f).1`
  satisfying
  `SimpleSplit.Intertwines (blockPowEquiv hcop u f)
    ((blockOp (ZMod R) f.1) ^ (u : ZMod A).val)
    (blockOp (ZMod R) (unitBlockEquiv hcop u f).1)`.
* Induction over `L : List (Divisor (ZMod R) A)` extends this via `LinearEquiv.prodCongr` to
  `blockProdOp (ZMod R) L` and `L.map (unitBlockEquiv hcop u)`, and composition with
  `Intertwines.pow` and `Intertwines.trans` transports any existing decomposition `e` of `T`
  to a decomposition of `T ^ (u : ZMod A).val`.
* Explicit edge-case results cover the empty list `[]`, zero-dimensional / subsingleton spaces,
  and `A = 1`.
-/

noncomputable section

namespace Kourovka.A8.PowerTransport

open Polynomial
open Kourovka.A8.SimpleSplit
open Kourovka.A8.RootBlockLink
open Kourovka1599.RootCoordinates

section SingleBlock

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- The image polynomial `(unitBlockEquiv hcop u f).1` annihilates
`(AdjoinRoot.root f.1) ^ (u : ZMod A).val` inside `AdjoinRoot f.1`. -/
theorem aeval_root_pow_unitBlock_eq_zero (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    Polynomial.aeval ((AdjoinRoot.root f.1) ^ (u : ZMod A).val)
      (unitBlockEquiv hcop u f).1 = 0 := by
  obtain ⟨z, hz⟩ := factorDivisor_exists_root f
  have : Fact (Irreducible f.1) := ⟨f.2.2.1⟩
  let ι : AdjoinRoot f.1 →ₐ[ZMod R] SplitField R A :=
    AdjoinRoot.liftAlgHom f.1 (Algebra.ofId (ZMod R) (SplitField R A)) z
      (by simpa [Polynomial.aeval_def] using hz)
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  have hι_root : ι (AdjoinRoot.root f.1) = z := by
    simp [ι]
  have hmin : (unitBlockEquiv hcop u f).1 = minpoly (ZMod R) (z ^ (u : ZMod A).val) :=
    factorPow_eq_minpoly_pow (u : ZMod A) f hz
  have hz_pow : Polynomial.aeval (z ^ (u : ZMod A).val) (unitBlockEquiv hcop u f).1 = 0 := by
    rw [hmin]
    exact minpoly.aeval (ZMod R) (z ^ (u : ZMod A).val)
  apply hι_inj
  rw [map_zero, ← Polynomial.aeval_algHom_apply, map_pow, hι_root, hz_pow]

/-- The `ZMod R`-algebra homomorphism from `AdjoinRoot (unitBlockEquiv hcop u f).1` to
`AdjoinRoot f.1` sending `AdjoinRoot.root (unitBlockEquiv hcop u f).1` to
`(AdjoinRoot.root f.1) ^ (u : ZMod A).val`. -/
def blockPowAlgHomSymm (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    AdjoinRoot (unitBlockEquiv hcop u f).1 →ₐ[ZMod R] AdjoinRoot f.1 :=
  AdjoinRoot.liftAlgHom (unitBlockEquiv hcop u f).1
    (Algebra.ofId (ZMod R) (AdjoinRoot f.1))
    ((AdjoinRoot.root f.1) ^ (u : ZMod A).val)
    (by simpa [Polynomial.aeval_def] using aeval_root_pow_unitBlock_eq_zero hcop u f)

@[simp]
theorem blockPowAlgHomSymm_root (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    blockPowAlgHomSymm hcop u f (AdjoinRoot.root (unitBlockEquiv hcop u f).1) =
      (AdjoinRoot.root f.1) ^ (u : ZMod A).val := by
  simp [blockPowAlgHomSymm]

theorem blockPowAlgHomSymm_bijective (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    Function.Bijective (blockPowAlgHomSymm hcop u f) := by
  let g := unitBlockEquiv hcop u f
  have : Fact (Irreducible f.1) := ⟨f.2.2.1⟩
  have : Fact (Irreducible g.1) := ⟨g.2.2.1⟩
  have : Module.Finite (ZMod R) (AdjoinRoot g.1) := finite_adjoinRoot g.2.1.ne_zero
  have : Module.Finite (ZMod R) (AdjoinRoot f.1) := finite_adjoinRoot f.2.1.ne_zero
  have hinj : Function.Injective (blockPowAlgHomSymm hcop u f) :=
    (blockPowAlgHomSymm hcop u f).toRingHom.injective
  have hfinrank :
      Module.finrank (ZMod R) (AdjoinRoot g.1) = Module.finrank (ZMod R) (AdjoinRoot f.1) := by
    rw [finrank_adjoinRoot, finrank_adjoinRoot, unitBlock_degree hcop u f]
  have hsurj : Function.Surjective (blockPowAlgHomSymm hcop u f) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (blockPowAlgHomSymm hcop u f).toLinearMap) hfinrank).mp hinj
  exact ⟨hinj, hsurj⟩

/-- The `ZMod R`-algebra equivalence `AdjoinRoot f.1 ≃ₐ[ZMod R] AdjoinRoot (unitBlockEquiv hcop u f).1`
whose inverse sends `AdjoinRoot.root (unitBlockEquiv hcop u f).1` to
`(AdjoinRoot.root f.1) ^ (u : ZMod A).val`. -/
def blockPowAlgEquiv (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    AdjoinRoot f.1 ≃ₐ[ZMod R] AdjoinRoot (unitBlockEquiv hcop u f).1 :=
  (AlgEquiv.ofBijective (blockPowAlgHomSymm hcop u f)
    (blockPowAlgHomSymm_bijective hcop u f)).symm

@[simp]
theorem blockPowAlgEquiv_symm_root (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    (blockPowAlgEquiv hcop u f).symm (AdjoinRoot.root (unitBlockEquiv hcop u f).1) =
      (AdjoinRoot.root f.1) ^ (u : ZMod A).val := by
  change blockPowAlgHomSymm hcop u f (AdjoinRoot.root (unitBlockEquiv hcop u f).1) = _
  exact blockPowAlgHomSymm_root hcop u f

@[simp]
theorem blockPowAlgEquiv_root_pow (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    blockPowAlgEquiv hcop u f ((AdjoinRoot.root f.1) ^ (u : ZMod A).val) =
      AdjoinRoot.root (unitBlockEquiv hcop u f).1 := by
  rw [← blockPowAlgEquiv_symm_root hcop u f, AlgEquiv.apply_symm_apply]

/-- Linear equivalence `AdjoinRoot f.1 ≃ₗ[ZMod R] AdjoinRoot (unitBlockEquiv hcop u f).1`
intertwining `(blockOp (ZMod R) f.1) ^ (u : ZMod A).val` with
`blockOp (ZMod R) (unitBlockEquiv hcop u f).1`. -/
def blockPowEquiv (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    AdjoinRoot f.1 ≃ₗ[ZMod R] AdjoinRoot (unitBlockEquiv hcop u f).1 :=
  (blockPowAlgEquiv hcop u f).toLinearEquiv

/-- Exact single-block intertwining in the forward direction:
`blockPowEquiv hcop u f` intertwines `(blockOp (ZMod R) f.1) ^ (u : ZMod A).val`
with `blockOp (ZMod R) (unitBlockEquiv hcop u f).1`. -/
theorem blockPowEquiv_intertwines (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    Intertwines (blockPowEquiv hcop u f)
      ((blockOp (ZMod R) f.1) ^ (u : ZMod A).val)
      (blockOp (ZMod R) (unitBlockEquiv hcop u f).1) := by
  have hsymm :
      Intertwines (blockPowEquiv hcop u f).symm
        (blockOp (ZMod R) (unitBlockEquiv hcop u f).1)
        ((blockOp (ZMod R) f.1) ^ (u : ZMod A).val) := by
    refine Intertwines.of_apply fun y => ?_
    change (blockPowAlgEquiv hcop u f).symm
        (AdjoinRoot.root (unitBlockEquiv hcop u f).1 * y) =
      ((blockOp (ZMod R) f.1) ^ (u : ZMod A).val) ((blockPowAlgEquiv hcop u f).symm y)
    rw [map_mul, blockPowAlgEquiv_symm_root, blockOp_pow_apply]
  simpa using hsymm.symm

end SingleBlock

section BlockProduct

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- Powers of a product of endomorphisms act componentwise. -/
theorem prodMap_pow {F : Type*} [Field F] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    (S₁ : Module.End F M₁) (S₂ : Module.End F M₂) (n : ℕ) :
    (S₁.prodMap S₂) ^ n = (S₁ ^ n).prodMap (S₂ ^ n) := by
  induction n with
  | zero =>
    exact LinearMap.prodMap_one.symm
  | succ n ih =>
    rw [pow_succ', ih, LinearMap.prodMap_mul, ← pow_succ', ← pow_succ']

/-- Linear equivalence between `BlockProd (ZMod R) L` and
`BlockProd (ZMod R) (L.map (unitBlockEquiv hcop u))`, constructed by product induction. -/
def blockProdPowEquiv (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ) :
    ∀ L : List (Divisor (ZMod R) A),
      BlockProd (ZMod R) L ≃ₗ[ZMod R] BlockProd (ZMod R) (L.map (unitBlockEquiv hcop u))
  | [] => LinearEquiv.refl (ZMod R) PUnit
  | f :: L => (blockPowEquiv hcop u f).prodCongr (blockProdPowEquiv hcop u L)

@[simp]
theorem blockProdPowEquiv_nil (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ) :
    blockProdPowEquiv hcop u ([] : List (Divisor (ZMod R) A)) =
      LinearEquiv.refl (ZMod R) PUnit :=
  rfl

@[simp]
theorem blockProdPowEquiv_cons (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) (L : List (Divisor (ZMod R) A)) :
    blockProdPowEquiv hcop u (f :: L) =
      (blockPowEquiv hcop u f).prodCongr (blockProdPowEquiv hcop u L) :=
  rfl

/-- Product-level intertwining: `blockProdPowEquiv hcop u L` intertwines
`(blockProdOp (ZMod R) L) ^ (u : ZMod A).val` with
`blockProdOp (ZMod R) (L.map (unitBlockEquiv hcop u))`. -/
theorem blockProdPowEquiv_intertwines (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (L : List (Divisor (ZMod R) A)) :
    Intertwines (blockProdPowEquiv hcop u L)
      ((blockProdOp (ZMod R) L) ^ (u : ZMod A).val)
      (blockProdOp (ZMod R) (L.map (unitBlockEquiv hcop u))) := by
  induction L with
  | nil =>
    change Intertwines (LinearEquiv.refl (ZMod R) PUnit)
      ((1 : Module.End (ZMod R) PUnit) ^ (u : ZMod A).val) 1
    rw [one_pow]
    exact Intertwines.refl 1
  | cons f L ih =>
    change Intertwines ((blockPowEquiv hcop u f).prodCongr (blockProdPowEquiv hcop u L))
      (((blockOp (ZMod R) f.1).prodMap (blockProdOp (ZMod R) L)) ^ (u : ZMod A).val)
      ((blockOp (ZMod R) (unitBlockEquiv hcop u f).1).prodMap
        (blockProdOp (ZMod R) (L.map (unitBlockEquiv hcop u))))
    rw [prodMap_pow]
    exact (blockPowEquiv_intertwines hcop u f).prodCongr ih

end BlockProduct

section DecompTransport

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- Transported decomposition equivalence for `T ^ (u : ZMod A).val` obtained from an existing
decomposition `e : V ≃ₗ[ZMod R] BlockProd (ZMod R) L`. -/
def decompPowEquiv (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    {V : Type*} [AddCommGroup V] [Module (ZMod R) V]
    {L : List (Divisor (ZMod R) A)}
    (e : V ≃ₗ[ZMod R] BlockProd (ZMod R) L) :
    V ≃ₗ[ZMod R] BlockProd (ZMod R) (L.map (unitBlockEquiv hcop u)) :=
  e.trans (blockProdPowEquiv hcop u L)

/-- Transporting an existing block decomposition `e` of `T` yields a decomposition of
`T ^ (u : ZMod A).val` with divisor list `L.map (unitBlockEquiv hcop u)`. -/
theorem decompPowEquiv_intertwines (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    {V : Type*} [AddCommGroup V] [Module (ZMod R) V]
    {L : List (Divisor (ZMod R) A)} {T : Module.End (ZMod R) V}
    {e : V ≃ₗ[ZMod R] BlockProd (ZMod R) L}
    (he : Intertwines e T (blockProdOp (ZMod R) L)) :
    Intertwines (decompPowEquiv hcop u e)
      (T ^ (u : ZMod A).val)
      (blockProdOp (ZMod R) (L.map (unitBlockEquiv hcop u))) :=
  (he.pow (u : ZMod A).val).trans (blockProdPowEquiv_intertwines hcop u L)

/-- Combined transport of dimension and intertwining along an existing decomposition `e` of `T`. -/
theorem transport_decomp_pow (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    {V : Type*} [AddCommGroup V] [Module (ZMod R) V]
    {L : List (Divisor (ZMod R) A)} {T : Module.End (ZMod R) V}
    {e : V ≃ₗ[ZMod R] BlockProd (ZMod R) L}
    (hdim : blockDim L = Module.finrank (ZMod R) V)
    (he : Intertwines e T (blockProdOp (ZMod R) L)) :
    blockDim (L.map (unitBlockEquiv hcop u)) = Module.finrank (ZMod R) V ∧
    Intertwines (decompPowEquiv hcop u e)
      (T ^ (u : ZMod A).val)
      (blockProdOp (ZMod R) (L.map (unitBlockEquiv hcop u))) :=
  ⟨(blockDim_map_unit hcop u L).trans hdim, decompPowEquiv_intertwines hcop u he⟩

end DecompTransport

section EdgeCases

variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- Explicit empty-list case: `blockProdPowEquiv` on `[]` intertwines
`(blockProdOp (ZMod R) []) ^ (u : ZMod A).val` with `blockProdOp (ZMod R) []`. -/
theorem blockProdPowEquiv_intertwines_nil (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ) :
    Intertwines (blockProdPowEquiv hcop u ([] : List (Divisor (ZMod R) A)))
      ((blockProdOp (ZMod R) ([] : List (Divisor (ZMod R) A))) ^ (u : ZMod A).val)
      (blockProdOp (ZMod R) (([] : List (Divisor (ZMod R) A)).map (unitBlockEquiv hcop u))) :=
  blockProdPowEquiv_intertwines hcop u []

/-- Explicit zero-space (`Subsingleton V`) transport: any endomorphism on a zero space
admits the empty-list decomposition for `T ^ (u : ZMod A).val`. -/
theorem exists_decomp_pow_subsingleton (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    {V : Type*} [AddCommGroup V] [Module (ZMod R) V] [Subsingleton V]
    (T : Module.End (ZMod R) V) :
    ∃ e : V ≃ₗ[ZMod R] BlockProd (ZMod R)
        (([] : List (Divisor (ZMod R) A)).map (unitBlockEquiv hcop u)),
      blockDim (([] : List (Divisor (ZMod R) A)).map (unitBlockEquiv hcop u)) =
        Module.finrank (ZMod R) V ∧
      Intertwines e (T ^ (u : ZMod A).val)
        (blockProdOp (ZMod R) (([] : List (Divisor (ZMod R) A)).map (unitBlockEquiv hcop u))) := by
  let e₀ : V ≃ₗ[ZMod R] BlockProd (ZMod R) ([] : List (Divisor (ZMod R) A)) :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ x
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he₀ : Intertwines e₀ T (blockProdOp (ZMod R) ([] : List (Divisor (ZMod R) A))) :=
    Intertwines.of_apply fun _ => rfl
  have hdim : blockDim ([] : List (Divisor (ZMod R) A)) = Module.finrank (ZMod R) V := by
    simp [Module.finrank_eq_zero_of_subsingleton]
  exact ⟨decompPowEquiv hcop u e₀, transport_decomp_pow hcop u hdim he₀⟩

/-- Explicit `finrank = 0` specialization of zero-space transport. -/
theorem exists_decomp_pow_of_finrank_zero (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    {V : Type*} [AddCommGroup V] [Module (ZMod R) V] [Module.Finite (ZMod R) V]
    (hV : Module.finrank (ZMod R) V = 0) (T : Module.End (ZMod R) V) :
    ∃ e : V ≃ₗ[ZMod R] BlockProd (ZMod R)
        (([] : List (Divisor (ZMod R) A)).map (unitBlockEquiv hcop u)),
      blockDim (([] : List (Divisor (ZMod R) A)).map (unitBlockEquiv hcop u)) =
        Module.finrank (ZMod R) V ∧
      Intertwines e (T ^ (u : ZMod A).val)
        (blockProdOp (ZMod R) (([] : List (Divisor (ZMod R) A)).map (unitBlockEquiv hcop u))) := by
  have : Subsingleton V :=
    not_nontrivial_iff_subsingleton.mp fun h => (Module.finrank_pos_iff.mpr h).ne' hV
  exact exists_decomp_pow_subsingleton hcop u T

/-- At `A = 1`, every unit `u : (ZMod 1)ˣ` has `(u : ZMod 1).val = 0`. -/
theorem unit_zmod_one_val (u : (ZMod 1)ˣ) : (u : ZMod 1).val = 0 :=
  Subsingleton.elim (u : ZMod 1) 0 ▸ rfl

/-- At `A = 1`, `unitBlockEquiv` is the identity on `Divisor (ZMod R) 1`. -/
theorem unitBlockEquiv_one_apply (hcop : Nat.Coprime R 1) (u : (ZMod 1)ˣ)
    (f : Divisor (ZMod R) 1) :
    unitBlockEquiv hcop u f = f := by
  have hu : (u : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
  change factorPow (u : ZMod 1) f = f
  rw [hu]
  exact factorPow_one f

/-- Explicit `A = 1` single-block intertwining (where `(u : ZMod 1).val = 0` and
`unitBlockEquiv hcop u f = f`). -/
theorem blockPowEquiv_intertwines_one (hcop : Nat.Coprime R 1) (u : (ZMod 1)ˣ)
    (f : Divisor (ZMod R) 1) :
    Intertwines (blockPowEquiv hcop u f)
      ((blockOp (ZMod R) f.1) ^ (u : ZMod 1).val)
      (blockOp (ZMod R) (unitBlockEquiv hcop u f).1) :=
  blockPowEquiv_intertwines hcop u f

/-- Explicit `A = 1` list-map invariance and decomposition transport. -/
theorem decompPowEquiv_intertwines_one (hcop : Nat.Coprime R 1) (u : (ZMod 1)ˣ)
    {V : Type*} [AddCommGroup V] [Module (ZMod R) V]
    {L : List (Divisor (ZMod R) 1)} {T : Module.End (ZMod R) V}
    {e : V ≃ₗ[ZMod R] BlockProd (ZMod R) L}
    (he : Intertwines e T (blockProdOp (ZMod R) L)) :
    L.map (unitBlockEquiv hcop u) = L ∧
    Intertwines (decompPowEquiv hcop u e)
      (T ^ (u : ZMod 1).val)
      (blockProdOp (ZMod R) (L.map (unitBlockEquiv hcop u))) := by
  refine ⟨?_, decompPowEquiv_intertwines hcop u he⟩
  have h : (⇑(unitBlockEquiv hcop u) : Divisor (ZMod R) 1 → Divisor (ZMod R) 1) = id :=
    funext (unitBlockEquiv_one_apply hcop u)
  rw [h, List.map_id]

end EdgeCases

end Kourovka.A8.PowerTransport
