import Kourovka.A5.CentralPower
import Kourovka.A5.CentralModels
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# G5 / Branch I: Classification of Elementary-Center Groups of Order `p^4`

For an arbitrary finite group `G` satisfying `Kourovka1599.A5.CentralPower.BranchIContext G p`
whose center is elementary abelian (`∀ z : Subgroup.center G, z ^ p = 1`), we prove that `G`
is isomorphic to one of the four elementary-center models in `Kourovka.A5.CentralModels`:
`IModel p .E0`, `IModel p .EL`, `IModel p .ET`, or `IModel p .E2`.

The proof follows the Branch I normalization route:
1. Equip `Additive (center G)` with its 2-dimensional `ZMod p`-vector space structure,
   identify `center G ⧸ pZ G p ≃* center G` (since `pZ G p = ⊥`), and form the linear
   power map `qElem : Additive (G ⧸ center G) →ₗ[ZMod p] Additive (center G)`.
2. Construct a faithful central homomorphism `planeMap : Multiplicative (Plane p) →* G`
   from any linearly independent pair `(c, d)` in `center G`.
3. Classify `qElem` by its rank (`0`, `1`, `2`) and, in rank `1`, whether its image equals
   the derived line `L = span {⁅a, b⁆}`, producing normalized generators `(a', b')` and
   central basis `(c, d)` in each of the four cases `.E0`, `.EL`, `.ET`, `.E2`.
4. Apply `Kourovka.A5.CentralModels.Row.recognizeTuple` directly to obtain the isomorphism.
-/

namespace Kourovka.A5.CentralElementaryClass

open Subgroup QuotientGroup Multiplicative
open Kourovka1599.A5.CentralPower
open Kourovka.A5.CentralModels
open scoped commutatorElement

section LinearAlgebraHelpers

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Explicit linear independence of an ordered pair of vectors. -/
def TwoIndep (K : Type*) {W : Type*} [Field K] [AddCommGroup W] [Module K W] (u v : W) : Prop :=
  ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0

theorem twoIndep_of_not_mem_span {u v : W} (hu : u ≠ 0) (hv : v ∉ Submodule.span K ({u} : Set W)) :
    TwoIndep K u v := by
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hu, rfl⟩
  · exfalso
    apply hv
    have hv_eq : v = (-b⁻¹ * a) • u := by
      have h1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right hab
      have h2 : v = b⁻¹ • (b • v) := by rw [inv_smul_smul₀ hb]
      rw [h2, h1, smul_neg, smul_smul, neg_mul, neg_smul]
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))

theorem twoIndep_swap {u v : W} (h : TwoIndep K u v) : TwoIndep K v u := by
  intro a b hab
  rw [add_comm] at hab
  exact (h b a hab).symm

theorem twoIndep_smul_left {u v : W} (h : TwoIndep K u v) {s : K} (hs : s ≠ 0) :
    TwoIndep K (s • u) v := by
  intro a b hab
  rw [smul_smul] at hab
  obtain ⟨ha, hb⟩ := h (a * s) b hab
  exact ⟨(mul_eq_zero.mp ha).resolve_right hs, hb⟩

theorem twoIndep_smul_right {u v : W} (h : TwoIndep K u v) {s : K} (hs : s ≠ 0) :
    TwoIndep K u (s • v) :=
  twoIndep_swap (twoIndep_smul_left (twoIndep_swap h) hs)

theorem twoIndep_linearIndependent {u v : W} (h : TwoIndep K u v) :
    LinearIndependent K (![u, v] : Fin 2 → W) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  obtain ⟨h0, h1⟩ := h (g 0) (g 1) hg
  fin_cases i
  · exact h0
  · exact h1

theorem exists_compl_of_ne_zero [FiniteDimensional K W] {u : W} (hu : u ≠ 0)
    (hdim : Module.finrank K W = 2) :
    ∃ v : W, TwoIndep K u v := by
  have hlt : Module.finrank K (Submodule.span K ({u} : Set W)) < Module.finrank K W := by
    rw [finrank_span_singleton hu, hdim]
    decide
  have hne : Submodule.span K ({u} : Set W) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨v, hv⟩ : ∃ v : W, v ∉ Submodule.span K ({u} : Set W) := by
    by_contra hall
    push Not at hall
    apply hne
    ext w
    simp [hall w]
  exact ⟨v, twoIndep_of_not_mem_span hu hv⟩

theorem twoIndep_span_all [FiniteDimensional K W] {u v : W} (h : TwoIndep K u v)
    (hdim : Module.finrank K W = 2) (w : W) :
    ∃ a b : K, w = a • u + b • v := by
  have hli : LinearIndependent K (![u, v] : Fin 2 → W) := twoIndep_linearIndependent h
  have hfin : Module.finrank K (Submodule.span K (Set.range (![u, v] : Fin 2 → W))) =
      Module.finrank K W := by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have htop : Submodule.span K (Set.range (![u, v] : Fin 2 → W)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin
  have hw : w ∈ Submodule.span K (Set.range (![u, v] : Fin 2 → W)) := by
    rw [htop]
    trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, hc⟩ := hw
  rw [Fin.sum_univ_two] at hc
  exact ⟨c 0, c 1, hc.symm⟩

end LinearAlgebraHelpers

section ElementaryCenter

variable {G : Type*} [Group G] {p : ℕ}

/-- `ZMod p`-module structure on `Additive (center G)` when `center G` has exponent `p`. -/
@[instance_reducible]
def centerZModModule (helem : ∀ z : center G, z ^ p = 1) :
    letI : CommGroup (center G) := centerCommGroup G
    Module (ZMod p) (Additive (center G)) :=
  letI : CommGroup (center G) := centerCommGroup G
  AddCommGroup.zmodModule (n := p) (G := Additive (center G)) fun x => by
    change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
    rw [helem]

/-- Scalar multiplication by `a : ZMod p` on `Additive (G ⧸ center G)` corresponds to
raising to the power `a.val`. -/
theorem quotient_zmod_smul_toMul [Finite G] [hp : Fact p.Prime] (ctx : BranchIContext G p)
    (a : ZMod p) (x : Additive (G ⧸ center G)) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    Additive.toMul (a • x) = (Additive.toMul x) ^ a.val := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  cases p with
  | zero => exact absurd hp.out.ne_zero (by simp)
  | succ m => rfl

/-- Scalar multiplication by `a : ZMod p` on `Additive (center G)` corresponds to
raising to the power `a.val`. -/
theorem center_zmod_smul_toMul [hp : Fact p.Prime] (helem : ∀ z : center G, z ^ p = 1)
    (a : ZMod p) (x : Additive (center G)) :
    letI : CommGroup (center G) := centerCommGroup G
    letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
    Additive.toMul (a • x) = (Additive.toMul x) ^ a.val := by
  let _ : CommGroup (center G) := centerCommGroup G
  let _ : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  cases p with
  | zero => exact absurd hp.out.ne_zero (by simp)
  | succ m => rfl

/-- When `center G` is elementary of order `p^2`, `Additive (center G)` has `ZMod p`-dimension 2. -/
theorem center_finrank [Finite G] [hp : Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1) :
    letI : CommGroup (center G) := centerCommGroup G
    letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
    Module.finrank (ZMod p) (Additive (center G)) = 2 := by
  let _ : CommGroup (center G) := centerCommGroup G
  let _ : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  let _ : Fintype (Additive (center G)) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (Additive (center G)) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card]
    exact ctx.hZ
  have hpow := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive (center G))
  rw [ZMod.card, hcard_eq] at hpow
  exact (Nat.pow_right_injective hp.out.two_le) hpow.symm

/-- When `center G` has exponent `p`, the subgroup `pZ G p` is trivial. -/
theorem pZ_eq_bot (helem : ∀ z : center G, z ^ p = 1) : pZ G p = ⊥ := by
  ext z
  simp only [pZ, MonoidHom.mem_range, Subgroup.mem_bot]
  constructor
  · rintro ⟨w, rfl⟩
    exact helem w
  · rintro rfl
    exact ⟨1, one_pow p⟩

/-- Identification `center G ⧸ pZ G p ≃* center G` when `center G` is elementary. -/
noncomputable def centerModPZEquiv (helem : ∀ z : center G, z ^ p = 1) :
    (center G ⧸ pZ G p) ≃* center G :=
  (QuotientGroup.quotientMulEquivOfEq (pZ_eq_bot helem)).trans
    (QuotientGroup.quotientBot (G := center G))

/-- The `p`-th power homomorphism `G ⧸ center G →* center G` when `center G` has exponent `p`. -/
def qElemMul [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1) :
    (G ⧸ center G) →* center G :=
  QuotientGroup.lift (center G) (powPHom ctx) <| by
    intro g hg
    simp only [MonoidHom.mem_ker]
    exact helem ⟨g, hg⟩

@[simp]
theorem qElemMul_mk [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1) (g : G) :
    qElemMul ctx helem (QuotientGroup.mk g) = ⟨g ^ p, pow_p_mem_center ctx g⟩ := rfl

/-- Compatibility of `qElemMul` with `CentralPower.qMul` via `centerModPZEquiv`. -/
theorem centerModPZEquiv_comp_qMul [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1) (v : G ⧸ center G) :
    centerModPZEquiv helem (qMul ctx v) = qElemMul ctx helem v := by
  induction v using QuotientGroup.induction_on with
  | H g =>
    simp only [centerModPZEquiv, qMul_mk, qElemMul_mk, MulEquiv.trans_apply,
      QuotientGroup.quotientMulEquivOfEq_mk]
    rfl

/-- The `p`-th power map as a `ZMod p`-linear map
`Additive (G ⧸ center G) →ₗ[ZMod p] Additive (center G)`. -/
def qElem [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : CommGroup (center G) := centerCommGroup G
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
    Additive (G ⧸ center G) →ₗ[ZMod p] Additive (center G) :=
  letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  letI : CommGroup (center G) := centerCommGroup G
  letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  (MonoidHom.toAdditive (qElemMul ctx helem)).toZModLinearMap p

theorem qElem_apply [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1) (g : G) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : CommGroup (center G) := centerCommGroup G
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
    qElem ctx helem (Additive.ofMul (QuotientGroup.mk g)) =
      Additive.ofMul ⟨g ^ p, pow_p_mem_center ctx g⟩ := rfl

/-- Build a `BasisLift ctx` from any two elements of `G` whose quotient images are linearly
independent in `Additive (G ⧸ center G)`. -/
noncomputable def basisLiftOfTwoIndep [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (a b : G)
    (hind :
      letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
      letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
      TwoIndep (ZMod p)
        (Additive.ofMul (QuotientGroup.mk a : G ⧸ center G))
        (Additive.ofMul (QuotientGroup.mk b : G ⧸ center G))) :
    BasisLift ctx where
  a := a
  b := b
  span_quotient v := by
    let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    obtain ⟨i, j, hij⟩ :=
      twoIndep_span_all hind (quotient_finrank ctx) (Additive.ofMul v)
    refine ⟨i, j, ?_⟩
    have hto := congrArg Additive.toMul hij
    simpa only [toMul_ofMul, toMul_add, quotient_zmod_smul_toMul ctx] using hto

/-- The additive map `Plane p →+ Additive (center G)` sending `(1, 0) ↦ c` and `(0, 1) ↦ d`. -/
def planeToCenterAdd (helem : ∀ z : center G, z ^ p = 1) (c d : center G) :
    letI : CommGroup (center G) := centerCommGroup G
    Plane p →+ Additive (center G) :=
  letI : CommGroup (center G) := centerCommGroup G
  letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  { toFun := fun v => v.1 • Additive.ofMul c + v.2 • Additive.ofMul d
    map_zero' := by simp
    map_add' := fun u v => by
      simp only [Prod.fst_add, Prod.snd_add, add_smul]
      abel }

/-- The central homomorphism `Multiplicative (Plane p) →* G` sending `(1, 0) ↦ c` and
`(0, 1) ↦ d`. -/
def planeMap (helem : ∀ z : center G, z ^ p = 1) (c d : center G) :
    Multiplicative (Plane p) →* G :=
  letI : CommGroup (center G) := centerCommGroup G
  (center G).subtype.comp (AddMonoidHom.toMultiplicative (planeToCenterAdd helem c d))

theorem planeMap_mem_center (helem : ∀ z : center G, z ^ p = 1) (c d : center G)
    (t : Multiplicative (Plane p)) :
    planeMap helem c d t ∈ center G :=
  (AddMonoidHom.toMultiplicative (planeToCenterAdd helem c d) t).2

theorem planeMap_zero (helem : ∀ z : center G, z ^ p = 1) (c d : center G) :
    planeMap helem c d (ofAdd (0 : Plane p)) = 1 := by
  rw [ofAdd_zero, map_one]

theorem planeMap_fst (helem : ∀ z : center G, z ^ p = 1) (c d : center G) :
    planeMap helem c d (ofAdd ((1 : ZMod p), (0 : ZMod p))) = (c : G) := by
  let _ : CommGroup (center G) := centerCommGroup G
  let _ : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  change ((Additive.toMul
    ((1 : ZMod p) • Additive.ofMul c + (0 : ZMod p) • Additive.ofMul d) : center G) : G) = c
  simp

theorem planeMap_snd (helem : ∀ z : center G, z ^ p = 1) (c d : center G) :
    planeMap helem c d (ofAdd ((0 : ZMod p), (1 : ZMod p))) = (d : G) := by
  let _ : CommGroup (center G) := centerCommGroup G
  let _ : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  change ((Additive.toMul
    ((0 : ZMod p) • Additive.ofMul c + (1 : ZMod p) • Additive.ofMul d) : center G) : G) = d
  simp

theorem planeMap_injective [Fact p.Prime] (helem : ∀ z : center G, z ^ p = 1) (c d : center G)
    (hind :
      letI : CommGroup (center G) := centerCommGroup G
      letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
      TwoIndep (ZMod p) (Additive.ofMul c) (Additive.ofMul d)) :
    Function.Injective (planeMap helem c d) := by
  let _ : CommGroup (center G) := centerCommGroup G
  let _ : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  rw [injective_iff_map_eq_one]
  intro t ht
  have ht' : (Additive.toMul (planeToCenterAdd helem c d t.toAdd) : center G) = 1 :=
    Subtype.ext ht
  have hzero : t.toAdd.1 • Additive.ofMul c + t.toAdd.2 • Additive.ofMul d = 0 := by
    apply Additive.toMul.injective
    simpa [planeToCenterAdd] using ht'
  obtain ⟨h1, h2⟩ := hind t.toAdd.1 t.toAdd.2 hzero
  have hprod : t.toAdd = (0 : Plane p) := Prod.ext h1 h2
  exact Multiplicative.toAdd.injective (hprod.trans toAdd_one.symm)

/-- Apply `CentralModels.Row.recognizeTuple` to an elementary row `elementary p A B` using a
linearly independent central pair `(c, d)` and normalized generators `(a', b')`. -/
theorem recognize_elementary [Finite G] [hp : Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1) (A B : Plane p)
    (c d : center G)
    (hind :
      letI : CommGroup (center G) := centerCommGroup G
      letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
      TwoIndep (ZMod p) (Additive.ofMul c) (Additive.ofMul d))
    (a' b' : G)
    (ha : a' ^ p = planeMap helem c d (ofAdd A))
    (hb : b' ^ p = planeMap helem c d (ofAdd B))
    (hab : ⁅a', b'⁆ = (c : G)) :
    Nonempty (G ≃* (elementary p A B).G) := by
  have hab' : a' * b' * a'⁻¹ * b'⁻¹ = planeMap helem c d (ofAdd (elementary p A B).c) := by
    change ⁅a', b'⁆ = planeMap helem c d (ofAdd ((1 : ZMod p), (0 : ZMod p)))
    rw [planeMap_fst helem c d, hab]
  have hz : Nat.card (Plane p) = p ^ 2 := by
    rw [Nat.card_prod, Nat.card_zmod, sq]
  obtain ⟨e, _⟩ := (elementary p A B).recognizeTuple hp.out.one_lt hz
    (planeMap helem c d) a' b'
    (planeMap_mem_center helem c d)
    ha hb hab'
    (planeMap_injective helem c d hind)
    ctx.hG
  exact ⟨e.symm⟩

/-- Rank-0 case: `qElem` has rank 0 (`∀ g, g^p = 1`), yielding `G ≃* IModel p .E0`. -/
theorem classify_rank_zero [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1)
    (hrank :
      letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
      letI : CommGroup (center G) := centerCommGroup G
      letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
      letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
      Module.finrank (ZMod p) (LinearMap.range (qElem ctx helem)) = 0) :
    Nonempty (G ≃* IModel p .E0) := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : CommGroup (center G) := centerCommGroup G
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let _ : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  have hrange_bot : LinearMap.range (qElem ctx helem) = ⊥ :=
    Submodule.finrank_eq_zero.mp hrank
  have hpow_one : ∀ g : G, g ^ p = 1 := by
    intro g
    have hmem : qElem ctx helem (Additive.ofMul (QuotientGroup.mk g)) ∈
        LinearMap.range (qElem ctx helem) := LinearMap.mem_range_self _ _
    rw [hrange_bot, Submodule.mem_bot, qElem_apply] at hmem
    exact congrArg Subtype.val (Additive.ofMul.injective hmem)
  obtain ⟨L⟩ := exists_basisLift ctx
  let c : center G := ⟨⁅L.a, L.b⁆, L.commutator_mem_center⟩
  have hc_ne : Additive.ofMul c ≠ (0 : Additive (center G)) := by
    intro h0
    exact L.commutator_ne_one (congrArg Subtype.val (Additive.ofMul.injective h0))
  obtain ⟨dv, hcd⟩ := exists_compl_of_ne_zero hc_ne (center_finrank ctx helem)
  let d : center G := Additive.toMul dv
  have hcd' : TwoIndep (ZMod p) (Additive.ofMul c) (Additive.ofMul d) := by
    simpa [d] using hcd
  exact recognize_elementary ctx helem 0 0 c d hcd' L.a L.b
    ((hpow_one L.a).trans (planeMap_zero helem c d).symm)
    ((hpow_one L.b).trans (planeMap_zero helem c d).symm)
    rfl

/-- Rank-1 case: `qElem` has rank 1, splitting by whether its image coincides with the derived
line `L` into `IModel p .EL` or `IModel p .ET`. -/
theorem classify_rank_one [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1)
    (hrank :
      letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
      letI : CommGroup (center G) := centerCommGroup G
      letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
      letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
      Module.finrank (ZMod p) (LinearMap.range (qElem ctx helem)) = 1) :
    Nonempty (G ≃* IModel p .EL) ∨ Nonempty (G ≃* IModel p .ET) := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : CommGroup (center G) := centerCommGroup G
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let _ : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  have hker_rank : Module.finrank (ZMod p) (LinearMap.ker (qElem ctx helem)) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (qElem ctx helem)
    rw [hrank, quotient_finrank ctx] at hrn
    omega
  -- Choose nonzero `vb ∈ ker qElem`
  have hker_ne_bot : LinearMap.ker (qElem ctx helem) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_rank
    omega
  obtain ⟨vb, hvb_ker, hvb_ne⟩ : ∃ vb : Additive (G ⧸ center G),
      vb ∈ LinearMap.ker (qElem ctx helem) ∧ vb ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hker_ne_bot
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨hall x, fun h => by rw [h]; exact Submodule.zero_mem _⟩
  -- Choose `va ∉ ker qElem`
  have hker_ne_top : LinearMap.ker (qElem ctx helem) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, quotient_finrank ctx] at hker_rank
    omega
  obtain ⟨va, hva_not_ker⟩ : ∃ va : Additive (G ⧸ center G),
      va ∉ LinearMap.ker (qElem ctx helem) := by
    by_contra hall
    push Not at hall
    apply hker_ne_top
    ext x
    simp [hall x]
  -- `va` and `vb` are linearly independent in `V`
  have hv_ind : TwoIndep (ZMod p) va vb := by
    intro α β hαβ
    have hq := congrArg (qElem ctx helem) hαβ
    simp only [map_add, map_smul, map_zero, LinearMap.mem_ker.mp hvb_ker, smul_zero, add_zero,
      smul_eq_zero] at hq
    have hα : α = 0 := hq.resolve_right (by simpa [LinearMap.mem_ker] using hva_not_ker)
    subst hα
    simp only [zero_smul, zero_add, smul_eq_zero] at hαβ
    exact ⟨rfl, hαβ.resolve_right hvb_ne⟩
  -- Lift `va, vb` to `a, b : G`
  obtain ⟨a, ha_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul va)
  obtain ⟨b, hb_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul vb)
  have hva_eq : Additive.ofMul (QuotientGroup.mk a : G ⧸ center G) = va := by
    rw [ha_mk]; rfl
  have hvb_eq : Additive.ofMul (QuotientGroup.mk b : G ⧸ center G) = vb := by
    rw [hb_mk]; rfl
  have hab_ind : TwoIndep (ZMod p)
      (Additive.ofMul (QuotientGroup.mk a : G ⧸ center G))
      (Additive.ofMul (QuotientGroup.mk b : G ⧸ center G)) := by
    rwa [hva_eq, hvb_eq]
  let L : BasisLift ctx := basisLiftOfTwoIndep ctx a b hab_ind
  let c₀ : center G := ⟨⁅a, b⁆, L.commutator_mem_center⟩
  have hc₀_ne : Additive.ofMul c₀ ≠ (0 : Additive (center G)) := by
    intro h0
    exact L.commutator_ne_one (congrArg Subtype.val (Additive.ofMul.injective h0))
  -- Power equations for `a` and `b`
  have hb_pow : b ^ p = 1 := by
    have hq : qElem ctx helem (Additive.ofMul (QuotientGroup.mk b)) = 0 := by
      rw [hvb_eq]
      exact LinearMap.mem_ker.mp hvb_ker
    rw [qElem_apply] at hq
    exact congrArg Subtype.val (Additive.ofMul.injective hq)
  let za : center G := ⟨a ^ p, pow_p_mem_center ctx a⟩
  have hza_ne : Additive.ofMul za ≠ (0 : Additive (center G)) := by
    intro h0
    apply hva_not_ker
    rw [LinearMap.mem_ker, ← hva_eq, qElem_apply]
    exact h0
  -- Split on whether `za` lies in the derived line `L = span {c₀}`
  by_cases hmem : Additive.ofMul za ∈ Submodule.span (ZMod p) ({Additive.ofMul c₀} : Set _)
  · -- Case EL: image equals derived line L
    left
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨s, hs⟩ := hmem
    have hs_eq : (a ^ p : G) = ⁅a, b⁆ ^ s.val := by
      have hto := congrArg Additive.toMul hs
      rw [center_zmod_smul_toMul helem] at hto
      have hval := congrArg Subtype.val hto
      simpa [c₀, za] using hval.symm
    let b' : G := b ^ s.val
    have hab' : ⁅a, b'⁆ = (za : G) := by
      change ⁅a, b ^ s.val⁆ = a ^ p
      rw [commutatorElement_pow_right (commutatorElement_mem_center ctx), ← hs_eq]
    have hb'_pow : b' ^ p = 1 := by
      change (b ^ s.val) ^ p = 1
      rw [pow_right_comm, hb_pow, one_pow]
    obtain ⟨dv, hcd⟩ := exists_compl_of_ne_zero hza_ne (center_finrank ctx helem)
    let d : center G := Additive.toMul dv
    have hcd' : TwoIndep (ZMod p) (Additive.ofMul za) (Additive.ofMul d) := by
      simpa [d] using hcd
    exact recognize_elementary ctx helem (1, 0) 0 za d hcd' a b'
      (by rw [planeMap_fst helem za d])
      (hb'_pow.trans (planeMap_zero helem za d).symm)
      hab'
  · -- Case ET: image is transverse to derived line L
    right
    have hcd : TwoIndep (ZMod p) (Additive.ofMul c₀) (Additive.ofMul za) :=
      twoIndep_of_not_mem_span hc₀_ne hmem
    exact recognize_elementary ctx helem (0, 1) 0 c₀ za hcd a b
      (by rw [planeMap_snd helem c₀ za])
      (hb_pow.trans (planeMap_zero helem c₀ za).symm)
      rfl

/-- Rank-2 case: `qElem` has rank 2 (bijective), yielding `G ≃* IModel p .E2`. -/
theorem classify_rank_two [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1)
    (hrank :
      letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
      letI : CommGroup (center G) := centerCommGroup G
      letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
      letI : Module (ZMod p) (Additive (center G)) := centerZModModule helem
      Module.finrank (ZMod p) (LinearMap.range (qElem ctx helem)) = 2) :
    Nonempty (G ≃* IModel p .E2) := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : CommGroup (center G) := centerCommGroup G
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let _ : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  -- `qElem` is both surjective and injective
  have hrange_top : LinearMap.range (qElem ctx helem) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrank.trans (center_finrank ctx helem).symm)
  have hker_bot : LinearMap.ker (qElem ctx helem) = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (qElem ctx helem)
    rw [hrank, quotient_finrank ctx] at hrn
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hq_inj : Function.Injective (qElem ctx helem) :=
    LinearMap.ker_eq_bot.mp hker_bot
  -- Pick a nonzero commutator `c₀` spanning the derived line `L`
  obtain ⟨L₀⟩ := exists_basisLift ctx
  let c₀ : center G := ⟨⁅L₀.a, L₀.b⁆, L₀.commutator_mem_center⟩
  have hc₀_ne : Additive.ofMul c₀ ≠ (0 : Additive (center G)) := by
    intro h0
    exact L₀.commutator_ne_one (congrArg Subtype.val (Additive.ofMul.injective h0))
  -- Choose `vb ∈ V` with `qElem vb = c₀`
  have hc₀_mem : Additive.ofMul c₀ ∈ LinearMap.range (qElem ctx helem) := by
    rw [hrange_top]; trivial
  obtain ⟨vb, hqvb⟩ := hc₀_mem
  have hvb_ne : vb ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hqvb
    exact hc₀_ne hqvb.symm
  -- Choose `va ∈ V` linearly independent from `vb`
  obtain ⟨va, hvba_ind⟩ := exists_compl_of_ne_zero hvb_ne (quotient_finrank ctx)
  have hvab_ind : TwoIndep (ZMod p) va vb := twoIndep_swap hvba_ind
  -- Lift `va, vb` to `a, b : G`
  obtain ⟨a, ha_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul va)
  obtain ⟨b, hb_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul vb)
  have hva_eq : Additive.ofMul (QuotientGroup.mk a : G ⧸ center G) = va := by
    rw [ha_mk]; rfl
  have hvb_eq : Additive.ofMul (QuotientGroup.mk b : G ⧸ center G) = vb := by
    rw [hb_mk]; rfl
  have hab_ind : TwoIndep (ZMod p)
      (Additive.ofMul (QuotientGroup.mk a : G ⧸ center G))
      (Additive.ofMul (QuotientGroup.mk b : G ⧸ center G)) := by
    rwa [hva_eq, hvb_eq]
  let L : BasisLift ctx := basisLiftOfTwoIndep ctx a b hab_ind
  -- Since `⁅a, b⁆` generates `commutator G = zpowers ⁅L₀.a, L₀.b⁆`, write `c₀ = ⁅a, b⁆ ^ s.val`
  have hc₀_in_zpow : (c₀ : G) ∈ Subgroup.zpowers ⁅a, b⁆ := by
    change (c₀ : G) ∈ Subgroup.zpowers ⁅L.a, L.b⁆
    rw [← L.commutator_eq_zpowers]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top L₀.a) (Subgroup.mem_top L₀.b)
  obtain ⟨k, hk⟩ := hc₀_in_zpow
  let s : ZMod p := (k : ZMod p)
  have hs_eq : (c₀ : G) = ⁅a, b⁆ ^ s.val := by
    rw [pow_zmod_val_eq_zpow (commutatorElement_pow_p_eq_one ctx a b) k]
    exact hk.symm
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, ZMod.val_zero, pow_zero] at hs_eq
    exact L₀.commutator_ne_one hs_eq
  -- Rescale `a' = a ^ s.val` so that `⁅a', b⁆ = c₀ = b^p`, and set `d = a'^p`
  let a' : G := a ^ s.val
  have hab' : ⁅a', b⁆ = (c₀ : G) := by
    change ⁅a ^ s.val, b⁆ = (c₀ : G)
    rw [commutatorElement_pow_left (commutatorElement_mem_center ctx), ← hs_eq]
  have hb_pow : b ^ p = (c₀ : G) := by
    have hq : qElem ctx helem (Additive.ofMul (QuotientGroup.mk b)) = Additive.ofMul c₀ := by
      rw [hvb_eq, hqvb]
    rw [qElem_apply] at hq
    exact congrArg Subtype.val (Additive.ofMul.injective hq)
  let d : center G := ⟨a' ^ p, pow_p_mem_center ctx a'⟩
  -- `c₀ = qElem vb` and `d = qElem (s • va)` are linearly independent since `qElem` is injective
  have hqd : qElem ctx helem (s • va) = Additive.ofMul d := by
    have hmk : Additive.ofMul (QuotientGroup.mk a' : G ⧸ center G) = s • va := by
      apply Additive.toMul.injective
      rw [quotient_zmod_smul_toMul ctx, ← hva_eq, toMul_ofMul, toMul_ofMul, ← QuotientGroup.mk_pow]
    rw [← hmk, qElem_apply]
  have hcd_ind : TwoIndep (ZMod p) (Additive.ofMul c₀) (Additive.ofMul d) := by
    have hv_scaled : TwoIndep (ZMod p) vb (s • va) :=
      twoIndep_smul_right hvba_ind hs_ne
    intro α β hαβ
    rw [← hqvb, ← hqd, ← map_smul, ← map_smul, ← map_add] at hαβ
    have hzero : α • vb + β • (s • va) = 0 := hq_inj (hαβ.trans (map_zero _).symm)
    exact hv_scaled α β hzero
  exact recognize_elementary ctx helem (0, 1) (1, 0) c₀ d hcd_ind a' b
    (by rw [planeMap_snd helem c₀ d])
    (by rw [planeMap_fst helem c₀ d]; exact hb_pow)
    hab'

/-- Main G5 classification theorem: every arbitrary finite group `G` satisfying
`BranchIContext G p` with elementary center (`∀ z : center G, z ^ p = 1`) is isomorphic
to one of `IModel p .E0`, `IModel p .EL`, `IModel p .ET`, or `IModel p .E2`. -/
theorem central_elementary_classification [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1) :
    Nonempty (G ≃* IModel p .E0) ∨
    Nonempty (G ≃* IModel p .EL) ∨
    Nonempty (G ≃* IModel p .ET) ∨
    Nonempty (G ≃* IModel p .E2) := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : CommGroup (center G) := centerCommGroup G
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let _ : Module (ZMod p) (Additive (center G)) := centerZModModule helem
  have hle : Module.finrank (ZMod p) (LinearMap.range (qElem ctx helem)) ≤ 2 := by
    calc
      Module.finrank (ZMod p) (LinearMap.range (qElem ctx helem))
          ≤ Module.finrank (ZMod p) (Additive (center G)) := Submodule.finrank_le _
      _ = 2 := center_finrank ctx helem
  interval_cases h : Module.finrank (ZMod p) (LinearMap.range (qElem ctx helem))
  · exact Or.inl (classify_rank_zero ctx helem h)
  · rcases classify_rank_one ctx helem h with hEL | hET
    · exact Or.inr (Or.inl hEL)
    · exact Or.inr (Or.inr (Or.inl hET))
  · exact Or.inr (Or.inr (Or.inr (classify_rank_two ctx helem h)))

/-- Tagged existential form of `central_elementary_classification`. -/
theorem exists_elementary_model [Finite G] [Fact p.Prime] (ctx : BranchIContext G p)
    (helem : ∀ z : center G, z ^ p = 1) :
    ∃ i : CentralModels.I,
      (i = .E0 ∨ i = .EL ∨ i = .ET ∨ i = .E2) ∧
      Nonempty (G ≃* IModel p i) := by
  rcases central_elementary_classification ctx helem with hE0 | hEL | hET | hE2
  · exact ⟨.E0, Or.inl rfl, hE0⟩
  · exact ⟨.EL, Or.inr (Or.inl rfl), hEL⟩
  · exact ⟨.ET, Or.inr (Or.inr (Or.inl rfl)), hET⟩
  · exact ⟨.E2, Or.inr (Or.inr (Or.inr rfl)), hE2⟩

end ElementaryCenter

end Kourovka.A5.CentralElementaryClass