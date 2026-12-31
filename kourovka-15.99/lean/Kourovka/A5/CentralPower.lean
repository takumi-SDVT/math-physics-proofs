import Kourovka.A5.CenterSplit
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A14 / Branch I: Central Power Map and Alternating Commutator Invariant

For a finite noncommutative group `G` of order `p^4` with prime `p > 3` and center `Z = center G`
of order `p^2`, this module consumes `Kourovka1599.A5.CenterSplit.center_quotient_plane_data`
and develops the intrinsic Branch I invariants:

* nilpotency class 2 (`commutator G ≤ center G`) and class-2 commutator calculus;
* the `\binom{p}{2}` power formula `(x * y)^n = x^n * y^n * ⁅y, x⁆^(n.choose 2)` and
  `(x * y)^p = x^p * y^p` for odd prime `p`;
* the `p`-th power map `q : G/Z → Z/pZ`, both as a multiplicative quotient homomorphism `qMul`
  and as a `ZMod p`-linear map `qLinear`;
* the 2-dimensional `ZMod p`-vector space structure on `Additive (G ⧸ center G)` and basis lifts
  `a, b : G`;
* `c = ⁅a, b⁆ ∈ center G`, `c ≠ 1`, `c^p = 1`, `orderOf c = p`, `commutator G = zpowers c`,
  and `Nat.card (commutator G) = p`;
* the alternating `ZMod p`-bilinear commutator form `commBilin` on `Additive (G ⧸ center G)`
  and the determinant transformation law `⁅a', b'⁆ = ⁅a, b⁆ ^ (Matrix.det M).val` under basis
  changes including arbitrary central shifts.
-/

namespace Kourovka1599.A5.CentralPower

open Subgroup QuotientGroup
open scoped commutatorElement

section Context

/-- Bundled Branch I hypotheses: finite noncommutative group `G` of order `p^4` with prime `p > 3`
and center of order `p^2`. -/
structure BranchIContext (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] : Prop where
  hp3 : 3 < p
  hG : Nat.card G = p ^ 4
  hZ : Nat.card (center G) = p ^ 2
  hn : ¬ IsMulCommutative G

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- Unpack `center_quotient_plane_data` from `BranchIContext`. -/
theorem plane_data (ctx : BranchIContext G p) :
    Nat.card (G ⧸ center G) = p ^ 2 ∧
      IsMulCommutative (G ⧸ center G) ∧
      ∀ g : G ⧸ center G, g ^ p = 1 :=
  Kourovka1599.A5.CenterSplit.center_quotient_plane_data ctx.hG ctx.hZ ctx.hn

theorem quotient_card (ctx : BranchIContext G p) : Nat.card (G ⧸ center G) = p ^ 2 :=
  (plane_data ctx).1

theorem quotient_isMulCommutative (ctx : BranchIContext G p) :
    IsMulCommutative (G ⧸ center G) :=
  (plane_data ctx).2.1

theorem quotient_pow_p_eq_one (ctx : BranchIContext G p) (g : G ⧸ center G) : g ^ p = 1 :=
  (plane_data ctx).2.2 g

theorem prime_ne_two (ctx : BranchIContext G p) : p ≠ 2 := by
  have := ctx.hp3
  omega

theorem prime_odd (ctx : BranchIContext G p) : Odd p :=
  hp.out.odd_of_ne_two (prime_ne_two ctx)

/-- Every `p`-th power in `G` lies in `center G`. -/
theorem pow_p_mem_center (ctx : BranchIContext G p) (g : G) : g ^ p ∈ center G := by
  have hq : (QuotientGroup.mk g : G ⧸ center G) ^ p = 1 := quotient_pow_p_eq_one ctx _
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
  exact hq

end Context

section ClassTwo

variable {G : Type*} [Group G]

/-- Every commutator in `G` lies in `center G` (nilpotency class `≤ 2`). -/
theorem commutatorElement_mem_center_of_comm_quotient
    (hcomm : IsMulCommutative (G ⧸ center G)) (x y : G) :
    ⁅x, y⁆ ∈ center G := by
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) = 1
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  have hxy : (QuotientGroup.mk x : G ⧸ center G) * QuotientGroup.mk y =
      QuotientGroup.mk y * QuotientGroup.mk x :=
    hcomm.is_comm.comm _ _
  rw [hxy]
  group

theorem commutatorElement_mem_center [Finite G] {p : ℕ} [Fact p.Prime]
    (ctx : BranchIContext G p) (x y : G) :
    ⁅x, y⁆ ∈ center G :=
  commutatorElement_mem_center_of_comm_quotient (quotient_isMulCommutative ctx) x y

/-- The derived subgroup `[G, G]` is contained in `center G`. -/
theorem commutator_le_center_of_comm_quotient
    (hcomm : IsMulCommutative (G ⧸ center G)) :
    commutator G ≤ center G := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  exact commutatorElement_mem_center_of_comm_quotient hcomm x y

theorem commutator_le_center [Finite G] {p : ℕ} [Fact p.Prime]
    (ctx : BranchIContext G p) :
    commutator G ≤ center G :=
  commutator_le_center_of_comm_quotient (quotient_isMulCommutative ctx)

/-- Helper: if `z ∈ center G`, then `z` commutes with every element of `G`. -/
private theorem mul_center_comm {z : G} (hz : z ∈ center G) (g : G) : g * z = z * g :=
  (Subgroup.mem_center_iff.mp hz) g

/-- Reordering identity `y * x = ⁅y, x⁆ * x * y`. -/
theorem mul_eq_commutator_mul (x y : G) : y * x = ⁅y, x⁆ * x * y := by
  rw [commutatorElement_def]
  group

/-- Left multiplicativity of commutator in class 2. -/
theorem commutatorElement_mul_left
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y w : G) :
    ⁅x * y, w⁆ = ⁅x, w⁆ * ⁅y, w⁆ := by
  have hyw : ⁅y, w⁆ ∈ center G := hc y w
  have h1 : x * ⁅y, w⁆ = ⁅y, w⁆ * x := mul_center_comm hyw x
  have h2 : x * y * w * y⁻¹ * x⁻¹ * w⁻¹ = x * (y * w * y⁻¹ * w⁻¹) * (w * x⁻¹ * w⁻¹) := by
    group
  calc
    ⁅x * y, w⁆ = x * y * w * y⁻¹ * x⁻¹ * w⁻¹ := by rw [commutatorElement_def]; group
    _ = x * ⁅y, w⁆ * (w * x⁻¹ * w⁻¹) := by rw [h2, commutatorElement_def]
    _ = ⁅y, w⁆ * x * (w * x⁻¹ * w⁻¹) := by rw [h1]
    _ = ⁅y, w⁆ * ⁅x, w⁆ := by rw [commutatorElement_def]; group
    _ = ⁅x, w⁆ * ⁅y, w⁆ := (mul_center_comm hyw ⁅x, w⁆).symm

/-- Right multiplicativity of commutator in class 2. -/
theorem commutatorElement_mul_right
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y w : G) :
    ⁅x, y * w⁆ = ⁅x, y⁆ * ⁅x, w⁆ := by
  have hxw : ⁅x, w⁆ ∈ center G := hc x w
  have h2 : x * (y * w) * x⁻¹ * (y * w)⁻¹ =
      (x * y * x⁻¹) * (x * w * x⁻¹ * w⁻¹) * y⁻¹ := by group
  calc
    ⁅x, y * w⁆ = (x * y * x⁻¹) * ⁅x, w⁆ * y⁻¹ := by
      rw [commutatorElement_def, h2, commutatorElement_def]
    _ = (x * y * x⁻¹) * (⁅x, w⁆ * y⁻¹) := by rw [mul_assoc]
    _ = (x * y * x⁻¹) * (y⁻¹ * ⁅x, w⁆) := by
      rw [(mul_center_comm hxw y⁻¹).symm]
    _ = ⁅x, y⁆ * ⁅x, w⁆ := by rw [commutatorElement_def]; group

theorem commutatorElement_self_eq_one (x : G) : ⁅x, x⁆ = 1 := by
  rw [commutatorElement_def]; group

theorem commutatorElement_inv_eq_swap (x y : G) : ⁅x, y⁆⁻¹ = ⁅y, x⁆ := by
  rw [commutatorElement_def, commutatorElement_def]; group

theorem commutatorElement_eq_one_of_mem_center_left {z : G} (hz : z ∈ center G) (y : G) :
    ⁅z, y⁆ = 1 := by
  rw [commutatorElement_def]
  have hzy : y * z = z * y := mul_center_comm hz y
  rw [← hzy]; group

theorem commutatorElement_eq_one_of_mem_center_right (x : G) {z : G} (hz : z ∈ center G) :
    ⁅x, z⁆ = 1 := by
  rw [commutatorElement_def]
  have hxz : x * z = z * x := mul_center_comm hz x
  rw [hxz]; group

theorem commutatorElement_mul_center_left
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) {z : G} (hz : z ∈ center G) :
    ⁅x * z, y⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_left hc, commutatorElement_eq_one_of_mem_center_left hz, mul_one]

theorem commutatorElement_mul_center_right
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) {z : G} (hz : z ∈ center G) :
    ⁅x, y * z⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_right hc, commutatorElement_eq_one_of_mem_center_right _ hz, mul_one]

theorem commutatorElement_mul_center
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G)
    {z₁ z₂ : G} (hz₁ : z₁ ∈ center G) (hz₂ : z₂ ∈ center G) :
    ⁅x * z₁, y * z₂⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_center_left hc _ _ hz₁,
    commutatorElement_mul_center_right hc _ _ hz₂]

theorem commutatorElement_pow_left
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) (n : ℕ) :
    ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
  induction n with
  | zero => simp [commutatorElement_def]
  | succ n ih =>
    rw [pow_succ, commutatorElement_mul_left hc, ih, pow_succ]

theorem commutatorElement_pow_right
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) (n : ℕ) :
    ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
  induction n with
  | zero => simp [commutatorElement_def]
  | succ n ih =>
    rw [pow_succ, commutatorElement_mul_right hc, ih, pow_succ]

theorem commutatorElement_inv_left
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) :
    ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← commutatorElement_mul_left hc, inv_mul_cancel, commutatorElement_def]
  simp

theorem commutatorElement_inv_right
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) :
    ⁅x, y⁻¹⁆ = ⁅x, y⁆⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← commutatorElement_mul_right hc, inv_mul_cancel, commutatorElement_def]
  simp

theorem commutatorElement_zpow_left
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) (n : ℤ) :
    ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
  cases n with
  | ofNat m => simpa using commutatorElement_pow_left hc x y m
  | negSucc m =>
    simp only [zpow_negSucc]
    rw [commutatorElement_inv_left hc, commutatorElement_pow_left hc]

theorem commutatorElement_zpow_right
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) (n : ℤ) :
    ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
  cases n with
  | ofNat m => simpa using commutatorElement_pow_right hc x y m
  | negSucc m =>
    simp only [zpow_negSucc]
    rw [commutatorElement_inv_right hc, commutatorElement_pow_right hc]

/-- Commuting `y^n` past `x` in class 2: `y^n * x = ⁅y, x⁆^n * x * y^n`. -/
theorem pow_mul_commutator (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) (n : ℕ) :
    y ^ n * x = ⁅y, x⁆ ^ n * x * y ^ n := by
  rw [← commutatorElement_pow_left hc, mul_eq_commutator_mul]

/-- The class-2 `\binom{n}{2}` power formula: `(x * y)^n = x^n * y^n * ⁅y, x⁆^(n.choose 2)`. -/
theorem mul_pow_eq_mul_commutator_choose
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ (n.choose 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcyx : ⁅y, x⁆ ∈ center G := hc y x
    have hpow_c : ⁅y, x⁆ ^ (n.choose 2) ∈ center G := Subgroup.pow_mem _ hcyx _
    have hpow_n : ⁅y, x⁆ ^ n ∈ center G := Subgroup.pow_mem _ hcyx _
    calc
      (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := by rw [pow_succ]
      _ = x ^ n * y ^ n * ⁅y, x⁆ ^ (n.choose 2) * (x * y) := by rw [ih]
      _ = x ^ n * y ^ n * (x * y) * ⁅y, x⁆ ^ (n.choose 2) := by
        rw [mul_assoc, (mul_center_comm hpow_c (x * y)).symm, ← mul_assoc]
      _ = x ^ n * (y ^ n * x) * y * ⁅y, x⁆ ^ (n.choose 2) := by group
      _ = x ^ n * (⁅y, x⁆ ^ n * x * y ^ n) * y * ⁅y, x⁆ ^ (n.choose 2) := by
        rw [pow_mul_commutator hc x y n]
      _ = (x ^ n * ⁅y, x⁆ ^ n) * x * y ^ n * y * ⁅y, x⁆ ^ (n.choose 2) := by group
      _ = (⁅y, x⁆ ^ n * x ^ n) * x * y ^ n * y * ⁅y, x⁆ ^ (n.choose 2) := by
        rw [mul_center_comm hpow_n (x ^ n)]
      _ = ⁅y, x⁆ ^ n * (x ^ (n + 1) * y ^ (n + 1)) * ⁅y, x⁆ ^ (n.choose 2) := by
        rw [pow_succ, pow_succ]; group
      _ = (x ^ (n + 1) * y ^ (n + 1)) * ⁅y, x⁆ ^ n * ⁅y, x⁆ ^ (n.choose 2) := by
        rw [← mul_center_comm hpow_n (x ^ (n + 1) * y ^ (n + 1))]
      _ = x ^ (n + 1) * y ^ (n + 1) * ⁅y, x⁆ ^ (n + n.choose 2) := by
        rw [mul_assoc, ← pow_add]
      _ = x ^ (n + 1) * y ^ (n + 1) * ⁅y, x⁆ ^ ((n + 1).choose 2) := by
        congr 2
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Variant with `⁅x, y⁆` in the negative exponent:
`(x * y)^n = x^n * y^n * ⁅x, y⁆ ^ (-(n.choose 2 : ℤ))`. -/
theorem mul_pow_eq_mul_commutator_choose_zpow
    (hc : ∀ a b : G, ⁅a, b⁆ ∈ center G) (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅x, y⁆ ^ (-(n.choose 2 : ℤ)) := by
  rw [mul_pow_eq_mul_commutator_choose hc, ← commutatorElement_inv_eq_swap, zpow_neg, zpow_natCast,
    inv_pow]

end ClassTwo

section CenterPZ

variable {G : Type*} [Group G] {p : ℕ}

/-- `CommGroup` structure on `center G`. -/
@[instance_reducible]
def centerCommGroup (G : Type*) [Group G] : CommGroup (center G) :=
  { (inferInstance : Group (center G)) with
    mul_comm := fun a b => by
      ext
      exact mul_center_comm b.2 a.1 }

/-- The `p`-th power endomorphism of `center G`. -/
def centerPowPHom (G : Type*) [Group G] (p : ℕ) : center G →* center G where
  toFun z := z ^ p
  map_one' := one_pow p
  map_mul' a b := by
    let _ : CommGroup (center G) := centerCommGroup G
    exact mul_pow a b p

/-- The subgroup `pZ` of `p`-th powers inside `center G`. -/
def pZ (G : Type*) [Group G] (p : ℕ) : Subgroup (center G) :=
  (centerPowPHom G p).range

theorem pow_p_mem_pZ (z : center G) : z ^ p ∈ pZ G p :=
  ⟨z, rfl⟩

/-- `pZ G p` is normal in `center G` (since `center G` is abelian). -/
instance pZ_normal : (pZ G p).Normal := by
  let _ : CommGroup (center G) := centerCommGroup G
  infer_instance

/-- Every element of `center G ⧸ pZ G p` has `p`-th power `1`. -/
theorem quotient_pZ_pow_p_eq_one (u : center G ⧸ pZ G p) : u ^ p = 1 := by
  induction u using QuotientGroup.induction_on with
  | H z =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact pow_p_mem_pZ z

/-- `CommGroup` structure on `center G ⧸ pZ G p`. -/
@[instance_reducible]
def centerModPZCommGroup (G : Type*) [Group G] (p : ℕ) : CommGroup (center G ⧸ pZ G p) :=
  { (inferInstance : Group (center G ⧸ pZ G p)) with
    mul_comm := fun u v => by
      induction u using QuotientGroup.induction_on with | H a =>
      induction v using QuotientGroup.induction_on with | H b =>
      change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
      congr 1
      ext
      exact mul_center_comm b.2 a.1 }

/-- `ZMod p`-module structure on `Additive (center G ⧸ pZ G p)`. -/
@[instance_reducible]
def centerModPZModModule (G : Type*) [Group G] (p : ℕ) :
    letI : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
    Module (ZMod p) (Additive (center G ⧸ pZ G p)) :=
  letI : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
  AddCommGroup.zmodModule (n := p) (G := Additive (center G ⧸ pZ G p)) fun x => by
    change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
    rw [quotient_pZ_pow_p_eq_one]

end CenterPZ

section PowerMap

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- Every commutator in Branch I is killed by `p`. -/
theorem commutatorElement_pow_p_eq_one (ctx : BranchIContext G p) (x y : G) :
    ⁅x, y⁆ ^ p = 1 := by
  rw [← commutatorElement_pow_left (commutatorElement_mem_center ctx)]
  exact commutatorElement_eq_one_of_mem_center_left (pow_p_mem_center ctx x) y

/-- For an odd prime `p`, `p ∣ p.choose 2`. -/
theorem prime_dvd_choose_two (ctx : BranchIContext G p) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right]
  obtain ⟨k, hk⟩ := prime_odd ctx
  have hsub : p - 1 = 2 * k := by omega
  rw [hsub, ← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  exact dvd_mul_right p k

/-- In Branch I (odd prime `p > 3`), the `\binom{p}{2}` correction vanishes, so `g ↦ g^p` is
multiplicative on `G`. -/
theorem mul_pow_p (ctx : BranchIContext G p) (x y : G) :
    (x * y) ^ p = x ^ p * y ^ p := by
  rw [mul_pow_eq_mul_commutator_choose (commutatorElement_mem_center ctx) x y p]
  obtain ⟨m, hm⟩ := prime_dvd_choose_two ctx
  rw [hm, pow_mul, commutatorElement_pow_p_eq_one ctx y x, one_pow, mul_one]

/-- Central shifts modify `g^p` by a `p`-th power in `center G`. -/
theorem center_shift_pow_p (ctx : BranchIContext G p) (g : G) {z : G} (_hz : z ∈ center G) :
    (g * z) ^ p = g ^ p * z ^ p :=
  mul_pow_p ctx g z

/-- The `p`-th power homomorphism `G →* center G`. -/
def powPHom (ctx : BranchIContext G p) : G →* center G where
  toFun g := ⟨g ^ p, pow_p_mem_center ctx g⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; exact mul_pow_p ctx x y

@[simp]
theorem coe_powPHom (ctx : BranchIContext G p) (g : G) :
    ((powPHom ctx g : center G) : G) = g ^ p := rfl

/-- The intrinsic power map `q : G/Z →* Z/pZ` as a multiplicative group homomorphism. -/
def qMul (ctx : BranchIContext G p) : (G ⧸ center G) →* (center G ⧸ pZ G p) :=
  QuotientGroup.lift (center G) ((QuotientGroup.mk' (pZ G p)).comp (powPHom ctx)) <| by
    intro g hg
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact ⟨⟨g, hg⟩, by ext; rfl⟩

@[simp]
theorem qMul_mk (ctx : BranchIContext G p) (g : G) :
    qMul ctx (QuotientGroup.mk g) = QuotientGroup.mk ⟨g ^ p, pow_p_mem_center ctx g⟩ := rfl

/-- Central shifts do not change the image of `g^p` modulo `pZ`. -/
theorem mk_pow_p_mul_center_eq (ctx : BranchIContext G p) (g : G) {z : G} (hz : z ∈ center G) :
    (QuotientGroup.mk ⟨(g * z) ^ p, pow_p_mem_center ctx (g * z)⟩ : center G ⧸ pZ G p) =
      QuotientGroup.mk ⟨g ^ p, pow_p_mem_center ctx g⟩ := by
  rw [← qMul_mk ctx, ← qMul_mk ctx, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz, mul_one]

/-- `CommGroup` structure on `G ⧸ center G` induced by `center_quotient_plane_data`. -/
@[instance_reducible]
def quotientCommGroup (ctx : BranchIContext G p) : CommGroup (G ⧸ center G) :=
  { (inferInstance : Group (G ⧸ center G)) with
    mul_comm := (quotient_isMulCommutative ctx).is_comm.comm }

/-- `ZMod p`-module structure on `Additive (G ⧸ center G)`. -/
@[instance_reducible]
def quotientZModModule (ctx : BranchIContext G p) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    Module (ZMod p) (Additive (G ⧸ center G)) :=
  letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  AddCommGroup.zmodModule (n := p) (G := Additive (G ⧸ center G)) fun x => by
    change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
    simp [quotient_pow_p_eq_one ctx]

/-- The intrinsic power map `q : Additive (G ⧸ center G) →ₗ[ZMod p] Additive (center G ⧸ pZ G p)`. -/
def qLinear (ctx : BranchIContext G p) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : Module (ZMod p) (Additive (center G ⧸ pZ G p)) := centerModPZModModule G p
    Additive (G ⧸ center G) →ₗ[ZMod p] Additive (center G ⧸ pZ G p) :=
  letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  letI : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
  letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  letI : Module (ZMod p) (Additive (center G ⧸ pZ G p)) := centerModPZModModule G p
  (MonoidHom.toAdditive (qMul ctx)).toZModLinearMap p

theorem qLinear_apply (ctx : BranchIContext G p) (g : G) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : CommGroup (center G ⧸ pZ G p) := centerModPZCommGroup G p
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : Module (ZMod p) (Additive (center G ⧸ pZ G p)) := centerModPZModModule G p
    qLinear ctx (Additive.ofMul (QuotientGroup.mk g)) =
      Additive.ofMul (QuotientGroup.mk ⟨g ^ p, pow_p_mem_center ctx g⟩) := rfl

end PowerMap

section BasisAndDerived

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- `Additive (G ⧸ center G)` has `ZMod p`-dimension 2. -/
theorem quotient_finrank (ctx : BranchIContext G p) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    Module.finrank (ZMod p) (Additive (G ⧸ center G)) = 2 := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let _ : Fintype (Additive (G ⧸ center G)) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (Additive (G ⧸ center G)) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card]
    exact quotient_card ctx
  have hpow := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive (G ⧸ center G))
  rw [ZMod.card, hcard_eq] at hpow
  exact (Nat.pow_right_injective hp.out.two_le) hpow.symm

/-- `Additive (G ⧸ center G)` is `ZMod p`-linearly equivalent to `Fin 2 → ZMod p`. -/
theorem quotient_plane_equiv (ctx : BranchIContext G p) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    Nonempty (Additive (G ⧸ center G) ≃ₗ[ZMod p] (Fin 2 → ZMod p)) := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let B : Module.Basis (Fin 2) (ZMod p) (Additive (G ⧸ center G)) :=
    Module.finBasisOfFinrankEq (ZMod p) (Additive (G ⧸ center G)) (quotient_finrank ctx)
  exact ⟨B.equivFun⟩

/-- A pair `(a, b)` of elements of `G` lifting a `ZMod p`-basis of `G ⧸ center G`. -/
structure BasisLift (ctx : BranchIContext G p) where
  a : G
  b : G
  span_quotient : ∀ v : G ⧸ center G, ∃ i j : ZMod p,
    v = (QuotientGroup.mk a : G ⧸ center G) ^ i.val * (QuotientGroup.mk b) ^ j.val

/-- Every Branch I group admits a basis lift `(a, b)` of `G ⧸ center G`. -/
theorem exists_basisLift (ctx : BranchIContext G p) : Nonempty (BasisLift ctx) := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let B : Module.Basis (Fin 2) (ZMod p) (Additive (G ⧸ center G)) :=
    Module.finBasisOfFinrankEq (ZMod p) (Additive (G ⧸ center G)) (quotient_finrank ctx)
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul (B 0))
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (Additive.toMul (B 1))
  refine ⟨⟨a, b, ?_⟩⟩
  intro v
  let r := B.repr (Additive.ofMul v)
  refine ⟨r 0, r 1, ?_⟩
  have hsum : Additive.ofMul v = r 0 • B 0 + r 1 • B 1 := by
    have h := (B.sum_repr (Additive.ofMul v)).symm
    rw [Fin.sum_univ_two] at h
    exact h
  have hval : ∀ (c : ZMod p) (x : Additive (G ⧸ center G)),
      Additive.toMul (c • x) = (Additive.toMul x) ^ c.val := by
    intro c x
    cases p with
    | zero => exact absurd hp.out.ne_zero (by simp)
    | succ m => rfl
  have hto : v = Additive.toMul (r 0 • B 0) * Additive.toMul (r 1 • B 1) := by
    simpa [toMul_add] using congrArg Additive.toMul hsum
  rw [hto, hval, hval, ← ha, ← hb]

/-- Every `g : G` decomposes as `a^i * b^j * z` with `z ∈ center G` for any `BasisLift`. -/
theorem BasisLift.exists_decomp {ctx : BranchIContext G p} (L : BasisLift ctx) (g : G) :
    ∃ (i j : ZMod p) (z : G), z ∈ center G ∧ g = L.a ^ i.val * L.b ^ j.val * z := by
  obtain ⟨i, j, hij⟩ := L.span_quotient (QuotientGroup.mk g)
  have hq : QuotientGroup.mk ((L.a ^ i.val * L.b ^ j.val)⁻¹ * g) = (1 : G ⧸ center G) := by
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow]
    rw [hij]
    group
  rw [QuotientGroup.eq_one_iff] at hq
  refine ⟨i, j, (L.a ^ i.val * L.b ^ j.val)⁻¹ * g, hq, ?_⟩
  group

omit [Finite G] in
/-- Auxiliary: `x ^ (n : ZMod p).val = x ^ n` when `x ^ p = 1`. -/
theorem pow_zmod_val_eq_zpow {x : G} (hxp : x ^ p = 1) (n : ℤ) :
    x ^ (n : ZMod p).val = x ^ n := by
  have hp0 : (0 : ℤ) < p := Int.natCast_pos.mpr hp.out.pos
  have h1 : ((n % (p : ℤ)).toNat : ℤ) = n % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n (ne_of_gt hp0))
  have hmod : (n : ZMod p).val = (n % (p : ℤ)).toNat := by
    have h2 : ((n % (p : ℤ)).toNat : ZMod p) = (n : ZMod p) := by
      rw [← Int.cast_natCast, h1, ZMod.intCast_mod]
    have hlt : (n % (p : ℤ)).toNat < p := by
      have := Int.emod_lt_of_pos n hp0
      omega
    rw [← h2, ZMod.val_natCast_of_lt hlt]
  rw [hmod]
  have hdiv : n = (p : ℤ) * (n / p) + (n % p) := (Int.mul_ediv_add_emod n p).symm
  conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hxp, one_zpow, one_mul, ← h1,
    zpow_natCast]

/-- Explicit commutator formula in coordinates for any `x, y : G` with quotient images
`(mk a)^i * (mk b)^j` and `(mk a)^k * (mk b)^l`. -/
theorem commutatorElement_eq_pow_det_coords (ctx : BranchIContext G p)
    (a b x y : G) (i j k l : ZMod p)
    (hx : (QuotientGroup.mk x : G ⧸ center G) =
      (QuotientGroup.mk a) ^ i.val * (QuotientGroup.mk b) ^ j.val)
    (hy : (QuotientGroup.mk y : G ⧸ center G) =
      (QuotientGroup.mk a) ^ k.val * (QuotientGroup.mk b) ^ l.val) :
    ⁅x, y⁆ = ⁅a, b⁆ ^ (i * l - j * k).val := by
  have hc := commutatorElement_mem_center ctx
  have hzx : (a ^ i.val * b ^ j.val)⁻¹ * x ∈ center G := by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hx]
    group
  have hzy : (a ^ k.val * b ^ l.val)⁻¹ * y ∈ center G := by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hy]
    group
  have hx' : x = (a ^ i.val * b ^ j.val) * ((a ^ i.val * b ^ j.val)⁻¹ * x) := by group
  have hy' : y = (a ^ k.val * b ^ l.val) * ((a ^ k.val * b ^ l.val)⁻¹ * y) := by group
  rw [hx', hy', commutatorElement_mul_center hc _ _ hzx hzy]
  rw [commutatorElement_mul_left hc, commutatorElement_mul_right hc, commutatorElement_mul_right hc]
  rw [commutatorElement_pow_left hc, commutatorElement_pow_right hc,
    commutatorElement_self_eq_one, one_pow, one_pow, one_mul]
  rw [commutatorElement_pow_left hc, commutatorElement_pow_right hc,
    commutatorElement_pow_left hc, commutatorElement_pow_right hc,
    commutatorElement_pow_left hc, commutatorElement_pow_right hc,
    commutatorElement_self_eq_one, one_pow, one_pow, mul_one]
  rw [← commutatorElement_inv_eq_swap a b]
  have h1 : (⁅a, b⁆ ^ l.val) ^ i.val = ⁅a, b⁆ ^ ((i.val : ℤ) * (l.val : ℤ)) := by
    rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, mul_comm]
  have h2 : ((⁅a, b⁆⁻¹) ^ k.val) ^ j.val = ⁅a, b⁆ ^ (-((j.val : ℤ) * (k.val : ℤ))) := by
    rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_mul, mul_comm]
  rw [h1, h2, ← zpow_add, ← sub_eq_add_neg]
  have hcast : (((i.val : ℤ) * (l.val : ℤ) - (j.val : ℤ) * (k.val : ℤ) : ℤ) : ZMod p) =
      i * l - j * k := by
    simp
  rw [← hcast, pow_zmod_val_eq_zpow (commutatorElement_pow_p_eq_one ctx a b)]

/-- For any basis lift `L`, `c = ⁅L.a, L.b⁆ ∈ center G`. -/
theorem BasisLift.commutator_mem_center {ctx : BranchIContext G p} (L : BasisLift ctx) :
    ⁅L.a, L.b⁆ ∈ center G :=
  commutatorElement_mem_center ctx L.a L.b

/-- For any basis lift `L`, `c = ⁅L.a, L.b⁆ ≠ 1`. -/
theorem BasisLift.commutator_ne_one {ctx : BranchIContext G p} (L : BasisLift ctx) :
    ⁅L.a, L.b⁆ ≠ 1 := by
  intro h1
  apply ctx.hn
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨i, j, hx⟩ := L.span_quotient (QuotientGroup.mk x)
  obtain ⟨k, l, hy⟩ := L.span_quotient (QuotientGroup.mk y)
  have hxy : ⁅x, y⁆ = 1 := by
    rw [commutatorElement_eq_pow_det_coords ctx L.a L.b x y i j k l hx hy, h1, one_pow]
  rw [commutatorElement_def] at hxy
  calc
    x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = 1 * (y * x) := by rw [hxy]
    _ = y * x := one_mul _

/-- For any basis lift `L`, `orderOf ⁅L.a, L.b⁆ = p`. -/
theorem BasisLift.orderOf_commutator {ctx : BranchIContext G p} (L : BasisLift ctx) :
    orderOf ⁅L.a, L.b⁆ = p := by
  have hd : orderOf ⁅L.a, L.b⁆ ∣ p :=
    orderOf_dvd_iff_pow_eq_one.mpr (commutatorElement_pow_p_eq_one ctx L.a L.b)
  rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
  · exact absurd (orderOf_eq_one_iff.mp h1) L.commutator_ne_one
  · exact hp'

/-- For any basis lift `L`, the derived subgroup `commutator G` is generated by `⁅L.a, L.b⁆`. -/
theorem BasisLift.commutator_eq_zpowers {ctx : BranchIContext G p} (L : BasisLift ctx) :
    commutator G = Subgroup.zpowers ⁅L.a, L.b⁆ := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨i, j, hx⟩ := L.span_quotient (QuotientGroup.mk x)
    obtain ⟨k, l, hy⟩ := L.span_quotient (QuotientGroup.mk y)
    rw [commutatorElement_eq_pow_det_coords ctx L.a L.b x y i j k l hx hy]
    exact ⟨((i * l - j * k).val : ℤ), zpow_natCast _ _⟩
  · rw [Subgroup.zpowers_le]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top L.a) (Subgroup.mem_top L.b)

/-- The derived subgroup `commutator G` has cardinality `p`. -/
theorem card_commutator_eq_p (ctx : BranchIContext G p) :
    Nat.card (commutator G) = p := by
  obtain ⟨L⟩ := exists_basisLift ctx
  rw [L.commutator_eq_zpowers, Nat.card_zpowers, L.orderOf_commutator]

/-- Every element of `commutator G` has `p`-th power `1`. -/
theorem commutator_pow_p_eq_one (ctx : BranchIContext G p) (c : commutator G) :
    c ^ p = 1 := by
  obtain ⟨L⟩ := exists_basisLift ctx
  have hc : (c : G) ∈ Subgroup.zpowers ⁅L.a, L.b⁆ := by
    rw [← L.commutator_eq_zpowers]
    exact c.2
  obtain ⟨k, hk⟩ := hc
  ext
  change (c : G) ^ p = 1
  rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    commutatorElement_pow_p_eq_one ctx L.a L.b, one_zpow]

end BasisAndDerived

section BilinearAndDet

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- `CommGroup` structure on `commutator G` (since `commutator G ≤ center G`). -/
@[instance_reducible]
def commutatorCommGroup (ctx : BranchIContext G p) : CommGroup (commutator G) :=
  { (inferInstance : Group (commutator G)) with
    mul_comm := fun x y => by
      ext
      exact mul_center_comm (commutator_le_center ctx y.2) x.1 }

/-- `ZMod p`-module structure on `Additive (commutator G)`. -/
@[instance_reducible]
def commutatorZModModule (ctx : BranchIContext G p) :
    letI : CommGroup (commutator G) := commutatorCommGroup ctx
    Module (ZMod p) (Additive (commutator G)) :=
  letI : CommGroup (commutator G) := commutatorCommGroup ctx
  AddCommGroup.zmodModule (n := p) (G := Additive (commutator G)) fun x => by
    change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
    simp [commutator_pow_p_eq_one ctx]

/-- The commutator descends to a well-defined map `(G ⧸ center G) → (G ⧸ center G) → commutator G`. -/
def commQuotientMap (ctx : BranchIContext G p) :
    (G ⧸ center G) → (G ⧸ center G) → commutator G :=
  Quotient.lift₂
    (fun x y : G =>
      (⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ :
        commutator G))
    (fun x₁ y₁ x₂ y₂ hx hy => by
      ext
      change ⁅x₁, y₁⁆ = ⁅x₂, y₂⁆
      have hx' : x₁⁻¹ * x₂ ∈ center G := (QuotientGroup.leftRel_apply).mp hx
      have hy' : y₁⁻¹ * y₂ ∈ center G := (QuotientGroup.leftRel_apply).mp hy
      have hx2 : x₂ = x₁ * (x₁⁻¹ * x₂) := by group
      have hy2 : y₂ = y₁ * (y₁⁻¹ * y₂) := by group
      rw [hx2, hy2, commutatorElement_mul_center (commutatorElement_mem_center ctx) _ _ hx' hy'])

@[simp]
theorem commQuotientMap_mk (ctx : BranchIContext G p) (x y : G) :
    (commQuotientMap ctx (QuotientGroup.mk x) (QuotientGroup.mk y) : G) = ⁅x, y⁆ := rfl

theorem commQuotientMap_one_left (ctx : BranchIContext G p) (v : G ⧸ center G) :
    commQuotientMap ctx 1 v = 1 := by
  induction v using QuotientGroup.induction_on with | H y =>
  ext
  change ⁅(1 : G), y⁆ = 1
  simp [commutatorElement_def]

theorem commQuotientMap_one_right (ctx : BranchIContext G p) (u : G ⧸ center G) :
    commQuotientMap ctx u 1 = 1 := by
  induction u using QuotientGroup.induction_on with | H x =>
  ext
  change ⁅x, (1 : G)⁆ = 1
  simp [commutatorElement_def]

theorem commQuotientMap_mul_left (ctx : BranchIContext G p) (u v w : G ⧸ center G) :
    commQuotientMap ctx (u * v) w = commQuotientMap ctx u w * commQuotientMap ctx v w := by
  induction u using QuotientGroup.induction_on with | H x =>
  induction v using QuotientGroup.induction_on with | H y =>
  induction w using QuotientGroup.induction_on with | H z =>
  ext
  exact commutatorElement_mul_left (commutatorElement_mem_center ctx) x y z

theorem commQuotientMap_mul_right (ctx : BranchIContext G p) (u v w : G ⧸ center G) :
    commQuotientMap ctx u (v * w) = commQuotientMap ctx u v * commQuotientMap ctx u w := by
  induction u using QuotientGroup.induction_on with | H x =>
  induction v using QuotientGroup.induction_on with | H y =>
  induction w using QuotientGroup.induction_on with | H z =>
  ext
  exact commutatorElement_mul_right (commutatorElement_mem_center ctx) x y z

theorem commQuotientMap_self (ctx : BranchIContext G p) (u : G ⧸ center G) :
    commQuotientMap ctx u u = 1 := by
  induction u using QuotientGroup.induction_on with | H x =>
  ext
  exact commutatorElement_self_eq_one x

theorem commQuotientMap_inv (ctx : BranchIContext G p) (u v : G ⧸ center G) :
    (commQuotientMap ctx u v)⁻¹ = commQuotientMap ctx v u := by
  induction u using QuotientGroup.induction_on with | H x =>
  induction v using QuotientGroup.induction_on with | H y =>
  ext
  exact commutatorElement_inv_eq_swap x y

/-- The commutator as a `ZMod p`-bilinear map
`Additive (G ⧸ center G) →ₗ[ZMod p] Additive (G ⧸ center G) →ₗ[ZMod p] Additive (commutator G)`. -/
def commBilin (ctx : BranchIContext G p) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : CommGroup (commutator G) := commutatorCommGroup ctx
    letI : Module (ZMod p) (Additive (commutator G)) := commutatorZModModule ctx
    Additive (G ⧸ center G) →ₗ[ZMod p]
      Additive (G ⧸ center G) →ₗ[ZMod p] Additive (commutator G) :=
  letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  letI : CommGroup (commutator G) := commutatorCommGroup ctx
  letI : Module (ZMod p) (Additive (commutator G)) := commutatorZModModule ctx
  let toRight (u : Additive (G ⧸ center G)) :
      Additive (G ⧸ center G) →ₗ[ZMod p] Additive (commutator G) :=
    AddMonoidHom.toZModLinearMap p
      { toFun := fun v => Additive.ofMul (commQuotientMap ctx (Additive.toMul u) (Additive.toMul v))
        map_zero' := by
          change Additive.ofMul (commQuotientMap ctx (Additive.toMul u) 1) = Additive.ofMul 1
          rw [commQuotientMap_one_right]
        map_add' := fun v w => by
          change Additive.ofMul (commQuotientMap ctx (Additive.toMul u)
            (Additive.toMul v * Additive.toMul w)) =
            Additive.ofMul (commQuotientMap ctx (Additive.toMul u) (Additive.toMul v) *
              commQuotientMap ctx (Additive.toMul u) (Additive.toMul w))
          rw [commQuotientMap_mul_right] }
  AddMonoidHom.toZModLinearMap p
    { toFun := toRight
      map_zero' := by
        ext v
        exact congrArg Subtype.val (commQuotientMap_one_left ctx (Additive.toMul v))
      map_add' := fun u₁ u₂ => by
        ext v
        exact congrArg Subtype.val
          (commQuotientMap_mul_left ctx (Additive.toMul u₁) (Additive.toMul u₂) (Additive.toMul v)) }

theorem commBilin_apply (ctx : BranchIContext G p) (x y : G) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : CommGroup (commutator G) := commutatorCommGroup ctx
    letI : Module (ZMod p) (Additive (commutator G)) := commutatorZModModule ctx
    commBilin ctx (Additive.ofMul (QuotientGroup.mk x)) (Additive.ofMul (QuotientGroup.mk y)) =
      Additive.ofMul
        ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ := rfl

/-- `commBilin` is alternating: `commBilin u u = 0`. -/
theorem commBilin_self (ctx : BranchIContext G p) (u : Additive (G ⧸ center G)) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : CommGroup (commutator G) := commutatorCommGroup ctx
    letI : Module (ZMod p) (Additive (commutator G)) := commutatorZModModule ctx
    commBilin ctx u u = 0 := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let _ : CommGroup (commutator G) := commutatorCommGroup ctx
  let _ : Module (ZMod p) (Additive (commutator G)) := commutatorZModModule ctx
  change Additive.ofMul (commQuotientMap ctx (Additive.toMul u) (Additive.toMul u)) =
    Additive.ofMul 1
  rw [commQuotientMap_self]

/-- `commBilin` is skew-symmetric: `commBilin u v = - commBilin v u`. -/
theorem commBilin_skew (ctx : BranchIContext G p) (u v : Additive (G ⧸ center G)) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : CommGroup (commutator G) := commutatorCommGroup ctx
    letI : Module (ZMod p) (Additive (commutator G)) := commutatorZModModule ctx
    commBilin ctx u v = - commBilin ctx v u := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let _ : CommGroup (commutator G) := commutatorCommGroup ctx
  let _ : Module (ZMod p) (Additive (commutator G)) := commutatorZModModule ctx
  change Additive.ofMul (commQuotientMap ctx (Additive.toMul u) (Additive.toMul v)) =
    Additive.ofMul (commQuotientMap ctx (Additive.toMul v) (Additive.toMul u))⁻¹
  rw [commQuotientMap_inv]

/-- Basis-change determinant law (column convention in `G ⧸ center G`, automatically allowing
arbitrary central shifts):
if `mk a' = (mk a)^(M 0 0) * (mk b)^(M 1 0)` and `mk b' = (mk a)^(M 0 1) * (mk b)^(M 1 1)`,
then `⁅a', b'⁆ = ⁅a, b⁆ ^ (Matrix.det M).val`. -/
theorem commutator_basis_change_col (ctx : BranchIContext G p)
    (a b a' b' : G) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (ha' : (QuotientGroup.mk a' : G ⧸ center G) =
      (QuotientGroup.mk a) ^ (M 0 0).val * (QuotientGroup.mk b) ^ (M 1 0).val)
    (hb' : (QuotientGroup.mk b' : G ⧸ center G) =
      (QuotientGroup.mk a) ^ (M 0 1).val * (QuotientGroup.mk b) ^ (M 1 1).val) :
    ⁅a', b'⁆ = ⁅a, b⁆ ^ (Matrix.det M).val := by
  rw [commutatorElement_eq_pow_det_coords ctx a b a' b' (M 0 0) (M 1 0) (M 0 1) (M 1 1) ha' hb',
    Matrix.det_fin_two, mul_comm (M 1 0) (M 0 1)]

/-- Basis-change determinant law with explicit central shifts `z₁, z₂ ∈ center G`:
if `a' = a^(M 0 0) * b^(M 1 0) * z₁` and `b' = a^(M 0 1) * b^(M 1 1) * z₂`,
then `⁅a', b'⁆ = ⁅a, b⁆ ^ (Matrix.det M).val`. -/
theorem commutator_basis_change_with_shifts (ctx : BranchIContext G p)
    (a b : G) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    {z₁ z₂ : G} (hz₁ : z₁ ∈ center G) (hz₂ : z₂ ∈ center G) :
    ⁅a ^ (M 0 0).val * b ^ (M 1 0).val * z₁,
      a ^ (M 0 1).val * b ^ (M 1 1).val * z₂⁆ =
      ⁅a, b⁆ ^ (Matrix.det M).val := by
  apply commutator_basis_change_col ctx a b _ _ M
  · simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow]
    rw [(QuotientGroup.eq_one_iff z₁).mpr hz₁, mul_one]
  · simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow]
    rw [(QuotientGroup.eq_one_iff z₂).mpr hz₂, mul_one]

/-- Basis-change determinant law (row convention in `G ⧸ center G`). -/
theorem commutator_basis_change_row (ctx : BranchIContext G p)
    (a b a' b' : G) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (ha' : (QuotientGroup.mk a' : G ⧸ center G) =
      (QuotientGroup.mk a) ^ (M 0 0).val * (QuotientGroup.mk b) ^ (M 0 1).val)
    (hb' : (QuotientGroup.mk b' : G ⧸ center G) =
      (QuotientGroup.mk a) ^ (M 1 0).val * (QuotientGroup.mk b) ^ (M 1 1).val) :
    ⁅a', b'⁆ = ⁅a, b⁆ ^ (Matrix.det M).val := by
  rw [commutatorElement_eq_pow_det_coords ctx a b a' b' (M 0 0) (M 0 1) (M 1 0) (M 1 1) ha' hb',
    Matrix.det_fin_two]

/-- Bilinear determinant identity on `commBilin` directly over `ZMod p`. -/
theorem commBilin_basis_change (ctx : BranchIContext G p)
    (e₀ e₁ : Additive (G ⧸ center G)) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
    letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
    letI : CommGroup (commutator G) := commutatorCommGroup ctx
    letI : Module (ZMod p) (Additive (commutator G)) := commutatorZModModule ctx
    commBilin ctx (M 0 0 • e₀ + M 1 0 • e₁) (M 0 1 • e₀ + M 1 1 • e₁) =
      Matrix.det M • commBilin ctx e₀ e₁ := by
  let _ : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  let _ : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  let _ : CommGroup (commutator G) := commutatorCommGroup ctx
  let _ : Module (ZMod p) (Additive (commutator G)) := commutatorZModModule ctx
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    commBilin_self, smul_zero, zero_add, add_zero]
  rw [commBilin_skew ctx e₁ e₀, smul_neg, smul_neg, ← mul_smul, ← mul_smul,
    add_comm, ← sub_eq_add_neg, ← sub_smul, Matrix.det_fin_two,
    mul_comm (M 1 1) (M 0 0), mul_comm (M 0 1) (M 1 0)]

end BilinearAndDet

end Kourovka1599.A5.CentralPower
