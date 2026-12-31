import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.ZMod.Aut
import Kourovka.SemidirectIso

/-!
# W1599-17 S6 · Actor coordinates

Work unit `ActorCoordinates` of A8 §8, restricted to the S6 brief: `atGen` and
`actorUnits` (A8 §1 table), binary coprime CRT on unit groups with the coordinate
multiplier evaluation, explicit `A = 1` handling, and the exact compatibility
equation against `A3.Compatible` (A8 §1 row `compatibleGen`, actor side only).

Conventions: `C A = Multiplicative (ZMod A)`, `g A = ofAdd 1`, `0 < A` as `[NeZero A]`.
For a unit `b : (ZMod A)ˣ` the exponent written `b.val` in A8 is `(b : ZMod A).val`.

Not in this file (by the brief): the elementary linear model, `autLinear`,
`SimpleSplit`, `RootCoordinates`, orbit counts, iterated CRT.
-/

namespace ActorCoordinates

open Multiplicative

/-- The cyclic actor of order `A`. -/
abbrev C (A : ℕ) : Type := Multiplicative (ZMod A)

/-- The distinguished generator `ofAdd 1`. -/
def g (A : ℕ) : C A := ofAdd 1

@[simp] theorem toAdd_g (A : ℕ) : toAdd (g A) = 1 := rfl

/-! ## Power reduction -/

section Pow

variable {M : Type*} [Monoid M] {A : ℕ} {t : M}

/-- Power reduction: exponents may be reduced modulo any `A` with `t ^ A = 1`. -/
theorem pow_mod_of_pow_eq_one (ht : t ^ A = 1) (n : ℕ) : t ^ (n % A) = t ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n A, pow_add, pow_mul, ht, one_pow, mul_one]

theorem pow_val_natCast (ht : t ^ A = 1) (n : ℕ) : t ^ (n : ZMod A).val = t ^ n := by
  rw [ZMod.val_natCast, pow_mod_of_pow_eq_one ht]

/-- Valid also for `A = 1`, where `(1 : ZMod 1).val = 0`. -/
theorem pow_val_one (ht : t ^ A = 1) : t ^ (1 : ZMod A).val = t := by
  rw [ZMod.val_one_eq_one_mod, pow_mod_of_pow_eq_one ht, pow_one]

theorem pow_val_add [NeZero A] (ht : t ^ A = 1) (a b : ZMod A) :
    t ^ (a + b).val = t ^ a.val * t ^ b.val := by
  rw [ZMod.val_add, pow_mod_of_pow_eq_one ht, pow_add]

theorem pow_val_mul (ht : t ^ A = 1) (a b : ZMod A) :
    t ^ (a * b).val = (t ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, pow_mod_of_pow_eq_one ht, pow_mul]

end Pow

/-! ## The generator -/

section Gen

variable (A : ℕ) [NeZero A]

theorem g_pow_val (z : ZMod A) : g A ^ z.val = ofAdd z := by
  rw [g, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]

theorem eq_g_pow (x : C A) : x = g A ^ (toAdd x).val := by
  rw [g_pow_val]; rfl

omit [NeZero A] in
theorem pow_card_eq_one (x : C A) : x ^ A = 1 := by
  rw [← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl

omit [NeZero A] in
theorem g_pow_card : g A ^ A = 1 := pow_card_eq_one A (g A)

theorem ofAdd_pow_val (z w : ZMod A) : (ofAdd z : C A) ^ w.val = ofAdd (z * w) := by
  rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- Extensionality on the generator. -/
theorem hom_ext {B : Type*} [Monoid B] {f f' : C A →* B} (h : f (g A) = f' (g A)) :
    f = f' :=
  MonoidHom.ext fun x => by rw [eq_g_pow A x, map_pow, map_pow, h]

/-- Extensionality on any other generator `ofAdd u`, `u` a unit. -/
theorem hom_ext_of_unit {B : Type*} [Monoid B] {f f' : C A →* B} (u : (ZMod A)ˣ)
    (h : f (ofAdd (u : ZMod A)) = f' (ofAdd (u : ZMod A))) : f = f' := by
  apply hom_ext
  have hg : g A = (ofAdd (u : ZMod A) : C A) ^ ((u⁻¹ : (ZMod A)ˣ) : ZMod A).val := by
    rw [ofAdd_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  rw [hg, map_pow, map_pow, h]

/-- Generator change for a homomorphism out of `C A`. -/
theorem map_ofAdd {B : Type*} [Monoid B] (f : C A →* B) (z : ZMod A) :
    f (ofAdd z) = f (g A) ^ z.val := by
  rw [← g_pow_val A z, map_pow]

end Gen

/-! ## `atGen` : `(C →* B) ≃ {t // t ^ A = 1}` -/

section AtGen

variable (A : ℕ) [NeZero A] (B : Type*) [Monoid B]

/-- The homomorphism sending `ofAdd z` to `t ^ z.val`. -/
def homOfRoot (t : B) (ht : t ^ A = 1) : C A →* B where
  toFun x := t ^ (toAdd x).val
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul]; exact pow_val_add ht _ _

/-- A8 `atGen`, for an arbitrary monoid (in particular group) `B`. -/
def atGen : (C A →* B) ≃ {t : B // t ^ A = 1} where
  toFun f := ⟨f (g A), by rw [← map_pow, g_pow_card, map_one]⟩
  invFun t := homOfRoot A B t.1 t.2
  left_inv f := hom_ext A (by
    change f (g A) ^ (1 : ZMod A).val = f (g A)
    exact pow_val_one (by rw [← map_pow, g_pow_card, map_one]))
  right_inv t := Subtype.ext (pow_val_one t.2)

variable {A B}

@[simp] theorem atGen_apply_coe (f : C A →* B) : (atGen A B f : B) = f (g A) := rfl

@[simp] theorem atGen_symm_apply_ofAdd (t : {t : B // t ^ A = 1}) (z : ZMod A) :
    (atGen A B).symm t (ofAdd z) = (t : B) ^ z.val := rfl

theorem atGen_symm_apply (t : {t : B // t ^ A = 1}) (x : C A) :
    (atGen A B).symm t x = (t : B) ^ (toAdd x).val := rfl

theorem map_pow_card (f : C A →* B) : f (g A) ^ A = 1 := (atGen A B f).2

/-- The trivial image corresponds to the trivial homomorphism. -/
theorem atGen_eq_one_iff (f : C A →* B) : (atGen A B f : B) = 1 ↔ f = 1 := by
  constructor
  · intro h; exact hom_ext A (by simpa using h)
  · rintro rfl; rfl

end AtGen

/-! ## `actorUnits` : `MulAut C ≃* (ZMod A)ˣ` via the generator multiplier -/

section Actor

variable (A : ℕ) [NeZero A]

/-- The multiplier: additive coordinate of `β g`. -/
def multiplier (β : MulAut (C A)) : ZMod A := toAdd (β (g A))

theorem apply_ofAdd_multiplier (β : MulAut (C A)) (z : ZMod A) :
    β (ofAdd z) = ofAdd (multiplier A β * z) := by
  rw [show β (ofAdd z) = β (g A) ^ z.val from map_ofAdd A β.toMonoidHom z]
  change (ofAdd (multiplier A β) : C A) ^ z.val = _
  rw [ofAdd_pow_val]

theorem multiplier_mul (β₁ β₂ : MulAut (C A)) :
    multiplier A (β₁ * β₂) = multiplier A β₁ * multiplier A β₂ := by
  change toAdd (β₁ (β₂ (g A))) = _
  change toAdd (β₁ (ofAdd (multiplier A β₂))) = _
  rw [apply_ofAdd_multiplier]; rfl

omit [NeZero A] in
theorem multiplier_one : multiplier A 1 = 1 := rfl

/-- Multiplication by a unit, as an automorphism of `C A`. -/
def mulUnit (b : (ZMod A)ˣ) : MulAut (C A) where
  toFun x := ofAdd ((b : ZMod A) * toAdd x)
  invFun x := ofAdd (((b⁻¹ : (ZMod A)ˣ) : ZMod A) * toAdd x)
  left_inv x := by
    change ofAdd (_ * (_ * toAdd x)) = x
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]; rfl
  right_inv x := by
    change ofAdd (_ * (_ * toAdd x)) = x
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; rfl
  map_mul' x y := by
    change ofAdd (_ * (toAdd x + toAdd y)) = ofAdd (_ * toAdd x + _ * toAdd y)
    rw [mul_add]

/-- A8 `actorUnits` (unit-group part). The inverse multiplier is supplied by `β⁻¹`. -/
def actorUnits : MulAut (C A) ≃* (ZMod A)ˣ where
  toFun β := ⟨multiplier A β, multiplier A β⁻¹,
    by rw [← multiplier_mul, mul_inv_cancel, multiplier_one],
    by rw [← multiplier_mul, inv_mul_cancel, multiplier_one]⟩
  invFun := mulUnit A
  left_inv β := MulEquiv.ext fun x => by
    change ofAdd (multiplier A β * toAdd x) = β x
    rw [← apply_ofAdd_multiplier]; rfl
  right_inv b := Units.ext (by
    change (b : ZMod A) * 1 = b
    rw [mul_one])
  map_mul' β₁ β₂ := Units.ext (multiplier_mul A β₁ β₂)

variable {A}

/-- The multiplier is the image of `1` in additive coordinates. -/
@[simp] theorem actorUnits_coe (β : MulAut (C A)) :
    ((actorUnits A β : (ZMod A)ˣ) : ZMod A) = toAdd (β (g A)) := rfl

@[simp] theorem actorUnits_symm_apply (b : (ZMod A)ˣ) (x : C A) :
    (actorUnits A).symm b x = ofAdd ((b : ZMod A) * toAdd x) := rfl

/-- Evaluation formula on the generator: `β g = g ^ b.val`. -/
theorem actor_apply_g (β : MulAut (C A)) :
    β (g A) = g A ^ ((actorUnits A β : ZMod A)).val := by
  rw [g_pow_val]; rfl

/-- Evaluation formula for every `z`, additive form. -/
theorem actor_apply_ofAdd (β : MulAut (C A)) (z : ZMod A) :
    β (ofAdd z) = ofAdd ((actorUnits A β : ZMod A) * z) :=
  apply_ofAdd_multiplier A β z

/-- Evaluation formula for every element: `β x = x ^ b.val`. -/
theorem actor_apply_pow (β : MulAut (C A)) (x : C A) :
    β x = x ^ ((actorUnits A β : ZMod A)).val := by
  rw [← ofAdd_toAdd x, actor_apply_ofAdd, ofAdd_pow_val, mul_comm]

/-- `actorUnits` is pinned down by the generator equation. -/
theorem actorUnits_eq_iff (β : MulAut (C A)) (b : (ZMod A)ˣ) :
    actorUnits A β = b ↔ β (g A) = g A ^ (b : ZMod A).val := by
  constructor
  · rintro rfl; exact actor_apply_g β
  · intro h
    apply Units.ext
    rw [actorUnits_coe, h, g_pow_val]; rfl

theorem actorUnits_inv (β : MulAut (C A)) : actorUnits A β⁻¹ = (actorUnits A β)⁻¹ :=
  map_inv _ β

/-- Cross-check: the multiplier agrees definitionally with Mathlib's
`ZMod.AddAutEquivUnits` composed with `MulAutMultiplicative`. -/
theorem actorUnits_eq_addAutEquivUnits (β : MulAut (C A)) :
    actorUnits A β =
      (ZMod.AddAutEquivUnits A (toAdd (MulAutMultiplicative (ZMod A) β))).toMul :=
  Units.ext rfl

end Actor

/-! ## Binary coprime CRT on unit groups and coordinate multipliers -/

section CRT

variable {m n : ℕ}

/-- Binary CRT on unit groups. -/
def unitsCRT (h : m.Coprime n) : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

theorem unitsCRT_fst (h : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (((unitsCRT h u).1 : (ZMod m)ˣ) : ZMod m) = ZMod.cast (u : ZMod (m * n)) :=
  Prod.fst_zmod_cast _

theorem unitsCRT_snd (h : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (((unitsCRT h u).2 : (ZMod n)ˣ) : ZMod n) = ZMod.cast (u : ZMod (m * n)) :=
  Prod.snd_zmod_cast _

variable [NeZero m] [NeZero n]

theorem unitsCRT_fst_val (h : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (((unitsCRT h u).1 : (ZMod m)ˣ) : ZMod m).val = (u : ZMod (m * n)).val % m := by
  rw [unitsCRT_fst, ZMod.cast_eq_val, ZMod.val_natCast]

theorem unitsCRT_snd_val (h : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (((unitsCRT h u).2 : (ZMod n)ˣ) : ZMod n).val = (u : ZMod (m * n)).val % n := by
  rw [unitsCRT_snd, ZMod.cast_eq_val, ZMod.val_natCast]

omit [NeZero m] [NeZero n] in
theorem g_pow_right_pow_left : (g (m * n) ^ n) ^ m = 1 := by
  rw [← pow_mul, mul_comm, g_pow_card]

omit [NeZero m] [NeZero n] in
theorem g_pow_left_pow_right : (g (m * n) ^ m) ^ n = 1 := by
  rw [← pow_mul, g_pow_card]

/-- Coordinate multiplier evaluation, first factor: on `g ^ n` (order dividing `m`)
`β` acts by the `ZMod m` coordinate of its multiplier. -/
theorem actor_apply_coord_fst (h : m.Coprime n) (β : MulAut (C (m * n))) :
    β (g (m * n) ^ n) =
      (g (m * n) ^ n) ^ ((((unitsCRT h (actorUnits (m * n) β)).1 : (ZMod m)ˣ) : ZMod m)).val := by
  rw [actor_apply_pow, unitsCRT_fst_val, pow_mod_of_pow_eq_one g_pow_right_pow_left]

/-- Coordinate multiplier evaluation, second factor. -/
theorem actor_apply_coord_snd (h : m.Coprime n) (β : MulAut (C (m * n))) :
    β (g (m * n) ^ m) =
      (g (m * n) ^ m) ^ ((((unitsCRT h (actorUnits (m * n) β)).2 : (ZMod n)ˣ) : ZMod n)).val := by
  rw [actor_apply_pow, unitsCRT_snd_val, pow_mod_of_pow_eq_one g_pow_left_pow_right]

/-- Converse direction: prescribed coordinate units are realised by one automorphism. -/
theorem exists_actor_coords (h : m.Coprime n) (u₁ : (ZMod m)ˣ) (u₂ : (ZMod n)ˣ) :
    ∃ β : MulAut (C (m * n)), unitsCRT h (actorUnits (m * n) β) = (u₁, u₂) ∧
      β (g (m * n) ^ n) = (g (m * n) ^ n) ^ (u₁ : ZMod m).val ∧
      β (g (m * n) ^ m) = (g (m * n) ^ m) ^ (u₂ : ZMod n).val := by
  refine ⟨(actorUnits (m * n)).symm ((unitsCRT h).symm (u₁, u₂)), ?_, ?_, ?_⟩
  · simp
  · rw [actor_apply_coord_fst h]; simp
  · rw [actor_apply_coord_snd h]; simp

/-- The combined coordinate map `MulAut C(mn) ≃* (ZMod m)ˣ × (ZMod n)ˣ`. -/
def actorCoords (h : m.Coprime n) : MulAut (C (m * n)) ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (actorUnits (m * n)).trans (unitsCRT h)

theorem actorCoords_apply (h : m.Coprime n) (β : MulAut (C (m * n))) :
    actorCoords h β = unitsCRT h (actorUnits (m * n) β) := rfl

end CRT

/-! ## `A = 1` -/

section One

theorem g_one : g 1 = 1 := Subsingleton.elim _ _

instance subsingleton_mulAut_one : Subsingleton (MulAut (C 1)) :=
  ⟨fun _ _ => MulEquiv.ext fun _ => Subsingleton.elim _ _⟩

theorem actorUnits_one_eq (β : MulAut (C 1)) : actorUnits 1 β = 1 := Subsingleton.elim _ _

/-- For `A = 1` the multiplier exponent is `(1 : ZMod 1).val = 0`, consistently with
`β g = g ^ 0 = 1 = g`. -/
theorem actor_one_exponent (β : MulAut (C 1)) : ((actorUnits 1 β : ZMod 1)).val = 0 :=
  ZMod.val_eq_zero _ |>.mpr (Subsingleton.elim _ _)

theorem atGen_one_coe {B : Type*} [Monoid B] (f : C 1 →* B) : (atGen 1 B f : B) = 1 := by
  have h := (atGen 1 B f).2
  rwa [pow_one] at h

instance subsingleton_hom_one {B : Type*} [Monoid B] : Subsingleton (C 1 →* B) :=
  ⟨fun f f' => hom_ext 1 (by rw [← atGen_apply_coe, ← atGen_apply_coe f', atGen_one_coe,
    atGen_one_coe])⟩

end One

/-! ## Exact compatibility equation (`compatibleGen`, actor side) -/

section Compatible

variable {A : ℕ} [NeZero A] {K : Type*} [Group K]

theorem conj_eq_mul (α x : MulAut K) : (α.symm.trans x).trans α = α * x * α⁻¹ := rfl

omit [NeZero A] in
/-- `A3.Compatible` as equality of two homomorphisms out of `C A`. -/
theorem compatible_iff_hom (ρ ρ' : C A →* MulAut K) (α : MulAut K) (β : MulAut (C A)) :
    A3.Compatible ρ ρ' α β ↔
      ρ'.comp β.toMonoidHom = (MulAut.conj α).toMonoidHom.comp ρ := by
  constructor
  · intro hc
    exact MonoidHom.ext fun a => (hc a).trans (conj_eq_mul α (ρ a))
  · intro hc a
    exact (DFunLike.congr_fun hc a).trans (conj_eq_mul α (ρ a)).symm

/-- Compatibility at an arbitrary generator `ofAdd u`: the same `β` and the same
exponent `b = actorUnits β` occur. -/
theorem compatible_iff_at (ρ ρ' : C A →* MulAut K) (α : MulAut K) (β : MulAut (C A))
    (u : (ZMod A)ˣ) :
    A3.Compatible ρ ρ' α β ↔
      ρ' (ofAdd (u : ZMod A)) ^ ((actorUnits A β : ZMod A)).val =
        α * ρ (ofAdd (u : ZMod A)) * α⁻¹ := by
  rw [compatible_iff_hom]
  constructor
  · intro hc
    have := DFunLike.congr_fun hc (ofAdd (u : ZMod A))
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_toMonoidHom, actor_apply_pow, map_pow, MulAut.conj_apply] at this
    exact this
  · intro hc
    apply hom_ext_of_unit A u
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_toMonoidHom, actor_apply_pow, map_pow, MulAut.conj_apply]
    exact hc

/-- Compatibility on the distinguished generator, conjugation form. -/
theorem compatible_iff_gen (ρ ρ' : C A →* MulAut K) (α : MulAut K) (β : MulAut (C A)) :
    A3.Compatible ρ ρ' α β ↔
      ρ' (g A) ^ ((actorUnits A β : ZMod A)).val = α * ρ (g A) * α⁻¹ :=
  compatible_iff_at ρ ρ' α β 1

/-- **Exact compatibility equation** `α ∘ T = (T′)^b.val ∘ α`, with `T = ρ g`,
`T′ = ρ' g`, `b = actorUnits β`. The exponent sits on the target action. -/
theorem compatible_iff_comm (ρ ρ' : C A →* MulAut K) (α : MulAut K) (β : MulAut (C A)) :
    A3.Compatible ρ ρ' α β ↔
      α * ρ (g A) = ρ' (g A) ^ ((actorUnits A β : ZMod A)).val * α := by
  rw [compatible_iff_gen, eq_comm, mul_inv_eq_iff_eq_mul]

/-- Pointwise form: `T′^b (α k) = α (T k)` for all `k`. -/
theorem compatible_iff_apply (ρ ρ' : C A →* MulAut K) (α : MulAut K) (β : MulAut (C A)) :
    A3.Compatible ρ ρ' α β ↔
      ∀ k, (ρ' (g A) ^ ((actorUnits A β : ZMod A)).val) (α k) = α (ρ (g A) k) := by
  rw [compatible_iff_comm, MulEquiv.ext_iff]
  exact ⟨fun h k => (h k).symm, fun h k => (h k).symm⟩

/-- If the exponent is moved to the source action it must be inverted:
`α ∘ T^(b⁻¹).val = T′ ∘ α`. -/
theorem compatible_iff_comm_inv (ρ ρ' : C A →* MulAut K) (α : MulAut K) (β : MulAut (C A)) :
    A3.Compatible ρ ρ' α β ↔
      α * ρ (g A) ^ (((actorUnits A β)⁻¹ : (ZMod A)ˣ) : ZMod A).val = ρ' (g A) * α := by
  rw [compatible_iff_gen]
  set b := actorUnits A β
  have hT := map_pow_card ρ
  have hT' := map_pow_card ρ'
  constructor
  · intro hc
    have : (α * ρ (g A) * α⁻¹) ^ ((b⁻¹ : (ZMod A)ˣ) : ZMod A).val = ρ' (g A) := by
      rw [← hc, ← pow_val_mul hT', ← Units.val_mul, mul_inv_cancel, Units.val_one,
        pow_val_one hT']
    rw [← this, conj_pow, inv_mul_cancel_right]
  · intro hc
    have hc' : α * ρ (g A) ^ ((b⁻¹ : (ZMod A)ˣ) : ZMod A).val * α⁻¹ = ρ' (g A) := by
      rw [hc, mul_inv_cancel_right]
    rw [← hc', conj_pow, ← pow_val_mul hT, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      pow_val_one hT]

/-- Common `β` for a family of kernel factors: one exponent `b` for every `j`. -/
theorem compatible_family_iff {ι : Type*} {K : ι → Type*} [∀ j, Group (K j)]
    (ρ ρ' : ∀ j, C A →* MulAut (K j)) (α : ∀ j, MulAut (K j)) (β : MulAut (C A)) :
    (∀ j, A3.Compatible (ρ j) (ρ' j) (α j) β) ↔
      ∀ j, α j * ρ j (g A) = ρ' j (g A) ^ ((actorUnits A β : ZMod A)).val * α j :=
  forall_congr' fun j => compatible_iff_comm (ρ j) (ρ' j) (α j) β

/-- The same statement through `atGen` coordinates. -/
theorem compatible_iff_atGen (ρ ρ' : C A →* MulAut K) (α : MulAut K) (β : MulAut (C A)) :
    A3.Compatible ρ ρ' α β ↔
      α * (atGen A (MulAut K) ρ : MulAut K) =
        (atGen A (MulAut K) ρ' : MulAut K) ^ ((actorUnits A β : ZMod A)).val * α :=
  compatible_iff_comm ρ ρ' α β

end Compatible

end ActorCoordinates
