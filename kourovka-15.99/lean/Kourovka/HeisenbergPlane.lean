import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import P3Group.NonAbelianCase
import Kourovka.P3Count
import Kourovka.A5.SeriesAction

/-!
# Actual Heisenberg Plane and Automorphism Kernel (W1599-17 G13 / L6)

For a prime `p` (with `p ≠ 2`, in particular `p > 3`), this file works directly with the vendored
`P3Group.HeisenbergGroup p` (`Kourovka1599.P3.oddModels p 3`), whose multiplication is
`(a, b, c) * (a', b', c') = (a + a', b + b', c + c' + a * b')`.

Main results:
* Exact center `g ∈ Subgroup.center (HeisenbergGroup p) ↔ g.a = 0 ∧ g.b = 0`, of order `p`,
  and an explicit quotient isomorphism
  `(HeisenbergGroup p ⧸ Subgroup.center (HeisenbergGroup p)) ≃* Multiplicative (ZMod p × ZMod p)`.
* Actual monoid homomorphism
  `pi : MulAut (HeisenbergGroup p) →* ((ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))`
  characterized on coordinates by `pi p φ (g.a, g.b) = ((φ g).a, (φ g).b)`.
* For odd prime `p` (`p ≠ 2`), a genuine monoid-homomorphism section
  `lift : ((ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) →* MulAut (HeisenbergGroup p)`
  built via the centered coordinate `w = c - a * b / 2` and the explicit 2D pair-basis determinant,
  satisfying `pi p (lift p hodd α) = α` and proving `Function.Surjective (pi p)`.
* Explicit isomorphism `(pi p).ker ≃* Multiplicative (ZMod p × ZMod p)`, yielding:
  `Nat.card (pi p).ker = p ^ 2`, `IsPGroup p (pi p).ker`, `Monoid.exponent (pi p).ker = p`,
  pointwise fixation of the center, and non-existence of order-`x` elements in `(pi p).ker`
  for every `x ≠ 1, p` (in particular every prime `x ≠ p`).
-/

namespace Kourovka1599.HeisenbergPlane

open P3Group P3Group.HeisenbergGroup

/-- The two-dimensional vector space `(ZMod p) × (ZMod p)` over `ZMod p`. -/
abbrev Plane (p : ℕ) := ZMod p × ZMod p

/-- The vendored model `Kourovka1599.P3.oddModels p 3` has carrier `P3Group.HeisenbergGroup p`. -/
theorem oddModels_three_eq (p : ℕ) [Fact p.Prime] :
    (Kourovka1599.P3.oddModels p 3 : Type) = HeisenbergGroup p := rfl

/-- Definitional group isomorphism between `Kourovka1599.P3.oddModels p 3` and
`P3Group.HeisenbergGroup p`. -/
noncomputable def oddModels_three_mulEquiv (p : ℕ) [Fact p.Prime] :
    Kourovka1599.P3.oddModels p 3 ≃* HeisenbergGroup p :=
  MulEquiv.refl _

section Coordinates

variable {p : ℕ}

@[simp] theorem mul_a (x y : HeisenbergGroup p) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : HeisenbergGroup p) : (x * y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : HeisenbergGroup p) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] theorem one_a : (1 : HeisenbergGroup p).a = 0 := rfl
@[simp] theorem one_b : (1 : HeisenbergGroup p).b = 0 := rfl
@[simp] theorem one_c : (1 : HeisenbergGroup p).c = 0 := rfl
@[simp] theorem inv_a (x : HeisenbergGroup p) : x⁻¹.a = -x.a := rfl
@[simp] theorem inv_b (x : HeisenbergGroup p) : x⁻¹.b = -x.b := rfl
@[simp] theorem inv_c (x : HeisenbergGroup p) : x⁻¹.c = -x.c + x.a * x.b := rfl

/-- Explicit commutator formula in `HeisenbergGroup p`. -/
theorem commutator_eq (x y : HeisenbergGroup p) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, 0, x.a * y.b - x.b * y.a⟩ := by
  ext
  · simp
  · simp
  · simp; ring

/-- Decomposition of any element into a horizontal factor and a central factor. -/
theorem decomp (g : HeisenbergGroup p) :
    g = (⟨g.a, g.b, 0⟩ : HeisenbergGroup p) * ⟨0, 0, g.c⟩ := by
  ext <;> simp

/-- Powers of a central element `⟨0, 0, c⟩`. -/
theorem central_pow (c : ZMod p) (n : ℕ) :
    (⟨0, 0, c⟩ : HeisenbergGroup p) ^ n = ⟨0, 0, (n : ZMod p) * c⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp
    · simp
    · simp [Nat.cast_succ, add_mul]

/-- Powers of the horizontal basis generator `⟨1, 0, 0⟩`. -/
theorem genX_pow (n : ℕ) :
    (⟨1, 0, 0⟩ : HeisenbergGroup p) ^ n = ⟨(n : ZMod p), 0, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [Nat.cast_succ]

/-- Powers of the horizontal basis generator `⟨0, 1, 0⟩`. -/
theorem genY_pow (n : ℕ) :
    (⟨0, 1, 0⟩ : HeisenbergGroup p) ^ n = ⟨0, (n : ZMod p), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [Nat.cast_succ]

end Coordinates

section CenterAndQuotient

variable (p : ℕ)

/-- The center of `HeisenbergGroup p` consists exactly of elements with `a = 0` and `b = 0`. -/
theorem mem_center_iff (g : HeisenbergGroup p) :
    g ∈ Subgroup.center (HeisenbergGroup p) ↔ g.a = 0 ∧ g.b = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hg
    have h1 := congrArg HeisenbergGroup.c (hg ⟨1, 0, 0⟩)
    have h2 := congrArg HeisenbergGroup.c (hg ⟨0, 1, 0⟩)
    simp only [mul_c, mul_one, one_mul, zero_add, add_zero, zero_mul, mul_zero] at h1 h2
    refine ⟨?_, ?_⟩
    · have : g.a = (g.c + g.a) - g.c := by ring
      rw [this, ← h2, sub_self]
    · have : g.b = (g.c + g.b) - g.c := by ring
      rw [this, h1, sub_self]
  · rintro ⟨ha, hb⟩ h
    ext
    · simp [ha]
    · simp [hb]
    · simp [ha, hb, add_comm]

/-- Explicit isomorphism between the center of `HeisenbergGroup p` and `Multiplicative (ZMod p)`. -/
def centerEquiv : Subgroup.center (HeisenbergGroup p) ≃* Multiplicative (ZMod p) where
  toFun z := Multiplicative.ofAdd z.1.c
  invFun c := ⟨⟨0, 0, Multiplicative.toAdd c⟩, (mem_center_iff p _).mpr ⟨rfl, rfl⟩⟩
  left_inv z := by
    obtain ⟨⟨a, b, c⟩, hz⟩ := z
    obtain ⟨ha, hb⟩ := (mem_center_iff p _).mp hz
    subst ha; subst hb
    rfl
  right_inv _ := rfl
  map_mul' x y := by
    obtain ⟨hx, _⟩ := (mem_center_iff p x.1).mp x.2
    show Multiplicative.ofAdd (x.1.c + y.1.c + x.1.a * y.1.b) =
      Multiplicative.ofAdd (x.1.c + y.1.c)
    simp [hx]

/-- The center of `HeisenbergGroup p` has order `p`. -/
theorem card_center [Fact p.Prime] :
    Nat.card (Subgroup.center (HeisenbergGroup p)) = p := by
  rw [Nat.card_congr (centerEquiv p).toEquiv]
  change Nat.card (ZMod p) = p
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- Coordinate projection `HeisenbergGroup p →* Multiplicative (ZMod p × ZMod p)`. -/
def proj : HeisenbergGroup p →* Multiplicative (Plane p) where
  toFun g := Multiplicative.ofAdd (g.a, g.b)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem proj_surjective : Function.Surjective (proj p) := fun v =>
  ⟨⟨(Multiplicative.toAdd v).1, (Multiplicative.toAdd v).2, 0⟩, rfl⟩

/-- The kernel of the coordinate projection is exactly the center. -/
theorem ker_proj : (proj p).ker = Subgroup.center (HeisenbergGroup p) := by
  ext g
  rw [MonoidHom.mem_ker, mem_center_iff]
  change Multiplicative.ofAdd (g.a, g.b) = Multiplicative.ofAdd (0, 0) ↔ g.a = 0 ∧ g.b = 0
  simp [Prod.ext_iff]

/-- Explicit isomorphism between `HeisenbergGroup p ⧸ center` and the plane
`Multiplicative (ZMod p × ZMod p)`. -/
noncomputable def quotientCenterEquiv :
    (HeisenbergGroup p ⧸ Subgroup.center (HeisenbergGroup p)) ≃* Multiplicative (Plane p) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_proj p).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (proj p) (proj_surjective p))

@[simp] theorem quotientCenterEquiv_mk (g : HeisenbergGroup p) :
    quotientCenterEquiv p (QuotientGroup.mk g) = Multiplicative.ofAdd (g.a, g.b) := rfl

/-- The quotient plane has dimension `2` over `ZMod p`. -/
theorem finrank_plane [Fact p.Prime] : Module.finrank (ZMod p) (Plane p) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

end CenterAndQuotient

section PlaneAction

variable (p : ℕ) [hp : Fact p.Prime]

private theorem mulAut_center_mem (φ : MulAut (HeisenbergGroup p)) (c : ZMod p) :
    φ ⟨0, 0, c⟩ ∈ Subgroup.center (HeisenbergGroup p) := by
  have hmem : (⟨0, 0, c⟩ : HeisenbergGroup p) ∈ Subgroup.center (HeisenbergGroup p) :=
    (mem_center_iff p _).mpr ⟨rfl, rfl⟩
  rw [Subgroup.mem_center_iff] at hmem ⊢
  intro h
  have := congrArg φ (hmem (φ.symm h))
  simpa using this

private theorem mulAut_center_ab (φ : MulAut (HeisenbergGroup p)) (c : ZMod p) :
    (φ ⟨0, 0, c⟩).a = 0 ∧ (φ ⟨0, 0, c⟩).b = 0 :=
  (mem_center_iff p _).mp (mulAut_center_mem p φ c)

/-- Underlying function of the induced plane automorphism on `ZMod p × ZMod p`. -/
def piFun (φ : MulAut (HeisenbergGroup p)) (v : Plane p) : Plane p :=
  ((φ ⟨v.1, v.2, 0⟩).a, (φ ⟨v.1, v.2, 0⟩).b)

/-- Characterization of `piFun` on any element of `HeisenbergGroup p`. -/
theorem piFun_proj (φ : MulAut (HeisenbergGroup p)) (g : HeisenbergGroup p) :
    piFun p φ (g.a, g.b) = ((φ g).a, (φ g).b) := by
  have hdec := congrArg φ (decomp g)
  rw [map_mul] at hdec
  obtain ⟨ha, hb⟩ := mulAut_center_ab p φ g.c
  unfold piFun
  ext
  · change (φ ⟨g.a, g.b, 0⟩).a = (φ g).a
    rw [hdec, mul_a, ha, add_zero]
  · change (φ ⟨g.a, g.b, 0⟩).b = (φ g).b
    rw [hdec, mul_b, hb, add_zero]

private theorem piFun_add (φ : MulAut (HeisenbergGroup p)) (u v : Plane p) :
    piFun p φ (u + v) = piFun p φ u + piFun p φ v := by
  have hprod : ((⟨u.1, u.2, 0⟩ : HeisenbergGroup p) * ⟨v.1, v.2, 0⟩).a = u.1 + v.1 ∧
      ((⟨u.1, u.2, 0⟩ : HeisenbergGroup p) * ⟨v.1, v.2, 0⟩).b = u.2 + v.2 := ⟨rfl, rfl⟩
  have h := piFun_proj p φ (⟨u.1, u.2, 0⟩ * ⟨v.1, v.2, 0⟩)
  rw [hprod.1, hprod.2, map_mul] at h
  change piFun p φ (u.1 + v.1, u.2 + v.2) = _
  rw [h]
  rfl

private theorem piFun_zero (φ : MulAut (HeisenbergGroup p)) :
    piFun p φ 0 = 0 := by
  have h := piFun_proj p φ 1
  rw [map_one] at h
  exact h

private theorem piFun_nsmul (φ : MulAut (HeisenbergGroup p)) (n : ℕ) (v : Plane p) :
    piFun p φ (n • v) = n • piFun p φ v := by
  induction n with
  | zero => simp [piFun_zero]
  | succ n ih => rw [succ_nsmul, piFun_add, ih, succ_nsmul]

private theorem piFun_smul (φ : MulAut (HeisenbergGroup p)) (r : ZMod p) (v : Plane p) :
    piFun p φ (r • v) = r • piFun p φ v := by
  have hval : r • v = r.val • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hval' : r • piFun p φ v = r.val • piFun p φ v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [hval, hval', piFun_nsmul]

private theorem piFun_comp (φ ψ : MulAut (HeisenbergGroup p)) (v : Plane p) :
    piFun p (φ * ψ) v = piFun p φ (piFun p ψ v) := by
  have h1 := piFun_proj p φ (ψ ⟨v.1, v.2, 0⟩)
  exact h1.symm

private theorem piFun_one (v : Plane p) :
    piFun p 1 v = v := by
  rcases v with ⟨a, b⟩
  rfl

/-- The `ZMod p`-linear automorphism of the plane induced by `φ : MulAut (HeisenbergGroup p)`. -/
def piEquiv (φ : MulAut (HeisenbergGroup p)) : Plane p ≃ₗ[ZMod p] Plane p where
  toFun := piFun p φ
  map_add' := piFun_add p φ
  map_smul' := piFun_smul p φ
  invFun := piFun p φ⁻¹
  left_inv v := by
    rw [← piFun_comp, inv_mul_cancel, piFun_one]
  right_inv v := by
    rw [← piFun_comp, mul_inv_cancel, piFun_one]

/-- The actual monoid homomorphism `MulAut (HeisenbergGroup p) →* GL(2, ZMod p)`
(represented as `(ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)`). -/
def pi : MulAut (HeisenbergGroup p) →* (Plane p ≃ₗ[ZMod p] Plane p) where
  toFun := piEquiv p
  map_one' := by
    ext v <;> rfl
  map_mul' φ ψ := by
    ext v
    · exact congrArg Prod.fst (piFun_comp p φ ψ v)
    · exact congrArg Prod.snd (piFun_comp p φ ψ v)

/-- Coordinate characterization of `pi`: `pi p φ (g.a, g.b) = ((φ g).a, (φ g).b)`. -/
theorem pi_apply (φ : MulAut (HeisenbergGroup p)) (g : HeisenbergGroup p) :
    pi p φ (g.a, g.b) = ((φ g).a, (φ g).b) :=
  piFun_proj p φ g

/-- Intertwining of `pi` with the coordinate projection `proj`. -/
theorem pi_intertwine_proj (φ : MulAut (HeisenbergGroup p)) (g : HeisenbergGroup p) :
    proj p (φ g) = Multiplicative.ofAdd (pi p φ (Multiplicative.toAdd (proj p g))) := by
  change Multiplicative.ofAdd ((φ g).a, (φ g).b) = Multiplicative.ofAdd (pi p φ (g.a, g.b))
  rw [pi_apply]

end PlaneAction

section SurjectivityAndLift

variable (p : ℕ) [hp : Fact p.Prime]

/-- Standard alternating bilinear form on `ZMod p × ZMod p`: `ω((a, b), (a', b')) = a * b' - b * a'`. -/
def altForm (u v : Plane p) : ZMod p :=
  u.1 * v.2 - u.2 * v.1

/-- Explicit pair-basis determinant of a linear automorphism of `ZMod p × ZMod p`. -/
def det2 (α : Plane p ≃ₗ[ZMod p] Plane p) : ZMod p :=
  altForm p (α (1, 0)) (α (0, 1))

private theorem plane_decomp (v : Plane p) :
    v = v.1 • ((1, 0) : Plane p) + v.2 • ((0, 1) : Plane p) := by
  ext <;> simp

private theorem linearEquiv_apply_decomp (α : Plane p ≃ₗ[ZMod p] Plane p) (v : Plane p) :
    α v = (v.1 * (α (1, 0)).1 + v.2 * (α (0, 1)).1,
           v.1 * (α (1, 0)).2 + v.2 * (α (0, 1)).2) := by
  conv_lhs => rw [plane_decomp p v]
  rw [map_add, map_smul, map_smul]
  rfl

/-- Determinant identity for the 2-dimensional alternating form. -/
theorem altForm_map (α : Plane p ≃ₗ[ZMod p] Plane p) (u v : Plane p) :
    altForm p (α u) (α v) = det2 p α * altForm p u v := by
  rw [linearEquiv_apply_decomp p α u, linearEquiv_apply_decomp p α v]
  dsimp only [det2, altForm]
  ring

theorem det2_one : det2 p (1 : Plane p ≃ₗ[ZMod p] Plane p) = 1 := by
  dsimp only [det2, altForm]
  change (1 : ZMod p) * 1 - 0 * 0 = 1
  ring

theorem det2_mul (α β : Plane p ≃ₗ[ZMod p] Plane p) :
    det2 p (α * β) = det2 p α * det2 p β := by
  unfold det2
  change altForm p (α (β (1, 0))) (α (β (0, 1))) = _
  rw [altForm_map]
  rfl

theorem det2_inv_mul (α : Plane p ≃ₗ[ZMod p] Plane p) :
    det2 p α⁻¹ * det2 p α = 1 := by
  rw [← det2_mul, inv_mul_cancel, det2_one]

theorem det2_mul_inv (α : Plane p ≃ₗ[ZMod p] Plane p) :
    det2 p α * det2 p α⁻¹ = 1 := by
  rw [← det2_mul, mul_inv_cancel, det2_one]

theorem ne_two_of_three_lt {p : ℕ} (hp3 : 3 < p) : p ≠ 2 := by omega

theorem two_ne_zero_zmod (hodd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h2 : 2 ≤ p := hp.out.two_le
  exact hodd (by omega)

theorem two_mul_inv_zmod (hodd : p ≠ 2) : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
  mul_inv_cancel₀ (two_ne_zero_zmod p hodd)

/-- Centered coordinate `w = c - a * b * 2⁻¹`. -/
def centered (g : HeisenbergGroup p) : ZMod p :=
  g.c - g.a * g.b * (2 : ZMod p)⁻¹

/-- Multiplication law in the centered coordinate `w`. -/
theorem centered_mul (hodd : p ≠ 2) (x y : HeisenbergGroup p) :
    centered p (x * y) =
      centered p x + centered p y + altForm p (x.a, x.b) (y.a, y.b) * (2 : ZMod p)⁻¹ := by
  have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := two_mul_inv_zmod p hodd
  unfold centered altForm
  simp only [mul_a, mul_b, mul_c]
  have hkey : x.a * y.b = (2 : ZMod p) * (2 : ZMod p)⁻¹ * (x.a * y.b) := by rw [h2, one_mul]
  calc
    x.c + y.c + x.a * y.b - (x.a + y.a) * (x.b + y.b) * (2 : ZMod p)⁻¹
      = x.c + y.c + (2 : ZMod p) * (2 : ZMod p)⁻¹ * (x.a * y.b) -
          (x.a + y.a) * (x.b + y.b) * (2 : ZMod p)⁻¹ := by rw [← hkey]
    _ = (x.c - x.a * x.b * (2 : ZMod p)⁻¹) + (y.c - y.a * y.b * (2 : ZMod p)⁻¹) +
          (x.a * y.b - x.b * y.a) * (2 : ZMod p)⁻¹ := by ring

/-- Explicit coordinate formula lifting `α : Plane p ≃ₗ[ZMod p] Plane p` to `HeisenbergGroup p`,
via `(v, w) ↦ (α v, det2 α * w)` converted back to vendor coordinates `(a, b, c)`. -/
def liftFun (α : Plane p ≃ₗ[ZMod p] Plane p) (g : HeisenbergGroup p) : HeisenbergGroup p :=
  let v := α (g.a, g.b)
  ⟨v.1, v.2, det2 p α * centered p g + v.1 * v.2 * (2 : ZMod p)⁻¹⟩

theorem centered_liftFun (α : Plane p ≃ₗ[ZMod p] Plane p) (g : HeisenbergGroup p) :
    centered p (liftFun p α g) = det2 p α * centered p g := by
  dsimp only [centered, liftFun]
  ring

theorem liftFun_mul (hodd : p ≠ 2) (α : Plane p ≃ₗ[ZMod p] Plane p)
    (x y : HeisenbergGroup p) :
    liftFun p α (x * y) = liftFun p α x * liftFun p α y := by
  have hadd : α (x.a + y.a, x.b + y.b) = α (x.a, x.b) + α (y.a, y.b) :=
    map_add α (x.a, x.b) (y.a, y.b)
  ext
  · exact congrArg Prod.fst hadd
  · exact congrArg Prod.snd hadd
  · have hcent : centered p (liftFun p α (x * y)) = centered p (liftFun p α x * liftFun p α y) := by
      rw [centered_liftFun, centered_mul p hodd x y, centered_mul p hodd (liftFun p α x) (liftFun p α y),
        centered_liftFun, centered_liftFun]
      change det2 p α * (centered p x + centered p y + altForm p (x.a, x.b) (y.a, y.b) * (2 : ZMod p)⁻¹) =
        det2 p α * centered p x + det2 p α * centered p y +
          altForm p (α (x.a, x.b)) (α (y.a, y.b)) * (2 : ZMod p)⁻¹
      rw [altForm_map]
      ring
    unfold centered at hcent
    have ha : (liftFun p α (x * y)).a = (liftFun p α x * liftFun p α y).a :=
      congrArg Prod.fst hadd
    have hb : (liftFun p α (x * y)).b = (liftFun p α x * liftFun p α y).b :=
      congrArg Prod.snd hadd
    rw [ha, hb] at hcent
    exact sub_left_inj.mp hcent

theorem liftFun_one (g : HeisenbergGroup p) : liftFun p 1 g = g := by
  ext
  · rfl
  · rfl
  · unfold liftFun centered
    rw [det2_one]
    change 1 * (g.c - g.a * g.b * (2 : ZMod p)⁻¹) + g.a * g.b * (2 : ZMod p)⁻¹ = g.c
    ring

theorem liftFun_comp (α β : Plane p ≃ₗ[ZMod p] Plane p) (g : HeisenbergGroup p) :
    liftFun p (α * β) g = liftFun p α (liftFun p β g) := by
  ext
  · rfl
  · rfl
  · unfold liftFun
    dsimp only
    rw [det2_mul]
    have hc : centered p ⟨(β (g.a, g.b)).1, (β (g.a, g.b)).2,
        det2 p β * centered p g + (β (g.a, g.b)).1 * (β (g.a, g.b)).2 * (2 : ZMod p)⁻¹⟩ =
        det2 p β * centered p g := by
      unfold centered; dsimp only; ring
    rw [hc]
    change det2 p α * det2 p β * centered p g + (α (β (g.a, g.b))).1 * (α (β (g.a, g.b))).2 * (2 : ZMod p)⁻¹ =
      det2 p α * (det2 p β * centered p g) + (α (β (g.a, g.b))).1 * (α (β (g.a, g.b))).2 * (2 : ZMod p)⁻¹
    ring

/-- The lifted group automorphism of `HeisenbergGroup p` for a given plane automorphism `α`. -/
def liftAut (hodd : p ≠ 2) (α : Plane p ≃ₗ[ZMod p] Plane p) : MulAut (HeisenbergGroup p) where
  toFun := liftFun p α
  invFun := liftFun p α⁻¹
  left_inv g := by rw [← liftFun_comp, inv_mul_cancel, liftFun_one]
  right_inv g := by rw [← liftFun_comp, mul_inv_cancel, liftFun_one]
  map_mul' := liftFun_mul p hodd α

/-- Genuine monoid-homomorphism section `(Plane p ≃ₗ[ZMod p] Plane p) →* MulAut (HeisenbergGroup p)`
for every odd prime `p`. -/
def lift (hodd : p ≠ 2) : (Plane p ≃ₗ[ZMod p] Plane p) →* MulAut (HeisenbergGroup p) where
  toFun := liftAut p hodd
  map_one' := by
    apply MulEquiv.ext
    intro g
    exact liftFun_one p g
  map_mul' α β := by
    apply MulEquiv.ext
    intro g
    exact liftFun_comp p α β g

/-- `lift` is a right inverse to `pi`. -/
theorem pi_lift (hodd : p ≠ 2) (α : Plane p ≃ₗ[ZMod p] Plane p) :
    pi p (lift p hodd α) = α := by
  ext v <;> rfl

/-- Section identity `pi ∘ lift = id`. -/
theorem pi_comp_lift (hodd : p ≠ 2) :
    (pi p).comp (lift p hodd) = MonoidHom.id _ := by
  ext α v <;> rfl

/-- `pi` is surjective for every odd prime `p` (in particular every prime `p > 3`). -/
theorem pi_surjective (hodd : p ≠ 2) : Function.Surjective (pi p) := fun α =>
  ⟨lift p hodd α, pi_lift p hodd α⟩

end SurjectivityAndLift

section KernelStructure

variable (p : ℕ) [hp : Fact p.Prime]

theorem ker_apply_a {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker)
    (g : HeisenbergGroup p) : (φ g).a = g.a := by
  have h := pi_apply p φ g
  rw [MonoidHom.mem_ker.mp hφ] at h
  exact (congrArg Prod.fst h).symm

theorem ker_apply_b {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker)
    (g : HeisenbergGroup p) : (φ g).b = g.b := by
  have h := pi_apply p φ g
  rw [MonoidHom.mem_ker.mp hφ] at h
  exact (congrArg Prod.snd h).symm

/-- Every element of `(pi p).ker` fixes the central generator `⟨0, 0, 1⟩`,
deduced from the commutator of the two basis generators `⟨1, 0, 0⟩` and `⟨0, 1, 0⟩`. -/
theorem ker_fixes_center_gen {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker) :
    φ ⟨0, 0, 1⟩ = ⟨0, 0, 1⟩ := by
  let x : HeisenbergGroup p := ⟨1, 0, 0⟩
  let y : HeisenbergGroup p := ⟨0, 1, 0⟩
  have hcomm : x * y * x⁻¹ * y⁻¹ = ⟨0, 0, 1⟩ := by
    rw [commutator_eq]; ext <;> simp [x, y]
  rw [← hcomm, map_mul, map_mul, map_mul, map_inv, map_inv, commutator_eq]
  rw [ker_apply_a p hφ x, ker_apply_b p hφ y, ker_apply_b p hφ x, ker_apply_a p hφ y]
  ext <;> simp [x, y]

/-- Every element of `(pi p).ker` fixes every central element `⟨0, 0, c⟩`. -/
theorem ker_fixes_center {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker)
    (c : ZMod p) : φ ⟨0, 0, c⟩ = ⟨0, 0, c⟩ := by
  have hpow : (⟨0, 0, c⟩ : HeisenbergGroup p) = (⟨0, 0, 1⟩ : HeisenbergGroup p) ^ c.val := by
    rw [central_pow, mul_one, ZMod.natCast_zmod_val]
  rw [hpow, map_pow, ker_fixes_center_gen p hφ]

/-- Every element of `(pi p).ker` fixes `Subgroup.center (HeisenbergGroup p)` pointwise. -/
theorem ker_fixes_center_mem {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker)
    (z : HeisenbergGroup p) (hz : z ∈ Subgroup.center (HeisenbergGroup p)) : φ z = z := by
  obtain ⟨ha, hb⟩ := (mem_center_iff p z).mp hz
  have hzeq : z = ⟨0, 0, z.c⟩ := by ext <;> simp [ha, hb]
  rw [hzeq, ker_fixes_center p hφ]

/-- The additive translation functional `ℓ(g) = (φ g).c - g.c` associated to `φ ∈ (pi p).ker`. -/
def kerShift (φ : MulAut (HeisenbergGroup p)) (g : HeisenbergGroup p) : ZMod p :=
  (φ g).c - g.c

theorem kerShift_mul {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker)
    (x y : HeisenbergGroup p) :
    kerShift p φ (x * y) = kerShift p φ x + kerShift p φ y := by
  unfold kerShift
  rw [map_mul, mul_c, mul_c, ker_apply_a p hφ x, ker_apply_b p hφ y]
  ring

theorem kerShift_pow {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker)
    (x : HeisenbergGroup p) (n : ℕ) :
    kerShift p φ (x ^ n) = (n : ZMod p) * kerShift p φ x := by
  induction n with
  | zero =>
    unfold kerShift
    rw [pow_zero, map_one, Nat.cast_zero, zero_mul, sub_self]
  | succ n ih =>
    rw [pow_succ, kerShift_mul p hφ, ih, Nat.cast_succ, add_mul, one_mul]

/-- Explicit translation formula for any `φ ∈ (pi p).ker`:
`(φ g).c = g.c + u * g.a + v * g.b`, where `u = (φ ⟨1, 0, 0⟩).c` and `v = (φ ⟨0, 1, 0⟩).c`. -/
theorem ker_apply_c {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker)
    (g : HeisenbergGroup p) :
    (φ g).c = g.c + (φ ⟨1, 0, 0⟩).c * g.a + (φ ⟨0, 1, 0⟩).c * g.b := by
  have hdecomp : g = ((⟨1, 0, 0⟩ : HeisenbergGroup p) ^ g.a.val) *
      ((⟨0, 1, 0⟩ : HeisenbergGroup p) ^ g.b.val) * ⟨0, 0, g.c - g.a * g.b⟩ := by
    rw [genX_pow, genY_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ext
    · simp
    · simp
    · simp
  have hshift : kerShift p φ g = (φ ⟨1, 0, 0⟩).c * g.a + (φ ⟨0, 1, 0⟩).c * g.b := by
    conv_lhs => rw [hdecomp]
    rw [kerShift_mul p hφ, kerShift_mul p hφ, kerShift_pow p hφ, kerShift_pow p hφ]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hcent : kerShift p φ ⟨0, 0, g.c - g.a * g.b⟩ = 0 := by
      unfold kerShift
      rw [ker_fixes_center p hφ, sub_self]
    have h1 : kerShift p φ ⟨1, 0, 0⟩ = (φ ⟨1, 0, 0⟩).c := by
      unfold kerShift; simp
    have h2 : kerShift p φ ⟨0, 1, 0⟩ = (φ ⟨0, 1, 0⟩).c := by
      unfold kerShift; simp
    rw [hcent, h1, h2, add_zero]
    ring
  unfold kerShift at hshift
  calc
    (φ g).c = g.c + ((φ g).c - g.c) := by ring
    _ = g.c + ((φ ⟨1, 0, 0⟩).c * g.a + (φ ⟨0, 1, 0⟩).c * g.b) := by rw [hshift]
    _ = g.c + (φ ⟨1, 0, 0⟩).c * g.a + (φ ⟨0, 1, 0⟩).c * g.b := by ring

/-- Explicit translation automorphism `⟨a, b, c⟩ ↦ ⟨a, b, c + u * a + v * b⟩` in `(pi p).ker`. -/
def transAut (u v : ZMod p) : MulAut (HeisenbergGroup p) where
  toFun g := ⟨g.a, g.b, g.c + u * g.a + v * g.b⟩
  invFun g := ⟨g.a, g.b, g.c + (-u) * g.a + (-v) * g.b⟩
  left_inv g := by ext; · simp
                   · simp
                   · simp; ring
  right_inv g := by ext; · simp
                    · simp
                    · simp; ring
  map_mul' x y := by ext; · simp
                     · simp
                     · simp; ring

theorem transAut_mem_ker (u v : ZMod p) : transAut p u v ∈ (pi p).ker := by
  rw [MonoidHom.mem_ker]
  ext w <;> rfl

/-- Explicit group isomorphism `(pi p).ker ≃* Multiplicative (ZMod p × ZMod p)`. -/
def kerEquiv : (pi p).ker ≃* Multiplicative (Plane p) where
  toFun φ := Multiplicative.ofAdd ((φ.1 ⟨1, 0, 0⟩).c, (φ.1 ⟨0, 1, 0⟩).c)
  invFun w := ⟨transAut p (Multiplicative.toAdd w).1 (Multiplicative.toAdd w).2,
    transAut_mem_ker p _ _⟩
  left_inv φ := by
    apply Subtype.ext
    ext g
    · exact (ker_apply_a p φ.2 g).symm
    · exact (ker_apply_b p φ.2 g).symm
    · exact (ker_apply_c p φ.2 g).symm
  right_inv w := by
    rcases w with ⟨u, v⟩
    change Multiplicative.ofAdd ((0 + u * 1 + v * 0, 0 + u * 0 + v * 1) : Plane p) =
      Multiplicative.ofAdd (u, v)
    simp
  map_mul' φ ψ := by
    change Multiplicative.ofAdd (((φ.1 (ψ.1 ⟨1, 0, 0⟩)).c, (φ.1 (ψ.1 ⟨0, 1, 0⟩)).c) : Plane p) =
      Multiplicative.ofAdd (((φ.1 ⟨1, 0, 0⟩).c + (ψ.1 ⟨1, 0, 0⟩).c,
        (φ.1 ⟨0, 1, 0⟩).c + (ψ.1 ⟨0, 1, 0⟩).c) : Plane p)
    have h1 := ker_apply_c p φ.2 (ψ.1 ⟨1, 0, 0⟩)
    have h2 := ker_apply_c p φ.2 (ψ.1 ⟨0, 1, 0⟩)
    rw [ker_apply_a p ψ.2 ⟨1, 0, 0⟩, ker_apply_b p ψ.2 ⟨1, 0, 0⟩] at h1
    rw [ker_apply_a p ψ.2 ⟨0, 1, 0⟩, ker_apply_b p ψ.2 ⟨0, 1, 0⟩] at h2
    congr 1
    ext
    · rw [h1]; ring
    · rw [h2]; ring

/-- Every element of `(pi p).ker` has `p`-th power equal to `1`. -/
theorem ker_pow_p {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker) :
    φ ^ p = 1 := by
  have hsub : (⟨φ, hφ⟩ : (pi p).ker) ^ p = 1 := by
    apply (kerEquiv p).injective
    rw [map_pow, map_one]
    change Multiplicative.ofAdd (p • (((φ ⟨1, 0, 0⟩).c, (φ ⟨0, 1, 0⟩).c) : Plane p)) =
      Multiplicative.ofAdd (0 : Plane p)
    congr 1
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  exact congrArg Subtype.val hsub

/-- Exact cardinality of the automorphism kernel: `Nat.card (pi p).ker = p ^ 2`. -/
theorem card_ker : Nat.card (pi p).ker = p ^ 2 := by
  rw [Nat.card_congr (kerEquiv p).toEquiv]
  change Nat.card (ZMod p × ZMod p) = p ^ 2
  rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, sq]

/-- The automorphism kernel `(pi p).ker` is a `p`-group. -/
theorem ker_isPGroup : IsPGroup p (pi p).ker := by
  rw [IsPGroup.iff_card]
  exact ⟨2, card_ker p⟩

/-- The automorphism kernel `(pi p).ker` has exponent `p`. -/
theorem ker_exponent : Monoid.exponent (pi p).ker = p := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro φ
    exact Subtype.ext (ker_pow_p p φ.2)
  · let τ : (pi p).ker := ⟨transAut p 1 0, transAut_mem_ker p 1 0⟩
    have hτne : τ ≠ 1 := by
      intro h
      have hc := congrArg (fun f : (pi p).ker => (f.1 ⟨1, 0, 0⟩).c) h
      change (0 : ZMod p) + 1 * 1 + 0 * 0 = 0 at hc
      simp at hc
    have hpow : τ ^ p = 1 := Subtype.ext (ker_pow_p p τ.2)
    have hord : orderOf τ = p := orderOf_eq_prime hpow hτne
    calc p = orderOf τ := hord.symm
      _ ∣ Monoid.exponent (pi p).ker := Monoid.order_dvd_exponent τ

/-- Every element of `(pi p).ker` has order `1` or `p`. -/
theorem orderOf_mem_ker {φ : MulAut (HeisenbergGroup p)} (hφ : φ ∈ (pi p).ker) :
    orderOf φ = 1 ∨ orderOf φ = p :=
  (hp.out.eq_one_or_self_of_dvd (orderOf φ) (orderOf_dvd_of_pow_eq_one (ker_pow_p p hφ)))

/-- No element of order `x ≠ 1, p` lies in `(pi p).ker`. -/
theorem not_mem_ker_of_orderOf_ne_p {x : ℕ} (hx1 : x ≠ 1) (hxp : x ≠ p)
    (φ : MulAut (HeisenbergGroup p)) (hord : orderOf φ = x) :
    φ ∉ (pi p).ker := by
  intro hker
  rcases orderOf_mem_ker p hker with h1 | hp'
  · exact hx1 (hord.symm.trans h1)
  · exact hxp (hord.symm.trans hp')

/-- In particular, no element of prime order `x ≠ p` lies in `(pi p).ker`. -/
theorem not_mem_ker_of_prime_orderOf {x : ℕ} (hx : x.Prime) (hxp : x ≠ p)
    (φ : MulAut (HeisenbergGroup p)) (hord : orderOf φ = x) :
    φ ∉ (pi p).ker :=
  not_mem_ker_of_orderOf_ne_p p hx.ne_one hxp φ hord

/-- Direct hook to `Kourovka1599.SeriesAction`: an order-`x` automorphism of `HeisenbergGroup p`
with prime `x ∤ p * (p - 1)` has no nonzero fixed vector on the quotient plane. -/
theorem fixed_eq_zero_of_orderOf_mulAut {x : ℕ} (hx : x.Prime)
    (hndvd : ¬ x ∣ p * (p - 1))
    (φ : MulAut (HeisenbergGroup p)) (hord : orderOf φ = x)
    (v : Plane p) (hv : pi p φ v = v) : v = 0 := by
  have hxp : x ≠ p := by
    intro h
    exact hndvd (h ▸ dvd_mul_right p (p - 1))
  exact Kourovka1599.SeriesAction.free_of_no_prime_order_in_ker hx hndvd (finrank_plane p)
    (pi p) (not_mem_ker_of_prime_orderOf p hx hxp) φ hord v hv

end KernelStructure

end Kourovka1599.HeisenbergPlane
