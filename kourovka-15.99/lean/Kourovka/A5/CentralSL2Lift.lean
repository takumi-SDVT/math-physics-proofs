import Kourovka.A5.CentralModels
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Order-Preserving `SL(2, ZMod p)` Lifts to Central Models `I.C0` and `I.E0`

For a prime `p > 3` and any `Row p Z` with `A = 0`, `B = 0`, and `Nat.card Z = p^2`,
we construct the concrete Heisenberg-type group `Heis r` on `Plane p × Z` with
multiplication `(v, z) * (w, t) = (v + w, z + t + iota r (half p * det2 v w))`.
Using `Row.recognizeTuple`, we obtain an actual `MulEquiv` `r.G ≃* Heis r`,
transport the faithful center-fixing action of `SL(2, ZMod p)` on `Heis r` to
an injective homomorphism `SL(2, ZMod p) →* MulAut r.G`, and specialize to
`IModel p .C0` and `IModel p .E0`.
-/

namespace Kourovka.A5.CentralSL2Lift

open Kourovka.A5.CentralModels Multiplicative

noncomputable section

section Arithmetic

theorem odd_of_prime_gt_three {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) : Odd p :=
  hp.odd_of_ne_two (by omega)

theorem two_coprime_of_prime_gt_three {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    Nat.Coprime 2 p := by
  obtain ⟨k, hk⟩ := odd_of_prime_gt_three hp h3
  rw [hk]
  simp

def half (p : ℕ) : ZMod p := (2 : ZMod p)⁻¹

theorem half_add_half {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    half p + half p = 1 := by
  unfold half
  rw [← two_mul]
  simpa using ZMod.coe_mul_inv_eq_one 2 (two_coprime_of_prime_gt_three hp h3)

end Arithmetic

section Iota

variable {p : ℕ} {Z : Type} [AddCommGroup Z]

/-- Additive homomorphism `ZMod p →+ Z` sending `1 ↦ r.c`, built via `ZMod.lift`. -/
def iota [NeZero p] (r : Row p Z) : ZMod p →+ Z :=
  ZMod.lift p ⟨zmultiplesHom Z r.c, by
    change (p : ℤ) • r.c = 0
    rw [natCast_zsmul]
    exact r.kill⟩

@[simp] theorem iota_one [NeZero p] (r : Row p Z) : iota r 1 = r.c := by
  have h : (1 : ZMod p) = ((1 : ℤ) : ZMod p) := by simp
  rw [h, iota, ZMod.lift_coe]
  simp

end Iota

section PlaneDet

variable {p : ℕ}

/-- Alternating bilinear determinant form on `Plane p = ZMod p × ZMod p`. -/
def det2 (v w : Plane p) : ZMod p := v.1 * w.2 - v.2 * w.1

theorem det2_add_left (u v w : Plane p) : det2 (u + v) w = det2 u w + det2 v w := by
  simp only [det2, Prod.fst_add, Prod.snd_add]; ring

theorem det2_add_right (u v w : Plane p) : det2 u (v + w) = det2 u v + det2 u w := by
  simp only [det2, Prod.fst_add, Prod.snd_add]; ring

@[simp] theorem det2_zero_left (w : Plane p) : det2 (0 : Plane p) w = 0 := by
  simp [det2]

@[simp] theorem det2_zero_right (v : Plane p) : det2 v (0 : Plane p) = 0 := by
  simp [det2]

@[simp] theorem det2_self (v : Plane p) : det2 v v = 0 := by
  simp only [det2]; ring

@[simp] theorem det2_neg_self (v : Plane p) : det2 (-v) v = 0 := by
  simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] theorem det2_nsmul_self (n : ℕ) (v : Plane p) : det2 (n • v) v = 0 := by
  rw [det2, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem det2_e1_e2 : det2 ((1 : ZMod p), (0 : ZMod p)) (0, 1) = 1 := by
  simp [det2]

theorem det2_e1_add_e2_neg_e1 : det2 ((1 : ZMod p), (1 : ZMod p)) (-1, 0) = 1 := by
  simp [det2]

theorem det2_e2_neg_e2 : det2 ((0 : ZMod p), (1 : ZMod p)) (0, -1) = 0 := by
  simp [det2]

/-- Action of a 2×2 matrix over `ZMod p` on `Plane p = ZMod p × ZMod p`. -/
def actPlane (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Plane p) : Plane p :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

@[simp] theorem actPlane_one (v : Plane p) :
    actPlane (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) v = v := by
  ext <;> simp [actPlane]

theorem actPlane_mul (A B : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Plane p) :
    actPlane (A * B) v = actPlane A (actPlane B v) := by
  ext <;> simp [actPlane, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem actPlane_add (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (v w : Plane p) :
    actPlane A (v + w) = actPlane A v + actPlane A w := by
  ext <;> simp [actPlane] <;> ring

@[simp] theorem actPlane_zero (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    actPlane A 0 = 0 := by
  ext <;> simp [actPlane]

theorem det2_actPlane (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (v w : Plane p) :
    det2 (actPlane A v) (actPlane A w) = A.det * det2 v w := by
  rw [Matrix.det_fin_two]
  simp only [det2, actPlane]
  ring

theorem det2_actPlane_sl (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (v w : Plane p) :
    det2 (actPlane M.1 v) (actPlane M.1 w) = det2 v w := by
  rw [det2_actPlane, M.prop, one_mul]

end PlaneDet

section HeisenbergModel

variable {p : ℕ} {Z : Type} [AddCommGroup Z]

/-- Concrete Heisenberg-type central extension on `Plane p × Z` for a `Row p Z`. -/
@[ext] structure Heis (r : Row p Z) where
  v : Plane p
  z : Z

namespace Heis

variable (r : Row p Z)

def coords : Heis r ≃ Plane p × Z where
  toFun x := (x.v, x.z)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero p] [Finite Z] : Finite (Heis r) := Finite.of_equiv _ (coords r).symm

instance [NeZero p] : Mul (Heis r) where
  mul x y := ⟨x.v + y.v, x.z + y.z + iota r (half p * det2 x.v y.v)⟩

instance : One (Heis r) where
  one := ⟨0, 0⟩

instance : Inv (Heis r) where
  inv x := ⟨-x.v, -x.z⟩

@[simp] theorem mul_v [NeZero p] (x y : Heis r) : (x * y).v = x.v + y.v := rfl
@[simp] theorem mul_z [NeZero p] (x y : Heis r) :
    (x * y).z = x.z + y.z + iota r (half p * det2 x.v y.v) := rfl
@[simp] theorem one_v : (1 : Heis r).v = 0 := rfl
@[simp] theorem one_z : (1 : Heis r).z = 0 := rfl
@[simp] theorem inv_v (x : Heis r) : (x⁻¹).v = -x.v := rfl
@[simp] theorem inv_z (x : Heis r) : (x⁻¹).z = -x.z := rfl

instance [NeZero p] : Group (Heis r) where
  mul_assoc x y w := by
    apply Heis.ext
    · exact add_assoc x.v y.v w.v
    · simp only [mul_z, mul_v, det2_add_left, det2_add_right, mul_add, map_add]
      abel
  one_mul x := by
    apply Heis.ext
    · exact zero_add x.v
    · simp [det2_zero_left]
  mul_one x := by
    apply Heis.ext
    · exact add_zero x.v
    · simp [det2_zero_right]
  inv_mul_cancel x := by
    apply Heis.ext
    · exact neg_add_cancel x.v
    · simp [det2_neg_self]

theorem pow_zero_z [NeZero p] (v : Plane p) (n : ℕ) : (⟨v, 0⟩ : Heis r) ^ n = ⟨n • v, 0⟩ := by
  induction n with
  | zero =>
    apply Heis.ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    apply Heis.ext
    · exact (succ_nsmul v n).symm
    · simp only [mul_z, zero_add, det2_nsmul_self, mul_zero, map_zero]

theorem pow_p_zero_z [NeZero p] (v : Plane p) : (⟨v, 0⟩ : Heis r) ^ p = 1 := by
  rw [pow_zero_z, plane_kill]
  rfl

def centerMap [NeZero p] : Multiplicative Z →* Heis r where
  toFun t := ⟨0, t.toAdd⟩
  map_one' := rfl
  map_mul' s t := by
    apply Heis.ext
    · simp
    · simp

theorem centerMap_mem_center [NeZero p] (t : Multiplicative Z) :
    centerMap r t ∈ Subgroup.center (Heis r) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Heis.ext
  · simp [centerMap, add_comm]
  · simp [centerMap, add_comm]

theorem centerMap_injective [NeZero p] : Function.Injective (centerMap r) := by
  intro s t h
  exact congrArg (fun x : Heis r => ofAdd x.z) h

theorem comm_e1_e2 [NeZero p] (hp : Nat.Prime p) (h3 : 3 < p) :
    (⟨(1, 0), 0⟩ : Heis r) * ⟨(0, 1), 0⟩ * (⟨(1, 0), 0⟩ : Heis r)⁻¹ * (⟨(0, 1), 0⟩ : Heis r)⁻¹ =
      centerMap r (ofAdd r.c) := by
  apply Heis.ext
  · ext <;> simp [centerMap]
  · simp only [mul_z, mul_v, inv_v, inv_z, centerMap, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      add_zero, zero_add, neg_zero]
    have h1 : det2 ((1 : ZMod p), (0 : ZMod p)) (0, 1) = 1 := det2_e1_e2
    have h2 : det2 (((1 : ZMod p), (0 : ZMod p)) + (0, 1)) (-((1 : ZMod p), (0 : ZMod p))) = 1 := by
      convert det2_e1_add_e2_neg_e1 (p := p) using 2 <;> ext <;> simp
    have h3' : det2 (((1 : ZMod p), (0 : ZMod p)) + (0, 1) + -((1 : ZMod p), (0 : ZMod p)))
        (-((0 : ZMod p), (1 : ZMod p))) = 0 := by
      convert det2_e2_neg_e2 (p := p) using 2 <;> ext <;> simp
    rw [h1, h2, h3', mul_one, mul_zero, map_zero, add_zero, ← map_add, half_add_half hp h3,
      iota_one]

theorem card_eq [Finite Z] (hz : Nat.card Z = p ^ 2) : Nat.card (Heis r) = p ^ 4 := by
  rw [Nat.card_congr (coords r), Nat.card_prod, Nat.card_prod, Nat.card_zmod, hz]
  ring

/-- Automorphism of `Heis r` induced by `M ∈ SL(2, ZMod p)` acting on the plane and fixing `Z`. -/
def aut [NeZero p] (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : MulAut (Heis r) where
  toFun x := ⟨actPlane M.1 x.v, x.z⟩
  invFun x := ⟨actPlane (M⁻¹).1 x.v, x.z⟩
  left_inv x := by
    apply Heis.ext
    · dsimp only
      rw [← actPlane_mul]
      change actPlane (M⁻¹ * M).1 x.v = x.v
      rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, actPlane_one]
    · rfl
  right_inv x := by
    apply Heis.ext
    · dsimp only
      rw [← actPlane_mul]
      change actPlane (M * M⁻¹).1 x.v = x.v
      rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, actPlane_one]
    · rfl
  map_mul' x y := by
    apply Heis.ext
    · exact actPlane_add M.1 x.v y.v
    · simp only [mul_z, det2_actPlane_sl]

/-- Group homomorphism `SL(2, ZMod p) →* MulAut (Heis r)`. -/
def slLift [NeZero p] : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) →* MulAut (Heis r) where
  toFun := aut r
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Heis.ext
    · exact actPlane_one x.v
    · rfl
  map_mul' M N := by
    apply MulEquiv.ext
    intro x
    apply Heis.ext
    · exact actPlane_mul M.1 N.1 x.v
    · rfl

theorem slLift_injective [NeZero p] : Function.Injective (slLift r) := by
  rw [injective_iff_map_eq_one]
  intro M hM
  have h1 := congrArg (fun f : MulAut (Heis r) => (f ⟨(1, 0), 0⟩).v) hM
  have h2 := congrArg (fun f : MulAut (Heis r) => (f ⟨(0, 1), 0⟩).v) hM
  change actPlane M.1 (1, 0) = (1, 0) at h1
  change actPlane M.1 (0, 1) = (0, 1) at h2
  have h00 : M.1 0 0 = 1 := by simpa [actPlane] using congrArg Prod.fst h1
  have h10 : M.1 1 0 = 0 := by simpa [actPlane] using congrArg Prod.snd h1
  have h01 : M.1 0 1 = 0 := by simpa [actPlane] using congrArg Prod.fst h2
  have h11 : M.1 1 1 = 1 := by simpa [actPlane] using congrArg Prod.snd h2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h10, h01, h11]

end Heis

/-- Conjugation isomorphism `MulAut H ≃* MulAut G` along a `MulEquiv` `e : G ≃* H`. -/
def mulAutTransport {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    MulAut H ≃* MulAut G where
  toFun f := e.trans (f.trans e.symm)
  invFun g := e.symm.trans (g.trans e)
  left_inv f := by
    apply MulEquiv.ext
    intro x
    simp
  right_inv g := by
    apply MulEquiv.ext
    intro x
    simp
  map_mul' f₁ f₂ := by
    apply MulEquiv.ext
    intro x
    simp

/-- Equivalence between `r.G` and `Heis r` via `Row.recognizeTuple` when `r.A = 0` and `r.B = 0`. -/
def rowEquivHeis [NeZero p] [Finite Z] (r : Row p Z) (hp : Nat.Prime p) (h3 : 3 < p)
    (hz : Nat.card Z = p ^ 2) (hA : r.A = 0) (hB : r.B = 0) :
    { e : r.G ≃* Heis r //
      (∀ t, e (r.z t) = Heis.centerMap r (ofAdd t)) ∧
      e r.x = ⟨(1, 0), 0⟩ ∧
      e r.y = ⟨(0, 1), 0⟩ } := by
  classical
  have hex := r.recognizeTuple hp.one_lt hz (Heis.centerMap r) ⟨(1, 0), 0⟩ ⟨(0, 1), 0⟩
    (Heis.centerMap_mem_center r)
    (by rw [Heis.pow_p_zero_z, hA]; rfl)
    (by rw [Heis.pow_p_zero_z, hB]; rfl)
    (Heis.comm_e1_e2 r hp h3)
    (Heis.centerMap_injective r)
    (Heis.card_eq r hz)
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- Injective homomorphism `SL(2, ZMod p) →* MulAut r.G` for any `Row p Z` with `A = B = 0`. -/
def rowSLLift [NeZero p] [Finite Z] (r : Row p Z) (hp : Nat.Prime p) (h3 : 3 < p)
    (hz : Nat.card Z = p ^ 2) (hA : r.A = 0) (hB : r.B = 0) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod p) →* MulAut r.G :=
  (mulAutTransport (rowEquivHeis r hp h3 hz hA hB).1).toMonoidHom.comp (Heis.slLift r)

theorem rowSLLift_injective [NeZero p] [Finite Z] (r : Row p Z) (hp : Nat.Prime p) (h3 : 3 < p)
    (hz : Nat.card Z = p ^ 2) (hA : r.A = 0) (hB : r.B = 0) :
    Function.Injective (rowSLLift r hp h3 hz hA hB) := by
  unfold rowSLLift
  exact (mulAutTransport _).injective.comp (Heis.slLift_injective r)

theorem rowSLLift_orderOf [NeZero p] [Finite Z] (r : Row p Z) (hp : Nat.Prime p) (h3 : 3 < p)
    (hz : Nat.card Z = p ^ 2) (hA : r.A = 0) (hB : r.B = 0)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    orderOf (rowSLLift r hp h3 hz hA hB M) = orderOf M :=
  orderOf_injective (rowSLLift r hp h3 hz hA hB) (rowSLLift_injective r hp h3 hz hA hB) M

theorem rowSLLift_fix_z [NeZero p] [Finite Z] (r : Row p Z) (hp : Nat.Prime p) (h3 : 3 < p)
    (hz : Nat.card Z = p ^ 2) (hA : r.A = 0) (hB : r.B = 0)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (t : Z) :
    rowSLLift r hp h3 hz hA hB M (r.z t) = r.z t := by
  let eqv := rowEquivHeis r hp h3 hz hA hB
  change eqv.1.symm (Heis.aut r M (eqv.1 (r.z t))) = r.z t
  rw [eqv.2.1 t]
  have hfix : Heis.aut r M (Heis.centerMap r (ofAdd t)) = Heis.centerMap r (ofAdd t) := by
    apply Heis.ext
    · exact actPlane_zero M.1
    · rfl
  rw [hfix, ← eqv.2.1 t, eqv.1.symm_apply_apply]

theorem rowSLLift_fix_center [NeZero p] [Finite Z] (r : Row p Z) (hp : Nat.Prime p) (h3 : 3 < p)
    (hz : Nat.card Z = p ^ 2) (hA : r.A = 0) (hB : r.B = 0)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    (g : r.G) (hg : g ∈ Subgroup.center r.G) :
    rowSLLift r hp h3 hz hA hB M g = g := by
  rw [r.center hp.one_lt] at hg
  obtain ⟨t, rfl⟩ := hg
  exact rowSLLift_fix_z r hp h3 hz hA hB M t.toAdd

theorem rowSLLift_plane_action [NeZero p] [Finite Z] (r : Row p Z) (hp : Nat.Prime p) (h3 : 3 < p)
    (hz : Nat.card Z = p ^ 2) (hA : r.A = 0) (hB : r.B = 0)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (g : r.G) :
    ((rowEquivHeis r hp h3 hz hA hB).1 (rowSLLift r hp h3 hz hA hB M g)).v =
      actPlane M.1 ((rowEquivHeis r hp h3 hz hA hB).1 g).v := by
  let eqv := rowEquivHeis r hp h3 hz hA hB
  change (eqv.1 (eqv.1.symm (Heis.aut r M (eqv.1 g)))).v = _
  rw [eqv.1.apply_symm_apply]
  rfl

end HeisenbergModel

section LinearEquivBridge

variable {p : ℕ}

/-- Matrix of a linear map on `Plane p = ZMod p × ZMod p` in the standard basis `(1, 0), (0, 1)`. -/
def planeToMatrix (f : Plane p →ₗ[ZMod p] Plane p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (f (1, 0)).1
    | 1, 0 => (f (1, 0)).2
    | 0, 1 => (f (0, 1)).1
    | 1, 1 => (f (0, 1)).2

theorem actPlane_planeToMatrix (f : Plane p →ₗ[ZMod p] Plane p) (v : Plane p) :
    actPlane (planeToMatrix f) v = f v := by
  have hv : v = v.1 • ((1 : ZMod p), (0 : ZMod p)) + v.2 • ((0 : ZMod p), (1 : ZMod p)) := by
    ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  ext <;> simp [actPlane, planeToMatrix, mul_comm]

theorem planeToMatrix_one : planeToMatrix (1 : Plane p →ₗ[ZMod p] Plane p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeToMatrix]

theorem planeToMatrix_mul (f g : Plane p →ₗ[ZMod p] Plane p) :
    planeToMatrix (f * g) = planeToMatrix f * planeToMatrix g := by
  ext i j
  have h0 := actPlane_planeToMatrix f (g (1, 0))
  have h1 := actPlane_planeToMatrix f (g (0, 1))
  fin_cases i <;> fin_cases j
  · simpa [planeToMatrix, Matrix.mul_apply, Fin.sum_univ_two, actPlane] using
      (congrArg Prod.fst h0).symm
  · simpa [planeToMatrix, Matrix.mul_apply, Fin.sum_univ_two, actPlane] using
      (congrArg Prod.fst h1).symm
  · simpa [planeToMatrix, Matrix.mul_apply, Fin.sum_univ_two, actPlane] using
      (congrArg Prod.snd h0).symm
  · simpa [planeToMatrix, Matrix.mul_apply, Fin.sum_univ_two, actPlane] using
      (congrArg Prod.snd h1).symm

/-- Standard linear equivalence `Plane p ≃ₗ[ZMod p] (Fin 2 → ZMod p)`. -/
def planeEquivFin2 (p : ℕ) : Plane p ≃ₗ[ZMod p] (Fin 2 → ZMod p) where
  toFun v := ![v.1, v.2]
  invFun x := (x 0, x 1)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl

/-- Standard basis of `Plane p = ZMod p × ZMod p`. -/
def planeBasis (p : ℕ) : Module.Basis (Fin 2) (ZMod p) (Plane p) :=
  (Pi.basisFun (ZMod p) (Fin 2)).map (planeEquivFin2 p).symm

theorem planeToMatrix_eq_toMatrix (f : Plane p →ₗ[ZMod p] Plane p) :
    planeToMatrix f = LinearMap.toMatrix (planeBasis p) (planeBasis p) f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeToMatrix, LinearMap.toMatrix_apply, planeBasis, planeEquivFin2] <;> rfl

theorem det_planeToMatrix (f : Plane p →ₗ[ZMod p] Plane p) :
    (planeToMatrix f).det = LinearMap.det f := by
  rw [planeToMatrix_eq_toMatrix, LinearMap.det_toMatrix]

/-- Determinant-one subgroup of `Plane p ≃ₗ[ZMod p] Plane p`. -/
def slPlaneSubgroup (p : ℕ) : Subgroup (Plane p ≃ₗ[ZMod p] Plane p) where
  carrier := { S | LinearMap.det S.toLinearMap = 1 }
  one_mem' := by simp
  mul_mem' {S T} hS hT := by
    show LinearMap.det (S.toLinearMap * T.toLinearMap) = 1
    rw [map_mul, hS, hT, mul_one]
  inv_mem' {S} hS := by
    have hmul : LinearMap.det (S⁻¹.toLinearMap * S.toLinearMap) = 1 := by
      have : S⁻¹.toLinearMap * S.toLinearMap = 1 := LinearMap.ext fun v => by simp
      rw [this, map_one]
    rw [map_mul, hS, mul_one] at hmul
    exact hmul

/-- Group homomorphism from `slPlaneSubgroup p` to `SL(2, ZMod p)`. -/
def slPlaneToSL (p : ℕ) :
    slPlaneSubgroup p →* Matrix.SpecialLinearGroup (Fin 2) (ZMod p) where
  toFun S := ⟨planeToMatrix S.1.toLinearMap, by rw [det_planeToMatrix]; exact S.2⟩
  map_one' := by
    apply Subtype.ext
    exact planeToMatrix_one
  map_mul' S T := by
    apply Subtype.ext
    exact planeToMatrix_mul S.1.toLinearMap T.1.toLinearMap

theorem slPlaneToSL_injective (p : ℕ) : Function.Injective (slPlaneToSL p) := by
  intro S T h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have hm : planeToMatrix S.1.toLinearMap = planeToMatrix T.1.toLinearMap := congrArg Subtype.val h
  calc
    S.1 v = actPlane (planeToMatrix S.1.toLinearMap) v := (actPlane_planeToMatrix _ v).symm
    _ = actPlane (planeToMatrix T.1.toLinearMap) v := by rw [hm]
    _ = T.1 v := actPlane_planeToMatrix _ v

theorem orderOf_slPlaneToSL (S : Plane p ≃ₗ[ZMod p] Plane p)
    (hdet : LinearMap.det S.toLinearMap = 1) :
    orderOf (slPlaneToSL p ⟨S, hdet⟩) = orderOf S := by
  have h1 : orderOf (slPlaneToSL p ⟨S, hdet⟩) = orderOf (⟨S, hdet⟩ : slPlaneSubgroup p) :=
    orderOf_injective (slPlaneToSL p) (slPlaneToSL_injective p) ⟨S, hdet⟩
  have h2 : orderOf (⟨S, hdet⟩ : slPlaneSubgroup p) = orderOf S :=
    Subgroup.orderOf_mk S hdet
  exact h1.trans h2

/-- Determinant-one subgroup of `(Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p)`. -/
def slFin2Subgroup (p : ℕ) :
    Subgroup ((Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p)) where
  carrier := { S | LinearMap.det S.toLinearMap = 1 }
  one_mem' := by simp
  mul_mem' {S T} hS hT := by
    show LinearMap.det (S.toLinearMap * T.toLinearMap) = 1
    rw [map_mul, hS, hT, mul_one]
  inv_mem' {S} hS := by
    have hmul : LinearMap.det (S⁻¹.toLinearMap * S.toLinearMap) = 1 := by
      have : S⁻¹.toLinearMap * S.toLinearMap = 1 := LinearMap.ext fun v => by simp
      rw [this, map_one]
    rw [map_mul, hS, mul_one] at hmul
    exact hmul

/-- Group homomorphism from `slFin2Subgroup p` to `SL(2, ZMod p)`. -/
def slFin2ToSL (p : ℕ) :
    slFin2Subgroup p →* Matrix.SpecialLinearGroup (Fin 2) (ZMod p) where
  toFun S := ⟨LinearMap.toMatrix' S.1.toLinearMap, by
    rw [LinearMap.det_toMatrix']
    exact S.2⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' S T := by
    apply Subtype.ext
    exact LinearMap.toMatrix'_mul S.1.toLinearMap T.1.toLinearMap

theorem slFin2ToSL_injective (p : ℕ) : Function.Injective (slFin2ToSL p) := by
  intro S T h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have hm : LinearMap.toMatrix' S.1.toLinearMap = LinearMap.toMatrix' T.1.toLinearMap :=
    congrArg Subtype.val h
  have hlm : S.1.toLinearMap = T.1.toLinearMap := LinearMap.toMatrix'.injective hm
  exact congrArg (fun f => f v) hlm

theorem orderOf_slFin2ToSL (S : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p))
    (hdet : LinearMap.det S.toLinearMap = 1) :
    orderOf (slFin2ToSL p ⟨S, hdet⟩) = orderOf S := by
  have h1 : orderOf (slFin2ToSL p ⟨S, hdet⟩) = orderOf (⟨S, hdet⟩ : slFin2Subgroup p) :=
    orderOf_injective (slFin2ToSL p) (slFin2ToSL_injective p) ⟨S, hdet⟩
  have h2 : orderOf (⟨S, hdet⟩ : slFin2Subgroup p) = orderOf S :=
    Subgroup.orderOf_mk S hdet
  exact h1.trans h2

end LinearEquivBridge

section Specializations

variable (p : ℕ) [NeZero p]

/-- Concrete equivalence `IModel p .C0 ≃* Heis (family p .C0).row`. -/
def C0_equivHeis (hp : Nat.Prime p) (h3 : 3 < p) :
    IModel p .C0 ≃* Heis (family p .C0).row :=
  (rowEquivHeis (family p .C0).row hp h3 (family p .C0).count rfl rfl).1

/-- Concrete equivalence `IModel p .E0 ≃* Heis (family p .E0).row`. -/
def E0_equivHeis (hp : Nat.Prime p) (h3 : 3 < p) :
    IModel p .E0 ≃* Heis (family p .E0).row :=
  (rowEquivHeis (family p .E0).row hp h3 (family p .E0).count rfl rfl).1

/-- Injective center-fixing lift `SL(2, ZMod p) →* MulAut (IModel p .C0)`. -/
def C0_sl2Lift (hp : Nat.Prime p) (h3 : 3 < p) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod p) →* MulAut (IModel p .C0) :=
  rowSLLift (family p .C0).row hp h3 (family p .C0).count rfl rfl

theorem C0_sl2Lift_injective (hp : Nat.Prime p) (h3 : 3 < p) :
    Function.Injective (C0_sl2Lift p hp h3) :=
  rowSLLift_injective (family p .C0).row hp h3 (family p .C0).count rfl rfl

theorem C0_sl2Lift_orderOf (hp : Nat.Prime p) (h3 : 3 < p)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    orderOf (C0_sl2Lift p hp h3 M) = orderOf M :=
  rowSLLift_orderOf (family p .C0).row hp h3 (family p .C0).count rfl rfl M

theorem C0_sl2Lift_fix_center (hp : Nat.Prime p) (h3 : 3 < p)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    (g : IModel p .C0) (hg : g ∈ Subgroup.center (IModel p .C0)) :
    C0_sl2Lift p hp h3 M g = g :=
  rowSLLift_fix_center (family p .C0).row hp h3 (family p .C0).count rfl rfl M g hg

theorem C0_sl2Lift_plane_action (hp : Nat.Prime p) (h3 : 3 < p)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (g : IModel p .C0) :
    (C0_equivHeis p hp h3 (C0_sl2Lift p hp h3 M g)).v =
      actPlane M.1 (C0_equivHeis p hp h3 g).v :=
  rowSLLift_plane_action (family p .C0).row hp h3 (family p .C0).count rfl rfl M g

/-- Injective center-fixing lift `SL(2, ZMod p) →* MulAut (IModel p .E0)`. -/
def E0_sl2Lift (hp : Nat.Prime p) (h3 : 3 < p) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod p) →* MulAut (IModel p .E0) :=
  rowSLLift (family p .E0).row hp h3 (family p .E0).count rfl rfl

theorem E0_sl2Lift_injective (hp : Nat.Prime p) (h3 : 3 < p) :
    Function.Injective (E0_sl2Lift p hp h3) :=
  rowSLLift_injective (family p .E0).row hp h3 (family p .E0).count rfl rfl

theorem E0_sl2Lift_orderOf (hp : Nat.Prime p) (h3 : 3 < p)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    orderOf (E0_sl2Lift p hp h3 M) = orderOf M :=
  rowSLLift_orderOf (family p .E0).row hp h3 (family p .E0).count rfl rfl M

theorem E0_sl2Lift_fix_center (hp : Nat.Prime p) (h3 : 3 < p)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    (g : IModel p .E0) (hg : g ∈ Subgroup.center (IModel p .E0)) :
    E0_sl2Lift p hp h3 M g = g :=
  rowSLLift_fix_center (family p .E0).row hp h3 (family p .E0).count rfl rfl M g hg

theorem E0_sl2Lift_plane_action (hp : Nat.Prime p) (h3 : 3 < p)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (g : IModel p .E0) :
    (E0_equivHeis p hp h3 (E0_sl2Lift p hp h3 M g)).v =
      actPlane M.1 (E0_equivHeis p hp h3 g).v :=
  rowSLLift_plane_action (family p .E0).row hp h3 (family p .E0).count rfl rfl M g

/-- Injective homomorphism from determinant-one automorphisms of `Plane p` to `MulAut (IModel p .C0)`. -/
def C0_planeLift (hp : Nat.Prime p) (h3 : 3 < p) :
    slPlaneSubgroup p →* MulAut (IModel p .C0) :=
  (C0_sl2Lift p hp h3).comp (slPlaneToSL p)

theorem C0_planeLift_injective (hp : Nat.Prime p) (h3 : 3 < p) :
    Function.Injective (C0_planeLift p hp h3) :=
  (C0_sl2Lift_injective p hp h3).comp (slPlaneToSL_injective p)

/-- Injective homomorphism from determinant-one automorphisms of `Plane p` to `MulAut (IModel p .E0)`. -/
def E0_planeLift (hp : Nat.Prime p) (h3 : 3 < p) :
    slPlaneSubgroup p →* MulAut (IModel p .E0) :=
  (E0_sl2Lift p hp h3).comp (slPlaneToSL p)

theorem E0_planeLift_injective (hp : Nat.Prime p) (h3 : 3 < p) :
    Function.Injective (E0_planeLift p hp h3) :=
  (E0_sl2Lift_injective p hp h3).comp (slPlaneToSL_injective p)

/-- Injective homomorphism from determinant-one automorphisms of `Fin 2 → ZMod p` to `MulAut (IModel p .C0)`. -/
def C0_fin2Lift (hp : Nat.Prime p) (h3 : 3 < p) :
    slFin2Subgroup p →* MulAut (IModel p .C0) :=
  (C0_sl2Lift p hp h3).comp (slFin2ToSL p)

theorem C0_fin2Lift_injective (hp : Nat.Prime p) (h3 : 3 < p) :
    Function.Injective (C0_fin2Lift p hp h3) :=
  (C0_sl2Lift_injective p hp h3).comp (slFin2ToSL_injective p)

/-- Injective homomorphism from determinant-one automorphisms of `Fin 2 → ZMod p` to `MulAut (IModel p .E0)`. -/
def E0_fin2Lift (hp : Nat.Prime p) (h3 : 3 < p) :
    slFin2Subgroup p →* MulAut (IModel p .E0) :=
  (E0_sl2Lift p hp h3).comp (slFin2ToSL p)

theorem E0_fin2Lift_injective (hp : Nat.Prime p) (h3 : 3 < p) :
    Function.Injective (E0_fin2Lift p hp h3) :=
  (E0_sl2Lift_injective p hp h3).comp (slFin2ToSL_injective p)

/-- Existence of an order-preserving, center-fixing lift on `IModel p .C0` for any `M ∈ SL(2, ZMod p)`. -/
theorem exists_lift_C0_of_sl2 (hp : Nat.Prime p) (h3 : 3 < p)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    ∃ σ : MulAut (IModel p .C0),
      orderOf σ = orderOf M ∧
      (∀ g ∈ Subgroup.center (IModel p .C0), σ g = g) :=
  ⟨C0_sl2Lift p hp h3 M, C0_sl2Lift_orderOf p hp h3 M, C0_sl2Lift_fix_center p hp h3 M⟩

/-- Existence of an order-preserving, center-fixing lift on `IModel p .E0` for any `M ∈ SL(2, ZMod p)`. -/
theorem exists_lift_E0_of_sl2 (hp : Nat.Prime p) (h3 : 3 < p)
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    ∃ σ : MulAut (IModel p .E0),
      orderOf σ = orderOf M ∧
      (∀ g ∈ Subgroup.center (IModel p .E0), σ g = g) :=
  ⟨E0_sl2Lift p hp h3 M, E0_sl2Lift_orderOf p hp h3 M, E0_sl2Lift_fix_center p hp h3 M⟩

/-- Existence of an order-preserving, center-fixing lift on `IModel p .C0` for any
determinant-one linear automorphism of `Plane p = ZMod p × ZMod p`. -/
theorem exists_lift_C0_of_planeEquiv (hp : Nat.Prime p) (h3 : 3 < p)
    (S : Plane p ≃ₗ[ZMod p] Plane p) (hdet : LinearMap.det S.toLinearMap = 1) :
    ∃ σ : MulAut (IModel p .C0),
      orderOf σ = orderOf S ∧
      (∀ g ∈ Subgroup.center (IModel p .C0), σ g = g) ∧
      (∀ g : IModel p .C0,
        (C0_equivHeis p hp h3 (σ g)).v = S (C0_equivHeis p hp h3 g).v) := by
  let M := slPlaneToSL p ⟨S, hdet⟩
  refine ⟨C0_sl2Lift p hp h3 M, ?_, C0_sl2Lift_fix_center p hp h3 M, ?_⟩
  · rw [C0_sl2Lift_orderOf, orderOf_slPlaneToSL]
  · intro g
    exact (C0_sl2Lift_plane_action p hp h3 M g).trans (actPlane_planeToMatrix S.toLinearMap _)

/-- Existence of an order-preserving, center-fixing lift on `IModel p .E0` for any
determinant-one linear automorphism of `Plane p = ZMod p × ZMod p`. -/
theorem exists_lift_E0_of_planeEquiv (hp : Nat.Prime p) (h3 : 3 < p)
    (S : Plane p ≃ₗ[ZMod p] Plane p) (hdet : LinearMap.det S.toLinearMap = 1) :
    ∃ σ : MulAut (IModel p .E0),
      orderOf σ = orderOf S ∧
      (∀ g ∈ Subgroup.center (IModel p .E0), σ g = g) ∧
      (∀ g : IModel p .E0,
        (E0_equivHeis p hp h3 (σ g)).v = S (E0_equivHeis p hp h3 g).v) := by
  let M := slPlaneToSL p ⟨S, hdet⟩
  refine ⟨E0_sl2Lift p hp h3 M, ?_, E0_sl2Lift_fix_center p hp h3 M, ?_⟩
  · rw [E0_sl2Lift_orderOf, orderOf_slPlaneToSL]
  · intro g
    exact (E0_sl2Lift_plane_action p hp h3 M g).trans (actPlane_planeToMatrix S.toLinearMap _)

/-- Existence of an order-preserving, center-fixing lift on `IModel p .C0` for any
determinant-one linear automorphism of `Fin 2 → ZMod p`. -/
theorem exists_lift_C0_of_fin2Equiv (hp : Nat.Prime p) (h3 : 3 < p)
    (S : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p))
    (hdet : LinearMap.det S.toLinearMap = 1) :
    ∃ σ : MulAut (IModel p .C0),
      orderOf σ = orderOf S ∧
      (∀ g ∈ Subgroup.center (IModel p .C0), σ g = g) := by
  let M := slFin2ToSL p ⟨S, hdet⟩
  refine ⟨C0_sl2Lift p hp h3 M, ?_, C0_sl2Lift_fix_center p hp h3 M⟩
  rw [C0_sl2Lift_orderOf, orderOf_slFin2ToSL]

/-- Existence of an order-preserving, center-fixing lift on `IModel p .E0` for any
determinant-one linear automorphism of `Fin 2 → ZMod p`. -/
theorem exists_lift_E0_of_fin2Equiv (hp : Nat.Prime p) (h3 : 3 < p)
    (S : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p))
    (hdet : LinearMap.det S.toLinearMap = 1) :
    ∃ σ : MulAut (IModel p .E0),
      orderOf σ = orderOf S ∧
      (∀ g ∈ Subgroup.center (IModel p .E0), σ g = g) := by
  let M := slFin2ToSL p ⟨S, hdet⟩
  refine ⟨E0_sl2Lift p hp h3 M, ?_, E0_sl2Lift_fix_center p hp h3 M⟩
  rw [E0_sl2Lift_orderOf, orderOf_slFin2ToSL]

end Specializations

end
end Kourovka.A5.CentralSL2Lift
