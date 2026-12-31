import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! Cyclic extensions with a chosen lift. The natural exponent normal form
also handles n = 1, when the lift is the base element h. -/
namespace Kourovka.A5.CyclicCarry
open Multiplicative
variable {B : Type*} [AddCommGroup B] {n : ℕ} [NeZero n]

/-- In AddAut, addition is composition and zero is the identity. -/
structure Datum (B : Type*) [AddCommGroup B] (n : ℕ) where
  T : AddAut B
  h : B
  period : n • T = 0
  fixed : T h = h

theorem divStep (i j : ℕ) :
    i / n + (i % n + j) / n = (i + j) / n := by
  rw [← Nat.mul_add_div (NeZero.pos n), ← Nat.add_assoc, Nat.div_add_mod]

theorem carry (i j k : ℕ) :
    (i+j)/n + ((i+j)%n+k)/n = (j+k)/n + (i+(j+k)%n)/n := by
  rw [divStep, Nat.add_comm i ((j+k)%n), divStep, Nat.add_assoc, Nat.add_comm i]

variable (D : Datum B n)

@[ext] structure E (D : Datum B n) where
  v : B
  i : Fin n

def coords : E D ≃ B × Fin n where
  toFun x := (x.v,x.i)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite B] : Finite (E D) := Finite.of_equiv _ (coords D).symm

omit [NeZero n] in
theorem card : Nat.card (E D) = n * Nat.card B := by
  rw [Nat.card_congr (coords D), Nat.card_prod, Nat.card_fin, Nat.mul_comm]

omit [NeZero n] in
theorem periodic (k : ℕ) : (k % n) • D.T = k • D.T := by
  calc
    _ = (k % n) • D.T + (k / n) • (n • D.T) := by rw [D.period, smul_zero, add_zero]
    _ = _ := by rw [← mul_smul, Nat.mul_comm (k / n), ← add_nsmul, Nat.mod_add_div]

omit [NeZero n] in
theorem fixedPow (k : ℕ) : (k • D.T) D.h = D.h := by
  induction k with
  | zero => rw [zero_smul]; rfl
  | succ k ih =>
    rw [succ_nsmul]
    change (k • D.T) (D.T D.h) = _
    rw [D.fixed, ih]

instance : Mul (E D) where
  mul x y := ⟨x.v + (x.i.val • D.T) y.v + ((x.i.val+y.i.val)/n) • D.h, x.i+y.i⟩
instance : One (E D) := ⟨⟨0,0⟩⟩
instance : Inv (E D) where
  inv x := ⟨-(((-x.i).val • D.T) x.v) - (((-x.i).val+x.i.val)/n) • D.h, -x.i⟩

omit [NeZero n] in
theorem mul_v (x y : E D) : (x*y).v =
    x.v + (x.i.val • D.T) y.v + ((x.i.val+y.i.val)/n) • D.h := rfl
omit [NeZero n] in
theorem mul_i (x y : E D) : (x*y).i = x.i+y.i := rfl

instance group : Group (E D) where
  mul_assoc x y z := by
    apply E.ext
    · simp only [mul_v, mul_i, Fin.val_add, periodic, map_add, map_nsmul, fixedPow]
      rw [add_nsmul]
      have hc := congrArg (fun t : ℕ => t • D.h) (carry (n:=n) x.i.val y.i.val z.i.val)
      simp only [add_nsmul] at hc
      have ht : (x.i.val • D.T + y.i.val • D.T) z.v =
          (x.i.val • D.T) ((y.i.val • D.T) z.v) := rfl
      rw [ht]
      rw [add_right_comm (x.v + (x.i.val • D.T) y.v), add_assoc (x.v + _ + _), hc]
      abel
    · exact add_assoc x.i y.i z.i
  one_mul x := by
    apply E.ext
    · change 0 + ((0:ℕ) • D.T) x.v + ((0+x.i.val)/n) • D.h = x.v
      rw [zero_add, zero_add, Nat.div_eq_of_lt x.i.isLt, zero_smul, zero_smul, add_zero]
      rfl
    · exact zero_add x.i
  mul_one x := by
    apply E.ext
    · change x.v + (x.i.val • D.T) 0 + ((x.i.val+0)/n) • D.h = x.v
      rw [map_zero, add_zero, add_zero, Nat.div_eq_of_lt x.i.isLt, zero_smul, add_zero]
    · exact add_zero x.i
  inv_mul_cancel x := by
    apply E.ext
    · rw [mul_v]
      change -(((-x.i).val • D.T) x.v) - (((-x.i).val+x.i.val)/n) • D.h +
        ((-x.i).val • D.T) x.v + (((-x.i).val+x.i.val)/n) • D.h = 0
      abel
    · exact neg_add_cancel x.i

def inB : Multiplicative B →* E D where
  toFun b := ⟨b.toAdd,0⟩
  map_one' := rfl
  map_mul' b c := by
    apply E.ext
    · change b.toAdd + c.toAdd = b.toAdd + ((0:ℕ) • D.T) c.toAdd + ((0+0)/n) • D.h
      rw [zero_smul, zero_add, Nat.zero_div, zero_smul, add_zero]
      rfl
    · exact (zero_add (0 : Fin n)).symm

theorem inB_injective : Function.Injective (inB D) :=
  fun _ _ e => congrArg (fun x : E D => ofAdd x.v) e

def proj : E D →* Multiplicative (Fin n) where
  toFun x := ofAdd x.i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem proj_surjective : Function.Surjective (proj D) :=
  fun i => ⟨⟨0,i.toAdd⟩,rfl⟩

theorem ker_proj : (proj D).ker = (inB D).range := by
  ext x
  change x.i = 0 ↔ ∃ b, inB D b = x
  constructor
  · intro e
    exact ⟨ofAdd x.v, E.ext rfl e.symm⟩
  · rintro ⟨b,rfl⟩
    rfl

def rep (k : ℕ) : E D := ⟨(k/n) • D.h, ⟨k%n, Nat.mod_lt _ (NeZero.pos n)⟩⟩
def a : E D := rep D 1

theorem a_eq (hn : 1 < n) : a D = ⟨0,⟨1,hn⟩⟩ := by
  unfold a rep
  simp [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]

theorem rep_mul (k l : ℕ) : rep D k * rep D l = rep D (k+l) := by
  apply E.ext
  · simp only [mul_v, rep, map_nsmul, fixedPow, ← add_nsmul]
    rw [Nat.add_assoc, Nat.add_comm (k%n) (l%n), divStep, Nat.add_comm l (k%n), divStep]
  · apply Fin.ext
    simp only [mul_i, rep, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

theorem a_pow (k : ℕ) : a D ^ k = rep D k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply E.ext
    · change (0:B) = (0/n) • D.h
      rw [Nat.zero_div, zero_smul]
    · exact Fin.ext (Nat.zero_mod n).symm
  | succ k ih => rw [pow_succ, ih]; exact rep_mul D k 1

theorem a_pow_n : a D ^ n = inB D (ofAdd D.h) := by
  rw [a_pow]
  apply E.ext
  · change (n/n) • D.h = D.h
    rw [Nat.div_self (NeZero.pos n), one_smul]
  · exact Fin.ext (Nat.mod_self n)

theorem base_mul (v : B) (x : E D) :
    inB D (ofAdd v) * x = ⟨v+x.v,x.i⟩ := by
  apply E.ext
  · change v + ((0:ℕ) • D.T) x.v + ((0+x.i.val)/n) • D.h = _
    rw [zero_smul, zero_add, Nat.div_eq_of_lt x.i.isLt, zero_smul, add_zero]
    rfl
  · exact zero_add x.i

theorem normal (x : E D) : inB D (ofAdd x.v) * a D ^ x.i.val = x := by
  rw [a_pow, base_mul]
  apply E.ext
  · change x.v + (x.i.val/n) • D.h = x.v
    rw [Nat.div_eq_of_lt x.i.isLt, zero_smul, add_zero]
  · exact Fin.ext (Nat.mod_eq_of_lt x.i.isLt)

theorem conj_a (b : B) :
    a D * inB D (ofAdd b) * (a D)⁻¹ = inB D (ofAdd (D.T b)) := by
  rw [mul_inv_eq_iff_eq_mul, base_mul]
  apply E.ext
  · change (a D).v + ((1%n) • D.T) b + (((a D).i.val+0)/n) • D.h = D.T b + (a D).v
    rw [periodic, one_smul, add_zero, Nat.div_eq_of_lt (a D).i.isLt, zero_smul,
      add_zero, add_comm]
  · exact add_zero (a D).i

def trivialAction (n : ℕ) (h : B) : Datum B n := ⟨0,h,smul_zero _,rfl⟩

abbrev five := trivialAction 5 (1 : ZMod 5)

theorem five_test : Nat.card (E five) = 25 ∧ a five ^ 5 = inB five (ofAdd 1) := by
  constructor
  · rw [card, Nat.card_zmod]
  · exact a_pow_n five

section Universal
variable {H : Type*} [Group H] (f : Multiplicative B →* H) (y : H)
  (hy : ∀ b : B, y * f (ofAdd b) * y⁻¹ = f (ofAdd (D.T b)))
  (hp : y ^ n = f (ofAdd D.h))

omit [NeZero n] in
include hy in
theorem move (k : ℕ) (b : B) :
    y ^ k * f (ofAdd b) = f (ofAdd ((k • D.T) b)) * y ^ k := by
  induction k with
  | zero => rw [pow_zero, zero_smul, one_mul, mul_one]; rfl
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, (mul_inv_eq_iff_eq_mul.mp (hy _)),
      mul_assoc, succ_nsmul']
    rfl

omit [NeZero n] in
include hp in
theorem reducePow (k : ℕ) :
    y ^ k = f (ofAdd ((k/n) • D.h)) * y ^ (k%n) := by
  rw [ofAdd_nsmul, map_pow, ← hp, ← pow_mul, ← pow_add, Nat.div_add_mod]

def lift : E D →* H where
  toFun x := f (ofAdd x.v) * y ^ x.i.val
  map_one' := by
    change f 1 * y ^ (0:ℕ) = 1
    rw [map_one, pow_zero, one_mul]
  map_mul' x z := by
    simp only [mul_v, mul_i, Fin.val_add, ofAdd_add, map_mul]
    rw [mul_assoc (f (ofAdd x.v)) (y ^ x.i.val), ← mul_assoc (y ^ x.i.val),
      move D f y hy, mul_assoc (f (ofAdd ((x.i.val • D.T) z.v))), ← pow_add,
      reducePow D f y hp (x.i.val + z.i.val)]
    simp only [mul_assoc]

theorem lift_eval (x : E D) : lift D f y hy hp x = f (ofAdd x.v) * y ^ x.i.val := rfl

theorem lift_base (b : Multiplicative B) : lift D f y hy hp (inB D b) = f b := by
  change f b * y ^ (0:ℕ) = _
  rw [pow_zero, mul_one]

theorem lift_a : lift D f y hy hp (a D) = y := by
  exact (reducePow D f y hp 1).symm.trans (pow_one y)

theorem hom_ext {g g' : E D →* H}
    (hb : ∀ b, g (inB D b) = g' (inB D b)) (ha : g (a D) = g' (a D)) : g = g' := by
  apply DFunLike.ext
  intro x
  rw [← normal D x, map_mul, map_mul, map_pow, map_pow, hb, ha]

include hy hp in
theorem universal : ∃! g : E D →* H, (∀ b, g (inB D b) = f b) ∧ g (a D) = y := by
  refine ⟨lift D f y hy hp, ⟨lift_base D f y hy hp, lift_a D f y hy hp⟩, ?_⟩
  intro g hg
  apply hom_ext D
  · intro b
    rw [hg.1, lift_base]
  · rw [hg.2, lift_a]

noncomputable def recognize [Finite B]
    (cover : ∀ z : H, ∃ b : B, ∃ i : Fin n, f (ofAdd b) * y ^ i.val = z)
    (size : Nat.card H = n * Nat.card B) : E D ≃* H :=
  MulEquiv.ofBijective (lift D f y hy hp) ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨fun z => by
      obtain ⟨b,i,e⟩ := cover z
      exact ⟨⟨b,i⟩,e⟩, (card D).trans size.symm⟩)
end Universal

section Abelian
variable (h : B)
instance commGroup : CommGroup (E (trivialAction n h)) where
  mul_comm x y := by
    apply E.ext
    · rw [mul_v, mul_v]
      simp only [trivialAction, smul_zero]
      change x.v + y.v + _ = y.v + x.v + _
      rw [add_comm x.v, Nat.add_comm x.i.val]
    · exact add_comm x.i y.i

abbrev Ab (n : ℕ) (h : B) := Additive (E (trivialAction n h))

def base (n : ℕ) [NeZero n] (h : B) : B →+ Ab n h where
  toFun b := Additive.ofMul (inB (trivialAction n h) (ofAdd b))
  map_zero' := congrArg Additive.ofMul (map_one (inB (trivialAction n h)))
  map_add' b c := congrArg Additive.ofMul (map_mul (inB (trivialAction n h)) (ofAdd b) (ofAdd c))

def gen (n : ℕ) [NeZero n] (h : B) : Ab n h := Additive.ofMul (a (trivialAction n h))

theorem gen_nsmul : n • gen n h = base n h h :=
  congrArg Additive.ofMul (a_pow_n (trivialAction n h))

variable {A : Type*} [AddCommGroup A] (f : B →+ A) (y : A) (hp : n • y = f h)

def addLift : Ab n h →+ A :=
  MonoidHom.toAdditiveLeft (lift (trivialAction n h) (AddMonoidHom.toMultiplicative f)
    (ofAdd y) (by
      intro b
      rw [mul_comm (ofAdd y), mul_assoc, mul_inv_cancel, mul_one]
      rfl) (congrArg ofAdd hp))

theorem addLift_eval (x : Ab n h) :
    addLift h f y hp x = f x.toMul.v + x.toMul.i.val • y := rfl

theorem add_ext {g g' : Ab n h →+ A}
    (hb : ∀ b, g (base n h b) = g' (base n h b))
    (ha : g (gen n h) = g' (gen n h)) : g = g' := by
  apply AddMonoidHom.toMultiplicativeRight.injective
  apply hom_ext (trivialAction n h)
  · intro b
    exact congrArg ofAdd (hb b.toAdd)
  · exact congrArg ofAdd ha

include hp in
theorem addUniversal : ∃! g : Ab n h →+ A, (∀ b, g (base n h b) = f b) ∧ g (gen n h) = y := by
  have hb : ∀ b, addLift h f y hp (base n h b) = f b := by
    intro b
    change f b + (0:ℕ) • y = f b
    rw [zero_smul, add_zero]
  have ha : addLift h f y hp (gen n h) = y := by
    change f ((1/n) • h) + (1%n) • y = y
    rw [map_nsmul, ← hp, smul_smul, Nat.mul_comm (1/n), ← add_nsmul, Nat.div_add_mod, one_smul]
  refine ⟨addLift h f y hp, ⟨hb,ha⟩, ?_⟩
  intro g hg
  exact add_ext h (fun b => (hg.1 b).trans (hb b).symm) (hg.2.trans ha.symm)
end Abelian

theorem five_no_section :
    ¬ ∃ s : Multiplicative (Fin 5) →* E five, Function.RightInverse s (proj five) := by
  rintro ⟨s,hs⟩
  let t := ofAdd (1 : Fin 5)
  let x := s t
  have hi : x.i = 1 := congrArg toAdd (hs t)
  have ht : t ^ 5 = 1 := by decide
  have hx : x ^ 5 = 1 := by change s t ^ 5 = 1; rw [← map_pow, ht, map_one]
  have hv : (5:ℕ) • x.v = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have he : x = inB five (ofAdd x.v) * a five := by
    simpa only [hi, show (1 : Fin 5).val = 1 from rfl, pow_one] using (normal five x).symm
  have hc : Commute (inB five (ofAdd x.v)) (a five) :=
    mul_comm (inB five (ofAdd x.v)) (a five)
  rw [he, hc.mul_pow, ← map_pow, ← ofAdd_nsmul, hv, ofAdd_zero, map_one, one_mul,
    five_test.2] at hx
  have bad : (1 : ZMod 5) = 0 := congrArg E.v hx
  exact (show (1 : ZMod 5) ≠ 0 by decide) bad

end Kourovka.A5.CyclicCarry
