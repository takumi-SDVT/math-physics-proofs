import Primitive
import Correction
import Transfer
import Allowance
open Real
namespace A17
theorem ap {X a : ℝ} (hx : 4*10^22 ≤ X) (ha : 0.99 ≤ a) (hb : a ≤ 3)
    (hm : MajorAt (300*U X)) :
    |G X a - C X * shape a| ≤ C X * (H X^2/100) := by
  classical
  have xp := (onset hx).1
  apply transfer xp (by linarith)
  intro χ
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have p := primitive hx ha hb hm (Nat.le_of_dvd (by decide : 0 < 12) χ.conductor_dvd_level)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  simp only [← DirichletCharacter.eq_one_iff_conductor_eq_one] at p
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T X a χ.primitiveCharacter) _).trans
    ((add_le_add (correction xp (by linarith) χ) p).trans ?_)
  apply le_trans _ (allowance hx)
  have u : 1 ≤ U X^2 := one_le_pow₀ (growth hx).1
  linarith only [mul_le_mul_of_nonneg_right u (sqrt_nonneg X),sqrt_nonneg X]
#print axioms ap
end A17
