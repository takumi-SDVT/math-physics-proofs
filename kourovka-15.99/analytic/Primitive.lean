import ErrorBound
import MainScale
import Schar
open Real
namespace A17
theorem primitive {X a : ℝ} (hx : 4*10^22 ≤ X) (ha : 0.99 ≤ a) (hb : a ≤ 3)
    (hm : MajorAt (300*U X)) {q : ℕ} [NeZero q] (hq : q ≤ 12)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ‖T X a χ - (if q = 1 then (4:ℂ)*↑(C X * shape a) else 0)‖ ≤ 3000*U X^2*√X := by
  have ap : 0 < a := by linarith
  obtain ⟨y,yx,yl⟩ := rescale hx ha hb
  have g := (hm (x:=Y X a) (by linarith) hq χ hp)
  unfold Bound at g
  rw [zero_div, neg_zero, mass, schar ap] at g
  have e : (if q = 1 then ((√π/√2 : ℝ):ℂ)*↑(Y X a) else 0) =
      ((2*a:ℝ):ℂ)*(if q = 1 then (4:ℂ)*↑(C X*shape a) else 0) := by
    split
    · exact_mod_cast mainScale ap X
    · simp
  rw [e, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at g
  have b := g.trans (errorBound y (growth hx).1 yl (Nat.pos_of_ne_zero (NeZero.ne q)) hq)
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  refine b.trans ?_
  calc
    _ ≤ 5103*U X^2*√X := mul_le_mul_of_nonneg_left (sqrt_le_sqrt yx) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ U X^2 * √X by positivity), show 0 ≤ U X^2 * √X by positivity]
#print axioms primitive
end A17
