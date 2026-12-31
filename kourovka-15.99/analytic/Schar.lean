import Interface
import Twist
import Rescale
open Real
open scoped ArithmeticFunction.vonMangoldt
namespace A17
theorem schar {a : ℝ} (ha : 0 < a) (X : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Schar χ (fun n => ((Λ n * phi (n / Y X a) : ℝ) : ℂ)) 0 = ((2*a:ℝ):ℂ)*T X a χ := by
  unfold Schar T
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have e : ((n:ℝ)/Y X a)^2 = 2*a*((n:ℝ)/X)^2 := by
    rw [Y,div_div_eq_mul_div,div_pow,mul_pow,sq_sqrt (by positivity)]
    ring
  simp only [mul_zero,A17Local.e_zero,mul_one,twist,W,K,phi,e,
    show -(2*a*((n:ℝ)/X)^2)/2 = -a*((n:ℝ)/X)^2 by ring]
  push_cast
  ring
#print axioms schar
end A17
