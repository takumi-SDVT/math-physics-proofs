import Shift
open Real
open ArithmeticFunction (vonMangoldt_le_log)
open scoped ArithmeticFunction.vonMangoldt
namespace A17
theorem point {X h : ℝ} (hx : 0 < X) (hh : 0 < h)
    (he : 4*h*(log X + 0.347) = 1) (n : ℕ) :
    term X n ≤ (F X (1-h) n - F X 1 n)/(4*h^2) - F X 1 n/2 + F X 3 n/2 := by
  unfold term F K
  split
  · have hn : 0 < n := by omega
    let t := (n:ℝ)/X
    have ht : 0 < t := by unfold t; positivity
    have s := shift hx ht hh he
    rw [show X*t = n by unfold t; field_simp] at s
    rw [b_sq ht]
    change Λ n ^ 2 * (t^4 * exp (-(t^2))) ≤ _
    have a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (vonMangoldt_le_log (n := n)) (sq_nonneg t) |>.trans s)
      (show 0 ≤ Λ n * t^2 * exp (-(t^2)) by positivity)
    rw [show -(1-h)*t^2 = h*t^2 + -(t^2) by ring,
        show -(3:ℝ)*t^2 = -2*t^2 + -(t^2) by ring, exp_add, exp_add]
    convert a using 1 <;> unfold t <;> ring
  · simp
#print axioms point
end A17
