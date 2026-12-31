import Series
import Local
open MeasureTheory A17Local
noncomputable section
namespace A17
def S (X β : ℝ) := expTsum (coeff X) β
theorem absSum {X : ℝ} (hx : 0 < X) : Summable fun n => ‖coeff X n‖ := by
  simp_rw [coeff_norm hx]
  exact sumF hx (by norm_num)
theorem absPhase {X : ℝ} (hx : 0 < X) (β : ℝ) :
    Summable fun n : ℕ => ‖coeff X n * e (n * β)‖ := by
  simp_rw [norm_mul_e]
  exact absSum hx
theorem square (X : ℝ) (n : ℕ) : ‖coeff X n‖^2 = term X n := by
  unfold coeff term
  split <;> simp [mul_pow]
theorem summable_term {X : ℝ} (hx : 0 < X) : Summable (term X) := by
  simpa only [square] using summable_norm_sq_of_summable_norm (absSum hx)
theorem parseval {X : ℝ} (hx : 0 < X) :
    (∫ β in Set.Ioc (0:ℝ) 1, ‖S X β‖ ^ 2) = ∑' n, term X n := by
  simpa only [S, square] using setIntegral_norm_sq_expTsum (absSum hx)
#print axioms absSum
#print axioms absPhase
#print axioms square
#print axioms summable_term
#print axioms parseval
end A17
