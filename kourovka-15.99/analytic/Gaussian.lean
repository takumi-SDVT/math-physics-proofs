import Budget
import Reduction
import Onset
import Norm
open Real MeasureTheory
noncomputable section
namespace A17
def C (X : ℝ) := X * B2 / 6
theorem gaussian {X : ℝ} (hx : 4*10^22 ≤ X)
    (ha : G X (1-H X) ≤ C X * (shape (1-H X) + H X^2/100))
    (hb : C X * (1-H X^2/100) ≤ G X 1)
    (hd : G X 3 ≤ C X * 0.193) : Target X := by
  obtain ⟨xp,hp,hh,he⟩ := onset hx
  have hc : 0 ≤ C X := by unfold C B2; positivity
  refine (reduction xp hp (by linarith) he).trans ((budget hc hp hh he ha hb hd).trans_eq ?_)
  unfold C
  ring
#print axioms gaussian
end A17
