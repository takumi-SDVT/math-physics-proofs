import Combine
import Tail
import Vertical
import Line
open Real A17.Raw
namespace A17
theorem errorBound {x u : ℝ} (hx : 10^22 ≤ x) (hu : 1 ≤ u)
    (hl : log x + 0.347 ≤ 54*u) {q : ℕ} (h1 : 1 ≤ q) (hq : q ≤ 12) :
    err932N q (300*u) 0 x * x ≤ 5103*u^2 * √x := by
  have xp : 0 < x := by linarith
  obtain ⟨n,z⟩ := small hu h1 hq
  have c {B : ℝ → ℝ} (hb : Small B u) : 112 * Z3g B 0 ≤ 13440*u := by
    have w : Z3g B 0 ≤ 120*u := windows hu hb le_rfl (by linarith) le_rfl
    linarith
  unfold err932N
  split
  · exact combine hx hu (tail xp hu hl z (by norm_num : (10:ℝ) ≤ 11)) (line hu z)
      (c z) (vertical h1 hq).2
  · exact combine hx hu (tail xp hu hl n le_rfl) (line hu n) (c n) (vertical h1 hq).1
#print axioms errorBound
end A17
