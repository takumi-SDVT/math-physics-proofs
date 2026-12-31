import Growth
open Real
noncomputable section
namespace A17
def Y (X a : ℝ) := X/√(2*a)
theorem rescale {X a : ℝ} (hx : 4*10^22 ≤ X) (ha : 0.99 ≤ a) (hb : a ≤ 3) :
    10^22 ≤ Y X a ∧ Y X a ≤ X ∧ log (Y X a) + 0.347 ≤ 54*U X := by
  have xp := (onset hx).1
  have ap : 0 < a := by linarith
  have r : 1 ≤ √(2*a) := by rw [le_sqrt (by norm_num) (by positivity)]; linarith
  have s : √(2*a) ≤ 4 := by rw [sqrt_le_iff]; constructor <;> linarith
  have y : Y X a ≤ X := div_le_self xp.le r
  refine ⟨?_, y, (add_le_add_left (log_le_log (by unfold Y; positivity) y) _).trans (growth hx).2.1⟩
  rw [Y, le_div_iff₀ (by positivity)]
  linarith
#print axioms rescale
end A17
