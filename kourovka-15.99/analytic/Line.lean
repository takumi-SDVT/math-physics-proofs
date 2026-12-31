import Windows
open Real A17.Raw
namespace A17
theorem line {u : ℝ} (hu : 1 ≤ u) {B : ℝ → ℝ} (hb : Small B u) :
    E1g B (300*u) (2*π*0.6647) (2*π*0.1707) ≤ 5100*u^2 := by
  have up : 0 < u := by linarith
  have z : ZLg B (300*u) ≤ 120*u := windows hu hb (by positivity) le_rfl (by norm_num)
  have j : 2 * ((Jl (300*u):ℝ)*3.48) ≤ 610*u := by
    unfold Jl
    push_cast
    have hf := Nat.floor_le (show 0 ≤ 300*u/3.48 by positivity)
    generalize (⌊300*u/3.48⌋₊ : ℝ) = y at hf ⊢
    rw [le_div_iff₀ (by norm_num)] at hf
    linarith
  have r : √(2*π*0.6647*(2*((Jl (300*u):ℝ)*3.48))) ≤ 51*u := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 2*3.15*0.6647*(610*u) := by gcongr; exact pi_lt_d2.le
      _ ≤ _ := by nlinarith
  have s : √(2*π*0.1707*(2*((Jl (300*u):ℝ)*3.48))) ≤ 26*u := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 2*3.15*0.1707*(610*u) := by gcongr; exact pi_lt_d2.le
      _ ≤ _ := by nlinarith
  unfold E1g
  refine (mul_le_mul z (add_le_add (mul_le_mul_of_nonneg_left r
    (show 0 ≤ (1:ℝ)/3.48 by norm_num)) s) (by positivity) (by positivity)).trans ?_
  linarith [sq_nonneg u]
#print axioms line
end A17
