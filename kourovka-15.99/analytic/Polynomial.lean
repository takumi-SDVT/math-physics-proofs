import Errors
open Real A17.Raw
namespace A17
def Small (B : ℝ → ℝ) (u : ℝ) := ∀ t : ℝ, 0 ≤ t → t ≤ 300*u+3.48 →
  0 < B t ∧ B t ≤ 10^47*u^11
theorem small {u : ℝ} (hu : 1 ≤ u) {q : ℕ} (h1 : 1 ≤ q) (hq : q ≤ 12) :
    Small (BP q) u ∧ Small BPz2 u := by
  have l : (1:ℝ) ≤ q := by exact_mod_cast h1
  have h : (q:ℝ) ≤ 12 := by exact_mod_cast hq
  have qu : (0:ℝ) < q := by linarith
  have up : 0 < u := by linarith
  constructor <;> intro t ht htu
  · unfold BP
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast, abs_of_nonneg ht]
    push_cast
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 1400*(12:ℝ)^9*(12+1)*(330*u)*(400*u)^10 := by
        have r : 1.25 * (t + 11) ≤ 400*u := by linarith
        gcongr <;> linarith
      _ ≤ _ := by linarith only [pow_pos up 11]
  · unfold BPz2
    rw [abs_of_nonneg ht]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 9200*(330*u)*(400*u)^9+20*(330*u)^3*(400*u)^2 := by
        have r : 1.25 * (t + 11) ≤ 400*u := by linarith
        gcongr <;> linarith
      _ ≤ _ := by
        linarith only [pow_le_pow_right₀ hu (by decide : 10 ≤ 11),
          pow_le_pow_right₀ hu (by decide : 5 ≤ 11), pow_pos up 11]
#print axioms small
end A17
