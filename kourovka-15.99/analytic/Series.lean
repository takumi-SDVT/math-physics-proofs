import Kernel
open Real
namespace A17
theorem coeff_norm {X : ℝ} (hx : 0 < X) (n : ℕ) : ‖coeff X n‖ = F X (1/2) n := by
  unfold coeff F K b
  split
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by split <;> positivity)]
    split
    · ring_nf
    · rename_i ht
      have hn : 0 < n := by omega
      exact (ht (by positivity)).elim
  · simp
#print axioms coeff_norm
end A17
