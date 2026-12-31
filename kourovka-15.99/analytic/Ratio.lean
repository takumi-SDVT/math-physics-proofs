import Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Real Set
namespace A17
theorem ratio {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (1+u)*log u ≤ 2*(u-1) := by
  let f := fun x : ℝ => (1+x)*log x - 2*(x-1)
  have d (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (1*log x + (1+x)*x⁻¹ - 2*1) x :=
    (((hasDerivAt_id' x).const_add 1).mul (hasDerivAt_log hx.ne')).sub
      (((hasDerivAt_id' x).sub_const 1).const_mul 2)
  have m : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx => (d x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have h : 0 < x := interior_subset hx
    rw [(d x h).deriv]
    have l := log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [log_inv] at l
    nlinarith [mul_inv_cancel₀ h.ne']
  have g := m (show u ∈ Ioi (0:ℝ) from hu) (show (1:ℝ) ∈ Ioi 0 by simp) hu1
  simpa [f, sub_nonpos] using g
#print axioms ratio
end A17
