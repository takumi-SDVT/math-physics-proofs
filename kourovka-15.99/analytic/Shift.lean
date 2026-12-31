import Scale
import Kernel
open Real
namespace A17
theorem shift {X t h : ℝ} (hx : 0 < X) (ht : 0 < t) (hh : 0 < h)
    (he : 4*h*(log X + 0.347) = 1) :
    log (X*t) * t^2 ≤ (exp (h*t^2)-1)/(4*h^2) - 1/2 + exp (-2*t^2)/2 := by
  rw [log_mul hx.ne' ht.ne']
  have a : (log X + 0.347)*t^2 + (t^2)^2/8 ≤ (exp (h*t^2)-1)/(4*h^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [quadratic_le_exp_of_nonneg (show 0 ≤ h*t^2 by positivity),
      congrArg (fun z : ℝ => z * (h*t^2)) he]
  linarith only [scale ht, a]
#print axioms shift
end A17
