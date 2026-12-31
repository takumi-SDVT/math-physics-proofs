import JProof.Final
import Kourovka.Analytic.JFourierJoin

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory
theorem actual_J_lower : 1.54 < (∫ y : ℝ, A17Local.e (-y) * Jproduct y).re := by
  rw [← J_inversion, Complex.ofReal_re]
  exact Cert.J_gt
#print axioms actual_J_lower
end Kourovka.Analytic
