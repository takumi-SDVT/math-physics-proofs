import Kourovka.Analytic.ReducedDenominator
import A18Phase

noncomputable section
namespace Kourovka.Analytic.MajorCoeffJoin
open ReducedDenominator

/-- The principal character coefficient in the actual A18 major-arc theorem
is exactly the local coefficient in the actual singular series, not a second AP-density factor. -/
theorem principal_eq_local {m c A Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) :
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero (Nat.lcm m (Q / Q.gcd c)) := ⟨(Nat.lcm_pos hm (qMod_pos c hQ)).ne'⟩
    A18.C (Nat.dvd_lcm_left m (Q / Q.gcd c)) ((c : ℝ) * A / Q) =
      localCoeff m c A Q := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
  rw [localCoeff_eq_unitsMap_ker hm hQ]
  unfold A18.C
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [A17Local.e]
  congr 1
  simp only [A18.val, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  let z : ℂ := ((r.val.val : ZMod (dMod m c Q)).val : ℂ)
  change (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (z * ((c : ℂ) * A / Q)) = 2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) * A * z / Q)
  ring
#print axioms principal_eq_local
end Kourovka.Analytic.MajorCoeffJoin
