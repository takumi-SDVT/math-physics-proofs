import Kourovka.FinalRangeGlue
import Kourovka.R8Soundness
import Kourovka.R4Coverage
import Kourovka.R7Arithmetic
import Kourovka.R23ArithmeticBridge
import Kourovka.A8.F5KernelChoice
import Kourovka.Production.ClosedBridgeOffers
import R8Production
import R12AnalyticUpstreamV2

/-!
Final zero-explicit-hypothesis assembly CANDIDATE. This is intentionally kept
under drafts until the actual production modules and upstream V2 joint build
exist. No synthetic arithmetic, analytic or group-theoretic axioms.
The stage3 lower endpoint is 71036188131, not the older 113341017634.
-/
namespace Kourovka1599

theorem original_closed_candidate : OriginalStatement := by
  let F : F5Statement := Kourovka.A8.F5KernelChoice.f5_statement
  let C : Bridge.ProductionBridgeOffers := Bridge.closedBridgeOffers
  have base : Bridge.BaseOffer 300000000 2000000000000 680000000000000000
      120000000000000000000000 147000000 213000000 :=
    Bridge.seed_data_to_base_offer 300000000 2000000000000 680000000000000000
      120000000000000000000000 147000000 213000000
      (by decide) (by decide) (by decide) (by decide) C.seed
  exact original_of_actual_ranges
    (R8Soundness.coverage_of_arithmetic R8Production.covered)
    R4Coverage.covered
    (R23ArithmeticBridge.coverage_of_arithmetic (by decide : 5 < 1000000)
      R7Arithmetic.covered)
    (bridge_extended_from_offers F
      (fun t hl hu b => C.stage3 b t hl hu)
      (fun t hl hu a => C.stage2 a t hl hu)
      (fun t hl hu e => C.stage1 e t hl hu)
      base)
    F r12_analytic_unconditional

#check (original_closed_candidate : ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ gnu n = k)
#print axioms original_closed_candidate

end Kourovka1599
