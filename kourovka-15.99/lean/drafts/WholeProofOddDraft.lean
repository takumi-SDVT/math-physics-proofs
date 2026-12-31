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
Odd-order strengthening of the final assembly. NOT YET RUN.
Same imports and same branch theorems as WholeProofClosedDraft.lean; no existing file is changed.
The range split is that of `original_of_actual_ranges`, without the final
weakening step `oddOrder_implies_original`.
-/
namespace Kourovka1599

theorem oddOrder_of_actual_ranges
    (h8 : FiniteCoverage 1 1621131)
    (h4 : FiniteCoverage 1621132 16214113)
    (h7 : FiniteCoverage 16182384 71036606203)
    (hB : FiniteCoverage 71036188131 (2*10^24-1))
    (hF : F5Statement) (hA : AnalyticStatement) : OddOrderStatement := by
  intro k hk
  by_cases h₈ : k≤1621131
  · exact h8 k (by omega) h₈
  by_cases h₄ : k≤16214113
  · exact h4 k (by omega) h₄
  by_cases h₇ : k≤71036606203
  · exact h7 k (by omega) h₇
  by_cases hb : k<2*10^24
  · exact hB k (by omega) (by omega)
  · exact tail_from_F5 hF hA k (by omega)

theorem oddOrder_closed_candidate : OddOrderStatement := by
  let F : F5Statement := Kourovka.A8.F5KernelChoice.f5_statement
  let C : Bridge.ProductionBridgeOffers := Bridge.closedBridgeOffers
  have base : Bridge.BaseOffer 300000000 2000000000000 680000000000000000
      120000000000000000000000 147000000 213000000 :=
    Bridge.seed_data_to_base_offer 300000000 2000000000000 680000000000000000
      120000000000000000000000 147000000 213000000
      (by decide) (by decide) (by decide) (by decide) C.seed
  exact oddOrder_of_actual_ranges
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

#check (oddOrder_closed_candidate :
  ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ Odd n ∧ gnu n = k)
#print axioms oddOrder_closed_candidate

end Kourovka1599
