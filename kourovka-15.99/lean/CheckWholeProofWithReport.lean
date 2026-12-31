import drafts.WholeProofClosedDraft
import Kourovka.FinalRangeGlue
import Kourovka.R8Soundness
import Kourovka.R4Coverage
import Kourovka.R7Arithmetic
import Kourovka.R23ArithmeticBridge
import Kourovka.A8.F5KernelChoice
import Kourovka.Production.CompleteOffers
import Kourovka.Production.ClosedBridgeOffers
import R8Production
import R12AnalyticUpstreamV2

/-!
W1599-17 Final Whole-Proof Boundary Check Candidate (Neon A static audit, 2026-12-30).
Do NOT add `module` header (R12 Run A / final draft are non-module).
Run AFTER all 6 branch/helper builds and R12 fresh pass:
  1. leanchecker <FinalModule>
  2. lean CheckWholeProof.lean
Verify exit code 0, empty stderr, exact expanded type, and axioms subset of
  [propext, Classical.choice, Quot.sound]
for EVERY declaration printed below.
-/

-- 1. Branch terminals & helpers (exact fully-qualified types)
#check (R8Production.covered :
  ∀ k : ℕ, 1 ≤ k → k < 1621132 → R8DAG.ValueReach k)

#check (Kourovka1599.R8Soundness.coverage_of_arithmetic :
  (∀ k : ℕ, 1 ≤ k → k < 1621132 → R8DAG.ValueReach k) →
  Kourovka1599.FiniteCoverage 1 1621131)

#check (Kourovka1599.R4Coverage.covered :
  Kourovka1599.FiniteCoverage 1621132 16214113)

#check (Kourovka1599.R7Arithmetic.covered :
  ∀ k : ℕ, 16182384 ≤ k → k ≤ 71036606203 →
    ∃ R t : ℕ, Nonempty (Kourovka1599.LowSeedPairs.Triple 1000000 R t) ∧
      (if k % 2 = 1 then k else k + 9) = 1039 + 16 * R + 17 * ((t - 1) / 3))

#check (Kourovka1599.R23ArithmeticBridge.coverage_of_arithmetic :
  ∀ {X lo hi : ℕ}, 5 < X →
    (∀ k : ℕ, lo ≤ k → k ≤ hi →
      ∃ R t : ℕ, Nonempty (Kourovka1599.LowSeedPairs.Triple X R t) ∧
        (if k % 2 = 1 then k else k + 9) = 1039 + 16 * R + 17 * ((t - 1) / 3)) →
    Kourovka1599.FiniteCoverage lo hi)

#check (Kourovka.A8.F5KernelChoice.f5_statement :
  Kourovka1599.F5Statement)

#check (Kourovka1599.Bridge.productionOffers :
  Kourovka1599.Bridge.SeedData 300000000 147000000 213000000 →
  Kourovka1599.Bridge.ProductionBridgeOffers)

#check (Kourovka1599.Bridge.closedBridgeOffers :
  Kourovka1599.Bridge.ProductionBridgeOffers)

#check (_root_.r12_analytic_unconditional :
  Kourovka1599.AnalyticStatement)

-- 2. Final assembled theorem: both named OriginalStatement and expanded statement with Kourovka1599.gnu
#check (Kourovka1599.original_closed_candidate :
  Kourovka1599.OriginalStatement)

#check (Kourovka1599.original_closed_candidate :
  ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ Kourovka1599.gnu n = k)

-- 3. Axiom audits (must contain only a subset of [propext, Classical.choice, Quot.sound])
#print axioms Kourovka1599.original_closed_candidate
#print axioms R8Production.covered
#print axioms Kourovka1599.R8Soundness.coverage_of_arithmetic
#print axioms Kourovka1599.R4Coverage.covered
#print axioms Kourovka1599.R7Arithmetic.covered
#print axioms Kourovka1599.R23ArithmeticBridge.coverage_of_arithmetic
#print axioms Kourovka.A8.F5KernelChoice.f5_statement
#print axioms Kourovka1599.Bridge.productionOffers
#print axioms Kourovka1599.Bridge.closedBridgeOffers
#print axioms _root_.r12_analytic_unconditional

#check (fun (k : Nat) (hk : 0 < k) => Kourovka1599.original_closed_candidate k hk)
