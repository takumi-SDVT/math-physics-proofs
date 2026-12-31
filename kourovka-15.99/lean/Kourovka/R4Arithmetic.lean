import Kourovka.R4SeedAll
import Kourovka.R4TrimLadder
namespace Kourovka1599.R4Arithmetic
open LowSeedPairs
theorem covered : ∀ k, 1621132 ≤ k → k ≤ 16214113 →
    ∃ R t : Nat, Nonempty (Triple 100000 R t) ∧
      (if k%2=1 then k else k+9) = 1039+16*R+17*((t-1)/3) :=
  R4TrimLadder.actualLadder R4SeedAll.all_seeds
#print axioms covered
end Kourovka1599.R4Arithmetic
