import Kourovka.R7TrimLadder
import Kourovka.R7SeedAll
namespace Kourovka1599.R7Arithmetic
open LowSeedPairs
theorem covered : ∀ k, 16182384 ≤ k → k ≤ 71036606203 → ∃ R t : Nat, Nonempty (Triple 1000000 R t) ∧ (if k%2=1 then k else k+9) = 1039+16*R+17*((t-1)/3) :=
  R7TrimLadder.actualLadder R7SeedAll.all_seeds
#print axioms covered
end Kourovka1599.R7Arithmetic
