import Kourovka.R7LadderShards.Lane0
import Kourovka.R7LadderShards.Lane1
import Kourovka.R7LadderShards.Lane2
import Kourovka.R7LadderShards.Lane3
import Kourovka.R7LadderShards.Lane4
import Kourovka.R7LadderShards.Lane5
import Kourovka.R7LadderShards.Lane6
import Kourovka.R7LadderShards.Lane7
namespace Kourovka1599.R7TrimLadder
open LowLadderOffers LowSeedPairs
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
def ls : Fin 8 → Nat := ![16182399, 16181073, 16181379, 16181141, 16181447, 16181753, 16181787, 16181277]
def hs : Fin 8 → Nat := ![71036840287, 71037056289, 71037032387, 71036606197, 71036891287, 71037325161, 71037391291, 71037255597]
theorem offers (c : Fin 8) : Offers 1000000 480000 560000 c (ls c) (hs c) := by
  fin_cases c
  · exact Kourovka1599.R7LadderShards.Lane0.covered
  · exact Kourovka1599.R7LadderShards.Lane1.covered
  · exact Kourovka1599.R7LadderShards.Lane2.covered
  · exact Kourovka1599.R7LadderShards.Lane3.covered
  · exact Kourovka1599.R7LadderShards.Lane4.covered
  · exact Kourovka1599.R7LadderShards.Lane5.covered
  · exact Kourovka1599.R7LadderShards.Lane6.covered
  · exact Kourovka1599.R7LadderShards.Lane7.covered
theorem endpoints : (∀ c, (ls c)%16 = residue c) ∧ (∀ c, (hs c)%16 = residue c) := by decide
theorem actualLadder (seeds : ∀ R, 480000 ≤ R → R ≤ 560000 → Nonempty (Seed 1000000 R)) :
    ∀ k, 16182384 ≤ k → k ≤ 71036606203 → ∃ R t : Nat, Nonempty (Triple 1000000 R t) ∧ (if k%2=1 then k else k+9) = 1039+16*R+17*((t-1)/3) :=
  triple_cover (by decide) ls hs seeds offers endpoints.1 endpoints.2 (by decide) (by decide)
#print axioms offers
#print axioms actualLadder
end Kourovka1599.R7TrimLadder
