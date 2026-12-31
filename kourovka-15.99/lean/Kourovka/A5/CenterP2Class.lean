import Kourovka.A5.CentralCyclicClass
import Kourovka.A5.CentralElementaryClass

namespace Kourovka1599.A5.CenterP2Class
open Subgroup Kourovka.A5.CentralModels
open CentralPower
open Kourovka.A5.CentralCyclicClass Kourovka.A5.CentralElementaryClass
variable {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem center_exponent_of_not_cyclic (ctx : BranchIContext G p)
    (hn : ¬ IsCyclic (center G)) : ∀ z : center G, z ^ p = 1 := by
  intro z
  have hp : p.Prime := Fact.out
  have hd : orderOf z ∣ p ^ 2 := ctx.hZ ▸ orderOf_dvd_natCard z
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow hp).mp hd
  interval_cases k
  · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [h,pow_zero]; exact one_dvd _)
  · simpa [h] using pow_orderOf_eq_one z
  · exact False.elim (hn (isCyclic_of_orderOf_eq_card z (h.trans ctx.hZ.symm)))

theorem center_p2_class (ctx : BranchIContext G p) :
    ∃! i : I, Nonempty (G ≃* IModel p i) := by
  have hp : p.Prime := Fact.out
  have hex : ∃ i : I, Nonempty (G ≃* IModel p i) := by
    by_cases hc : IsCyclic (center G)
    · rcases central_cyclic_class ctx hc with h0 | h1
      · exact ⟨.C0,h0⟩
      · exact ⟨.C1,h1⟩
    · obtain ⟨i,_,hi⟩ := exists_elementary_model ctx (center_exponent_of_not_cyclic ctx hc)
      exact ⟨i,hi⟩
  obtain ⟨i,⟨ei⟩⟩ := hex
  exact ⟨i,⟨ei⟩,fun j ⟨ej⟩ => models_distinct hp ctx.hp3 j i (ej.symm.trans ei)⟩

#print axioms center_exponent_of_not_cyclic
#print axioms center_p2_class
end Kourovka1599.A5.CenterP2Class
