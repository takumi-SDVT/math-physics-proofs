import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace Kourovka1599.A5.CenterSplit
open Subgroup QuotientGroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

private theorem qcard (hG : Nat.card G = p^4) (k : ℕ) (hk : k ≤ 4)
    (hZ : Nat.card (center G) = p^k) :
    Nat.card (G ⧸ center G) = p^(4-k) := by
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k)
  rw [← hZ, ← card_eq_card_quotient_mul_card_subgroup, hG, hZ, ← pow_add]
  congr 1
  omega

theorem center_card_cases (hG : Nat.card G = p^4)
    (hn : ¬ IsMulCommutative G) :
    Nat.card (center G) = p ∨ Nat.card (center G) = p^2 := by
  obtain ⟨k,hk,hZ⟩ := IsPGroup.card_center_eq_prime_pow hG (by decide)
  have hd : p^k ∣ p^4 := by
    rw [← hG, ← hZ]
    exact card_subgroup_dvd_card (center G)
  have hle : k ≤ 4 := by
    apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
    exact Nat.le_of_dvd (pow_pos hp.out.pos _) hd
  have hq := qcard hG k hle hZ
  interval_cases k
  · left; simpa using hZ
  · exact Or.inr hZ
  · exfalso
    have hq' : Nat.card (G ⧸ center G) = p := by simpa using hq
    haveI : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card hq'
    exact hn (isMulCommutative_of_isCyclic_quotient_center_self G)
  · exfalso
    have hq' : Nat.card (G ⧸ center G) = 1 := by simpa using hq
    haveI : IsCyclic (G ⧸ center G) := isCyclic_of_card_dvd_prime (p := p) (by rw [hq']; exact one_dvd _)
    exact hn (isMulCommutative_of_isCyclic_quotient_center_self G)

theorem center_quotient_plane_data (hG : Nat.card G = p^4)
    (hZ : Nat.card (center G) = p^2) (hn : ¬ IsMulCommutative G) :
    Nat.card (G ⧸ center G) = p^2 ∧ IsMulCommutative (G ⧸ center G) ∧
       ∀ g : G ⧸ center G, g^p = 1 := by
  have hc : Nat.card (G ⧸ center G) = p^2 := qcard hG 2 (by decide) hZ
  refine ⟨hc,IsPGroup.isMulCommutative_of_card_eq_prime_sq hc,?_⟩
  intro g
  have hd : orderOf g ∣ p^2 := by rw [← hc]; exact _root_.orderOf_dvd_natCard g
  obtain ⟨k,hk,ho⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  interval_cases k
  · have e : orderOf g ∣ p := by rw [ho,pow_zero]; exact one_dvd _
    exact orderOf_dvd_iff_pow_eq_one.mp e
  · rw [← pow_one p, ← ho]
    exact pow_orderOf_eq_one _
  · exfalso
    haveI : IsCyclic (G ⧸ center G) := isCyclic_of_orderOf_eq_card g (ho.trans hc.symm)
    exact hn (isMulCommutative_of_isCyclic_quotient_center_self G)

#print axioms center_card_cases
#print axioms center_quotient_plane_data
end Kourovka1599.A5.CenterSplit
