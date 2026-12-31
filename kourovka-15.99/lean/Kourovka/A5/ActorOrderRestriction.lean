import Kourovka.A5.HighDegreeExclusion
import Kourovka.A5.LocalDegreeTwo
import Kourovka.ActorCoordinates
import Mathlib.Data.Nat.Squarefree

/-! Restrict a squarefree cyclic actor on a non-elementary p⁴ kernel
to its sole permitted degree-two prime (or the trivial action). -/
noncomputable section
namespace Kourovka1599.A5.ActorOrderRestriction
open Kourovka1599.A5.P4Count Kourovka1599.A5.HighDegreeExclusion
open ActorCoordinates Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem prime_order_of_dvd_order (t : G) {x : ℕ} (hx : x.Prime)
    (hd : x∣orderOf t) : ∃ g : G, orderOf g=x := by
  letI : Fact x.Prime := ⟨hx⟩
  have h : x∣Nat.card (zpowers t) := by rw [Nat.card_zpowers]; exact hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' x h
  exact ⟨g.val,(orderOf_coe g).trans hg⟩

theorem order_eq_one_of_no_prime_order {A : ℕ} (hA : 0<A) (t : G)
    (hd : orderOf t∣A)
    (hno : ∀ x, x.Prime → x∣A → ∀ g : G, orderOf g≠x) : t=1 := by
  apply orderOf_eq_one_iff.mp
  by_contra h
  obtain ⟨x,hx,hxd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨g,hg⟩ := prime_order_of_dvd_order t hx hxd
  exact hno x hx (hxd.trans hd) g hg

theorem order_dvd_single_prime {A x : ℕ} (hs : Squarefree A) (hx : x.Prime)
    (t : G) (hd : orderOf t∣A)
    (hno : ∀ y, y.Prime → y∣A → y≠x → ∀ g : G, orderOf g≠y) :
    orderOf t∣x := by
  have hs' := hs.squarefree_of_dvd hd
  have hsub : (orderOf t).primeFactors ⊆ {x} := by
    intro y hy
    have hprime := Nat.prime_of_mem_primeFactors hy
    have hyd := Nat.dvd_of_mem_primeFactors hy
    have hyx : y=x := by
      by_contra hn
      obtain ⟨g,hg⟩ := prime_order_of_dvd_order t hprime hyd
      exact hno y hprime (hyd.trans hd) hn g hg
    simpa using hyx
  rw [← Nat.prod_primeFactors_of_squarefree hs']
  rcases Finset.subset_singleton_iff.mp hsub with h|h <;> rw [h] <;> simp

variable {p A x : ℕ} [Fact p.Prime] [Fact (3<p)] [NeZero A]

theorem nonelt_trivial_of_high_actor (i : Tag) (he : i≠.inl 0)
    (h : ∀ y, y.Prime → y∣A → y≠p ∧ 3≤orderOf (p : ZMod y))
    (ρ : C A →* MulAut (model p i)) : ρ=1 := by
  letI : Finite (model p i) := Nat.finite_of_card_ne_zero (by rw [model_card]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  apply (atGen_eq_one_iff ρ).mp
  apply order_eq_one_of_no_prime_order (NeZero.pos A)
    (ρ (g A)) (orderOf_dvd_iff_pow_eq_one.mpr (map_pow_card ρ))
  intro y hy hya σ
  letI : Fact y.Prime := ⟨hy⟩
  exact high_no_order i he (h y hy hya).1 (h y hy hya).2 σ

theorem nonelt_order_dvd_exception (i : Tag) (he : i≠.inl 0)
    (hs : Squarefree A) (hx : x.Prime)
    (h : ∀ y, y.Prime → y∣A → y≠x → y≠p ∧ 3≤orderOf (p : ZMod y))
    (ρ : C A →* MulAut (model p i)) : orderOf (ρ (g A))∣x := by
  letI : Finite (model p i) := Nat.finite_of_card_ne_zero (by rw [model_card]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  apply order_dvd_single_prime hs hx (ρ (g A))
    (orderOf_dvd_iff_pow_eq_one.mpr (map_pow_card ρ))
  intro y hy hya hyn σ
  letI : Fact y.Prime := ⟨hy⟩
  exact high_no_order i he (h y hy hya hyn).1 (h y hy hya hyn).2 σ

#print axioms nonelt_trivial_of_high_actor
#print axioms nonelt_order_dvd_exception
end Kourovka1599.A5.ActorOrderRestriction
