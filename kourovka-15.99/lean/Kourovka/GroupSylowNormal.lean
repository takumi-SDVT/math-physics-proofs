import Mathlib.GroupTheory.Sylow

/-!
Duet draft (not yet assigned). First building block for the F5 / R2 / R3 normal Hall step:
a Sylow p-subgroup is normal as soon as no divisor `d > 1` of its index is `≡ 1 [MOD p]`.
-/

namespace Kourovka1599

theorem sylow_normal_of_no_divisor_cong_one {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (h : ∀ d : ℕ, d ∣ (P : Subgroup G).index → d ≡ 1 [MOD p] → d = 1) :
    (P : Subgroup G).Normal := by
  have h1 : Nat.card (Sylow p G) = 1 :=
    h _ P.card_dvd_index (card_sylow_modEq_one p G)
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h1).1
  exact P.normal_of_subsingleton

/-- The simple size criterion: if the index is smaller than `p`, the Sylow subgroup is normal. -/
theorem sylow_normal_of_index_lt {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (h : (P : Subgroup G).index < p) :
    (P : Subgroup G).Normal := by
  apply sylow_normal_of_no_divisor_cong_one P
  intro d hd hmod
  have hpos : 0 < (P : Subgroup G).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hdle : d ≤ (P : Subgroup G).index := Nat.le_of_dvd hpos hd
  have hdlt : d < p := lt_of_le_of_lt hdle h
  have h1lt : 1 < p := (Fact.out : p.Prime).one_lt
  have : d % p = 1 % p := hmod
  rw [Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt h1lt] at this
  exact this

#print axioms sylow_normal_of_no_divisor_cong_one
#print axioms sylow_normal_of_index_lt

end Kourovka1599
