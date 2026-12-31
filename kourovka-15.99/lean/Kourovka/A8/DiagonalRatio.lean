import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-! The common actor parameter cancels in the ratio of two shared labels;
the independent Frobenius shifts generate the join of the two cyclic subgroups. -/
noncomputable section
namespace Kourovka.A8.DiagonalRatio
open Subgroup QuotientGroup
variable {U : Type*} [CommGroup U]

def J (a b : U) : Subgroup U := zpowers a ⊔ zpowers b

def ratio (a b : U) (t : U×U) : U ⧸ J a b :=
  QuotientGroup.mk (t.2/t.1)

def RawRel (a b : U) (t s : U×U) : Prop :=
  ∃ (u : U) (k l : ℤ), t.1 = u*a^k*s.1 ∧ t.2 = u*b^l*s.2

theorem rawRel_iff_ratio (a b : U) (t s : U×U) :
    RawRel a b t s ↔ ratio a b t = ratio a b s := by
  change RawRel a b t s ↔ (QuotientGroup.mk (t.2/t.1) : U ⧸ J a b) =
    QuotientGroup.mk (s.2/s.1)
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨u,k,l,h1,h2⟩
    have h : t.2/t.1/(s.2/s.1) = a^(-k)*b^l := by
      rw [h1,h2]
      simp [div_eq_mul_inv, zpow_neg, mul_assoc, mul_comm, mul_left_comm]
      calc
        _ = (u*u⁻¹)*(s.2*s.2⁻¹)*(b^l*(a^k)⁻¹) := by ac_rfl
        _ = b^l*(a^k)⁻¹ := by simp
    rw [h]
    exact mul_mem_sup (zpow_mem_zpowers a (-k)) (zpow_mem_zpowers b l)
  · intro h
    obtain ⟨y,hy,z,hz,hh⟩ := Subgroup.mem_sup.mp h
    obtain ⟨k,rfl⟩ := hy
    obtain ⟨l,rfl⟩ := hz
    let u := t.1 / (a^(-k)*s.1)
    refine ⟨u,-k,l,?_,?_⟩
    · dsimp [u]; simp [div_eq_mul_inv, zpow_neg, mul_assoc, mul_comm, mul_left_comm]
    · calc
        t.2 = (t.2/t.1/(s.2/s.1))*(t.1/s.1)*s.2 := by simp [div_eq_mul_inv, zpow_neg, mul_assoc, mul_comm, mul_left_comm]
        _ = u*b^l*s.2 := by rw [←hh]; dsimp [u]; simp [div_eq_mul_inv, zpow_neg, mul_assoc, mul_comm, mul_left_comm]

def rawSetoid (a b : U) : Setoid (U×U) :=
  Setoid.ker (ratio a b)

theorem rawSetoid_iff (a b : U) (t s : U×U) :
    (rawSetoid a b).r t s ↔ RawRel a b t s :=
  (rawRel_iff_ratio a b t s).symm

def ratioEquiv (a b : U) : Quotient (rawSetoid a b) ≃ U ⧸ J a b := by
  let f : Quotient (rawSetoid a b) → U ⧸ J a b :=
    Quotient.lift (ratio a b) (fun _ _ h => h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro t s h
    refine Quotient.inductionOn₂ t s (fun _ _ h => Quotient.sound h) h
  · intro y
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨Quotient.mk _ (1,v),?_⟩
    change (QuotientGroup.mk (v / 1) : U ⧸ J a b) = QuotientGroup.mk v
    rw [div_one]

variable [Finite U] [IsCyclic U]

theorem join_card (a b : U) : Nat.card (J a b) = Nat.lcm (orderOf a) (orderOf b) := by
  let m := Nat.lcm (orderOf a) (orderOf b)
  have ha : orderOf a ∣ Nat.card (J a b) := by
    rw [← Nat.card_zpowers]
    exact card_dvd_of_le le_sup_left
  have hb : orderOf b ∣ Nat.card (J a b) := by
    rw [← Nat.card_zpowers]
    exact card_dvd_of_le le_sup_right
  have hm : m ∣ Nat.card (J a b) := Nat.lcm_dvd ha hb
  have hc : Nat.card (J a b) ∣ m := by
    let P : U →* U := ⟨⟨fun u => u^m,one_pow _⟩,fun u v => mul_pow u v _⟩
    have h1 : zpowers a ≤ P.ker :=
      zpowers_le.mpr (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _))
    have h2 : zpowers b ≤ P.ker :=
      zpowers_le.mpr (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _))
    have hJ : J a b ≤ P.ker := sup_le h1 h2
    obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (J a b))
    have hord : orderOf g = Nat.card (J a b) := by
      rw [← Nat.card_zpowers,hg,card_top]
    rw [←hord]
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Subtype.ext
    exact hJ g.property
  exact Nat.dvd_antisymm hc hm

theorem ratioQuot_card (a b : U) :
    Nat.card (Quotient (rawSetoid a b)) =
      Nat.card U / Nat.lcm (orderOf a) (orderOf b) := by
  rw [Nat.card_congr (ratioEquiv a b),←join_card,
    card_eq_card_quotient_mul_card_subgroup (J a b),Nat.mul_div_cancel _ Nat.card_pos]

#print axioms rawRel_iff_ratio
#print axioms ratioEquiv
#print axioms join_card
#print axioms ratioQuot_card
end Kourovka.A8.DiagonalRatio
