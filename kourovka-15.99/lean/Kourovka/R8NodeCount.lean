import Kourovka.R8RootCatalogue

/-! Exact actual node-model cardinality. The sole still-open numerical
input is the elementary action support-orbit count for a child model;
all non-elementary types are shown to contribute one, not assumed. -/
noncomputable section
namespace Kourovka1599.R8NodeCount
open R8Catalogue R8RootCatalogue F5GroupOrbit
open scoped BigOperators

abbrev Orbits (K H : Type*) [Group K] [Group H] :=
    Quotient (ActionOrbitSetoid K H)

instance orbitFinite {K H : Type*} [Group K] [Group H] [Finite K] [Finite H] :
    Finite (Orbits K H) := by
  letI : Finite (MulAut K) := Finite.of_injective (fun a : MulAut K => (a : K→K)) DFunLike.coe_injective
  letI : Finite (H→*MulAut K) := Finite.of_injective
    (fun f : H→*MulAut K => (f : H→MulAut K)) DFunLike.coe_injective
  exact Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective

variable {q d m : ℕ} [Fact q.Prime] [Fact (3<q)]
variable (K : RootCat q d) (H : Catalogue m)

def IsFree (t : SDIndex K.toCatalogue H) : Prop :=
  t.2.2 = Quotient.mk _ 1

def freeEquiv : {t : SDIndex K.toCatalogue H // IsFree K H t} ≃ K.I × H.I where
  toFun t := (t.1.1,t.1.2.1)
  invFun ij := ⟨⟨ij.1,ij.2,Quotient.mk _ 1⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨i,j,a⟩,h⟩
    have he : a=Quotient.mk _ 1 := h
    subst a
    rfl
  right_inv := fun _=>rfl

theorem free_count : Nat.card {t : SDIndex K.toCatalogue H // IsFree K H t} =
    Nat.card K.I * Nat.card H.I := by rw [Nat.card_congr (freeEquiv K H),Nat.card_prod]

theorem nonelt_card_one (hd : 0<d)
    (hdeg : ∀ p,p.Prime → p∣m → p≠q ∧ d≤orderOf (q : ZMod p))
    (i : K.I) (j : H.I) (hi : i≠K.elt) :
    Nat.card (Orbits (K.model i) (H.model j))=1 := by
  have htr (ρ : H.model j→*MulAut (K.model i)) : ρ=1 := by
    by_contra hn
    have h := R8ForestProduct.nontrivial_action_elementary ρ hd (K.card_eq i)
      (fun p hp hdiv =>hdeg p hp (H.card_eq j ▸ hdiv)) hn
    exact hi (elementary_tag q K i h.1 h.2)
  have hsub : Subsingleton (Orbits (K.model i) (H.model j)) := ⟨by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rename_i ρ σ
    rw [htr ρ,htr σ]⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub,⟨Quotient.mk _ 1⟩⟩

theorem node_count (hd : 0<d) (hbig : m<q)
    (hdeg : ∀ p,p.Prime → p∣m → p≠q ∧ d≤orderOf (q : ZMod p))
    [Fintype H.I] (free : H.I→ℕ)
    (hact : ∀ j,Nat.card (Orbits (K.model K.elt) (H.model j))=2^(free j)) :
    gnu (q^d*m) = (Nat.card K.I - 1)*Nat.card H.I + ∑ j,2^(free j) := by
  classical
  letI : Fintype K.I := Fintype.ofFinite K.I
  let C := extend K.toCatalogue H (Fact.out : q.Prime) hbig
  rw [gnu_eq C]
  change Nat.card (SDIndex K.toCatalogue H)=_
  rw [Nat.card_sigma]
  simp_rw [Nat.card_sigma]
  rw [Finset.sum_comm]
  have hrow (j : H.I) : ∑ i : K.I,Nat.card (Orbits (K.model i) (H.model j)) =
      (Nat.card K.I-1)+2^(free j) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ K.elt)]
    rw [hact]
    have he : ∑ i ∈ (Finset.univ : Finset K.I).erase K.elt,
       Nat.card (Orbits (K.model i) (H.model j)) =
       ∑ i ∈ (Finset.univ : Finset K.I).erase K.elt, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact nonelt_card_one K H hd hdeg i j (Finset.mem_erase.mp hi).1
    rw [he,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ K.elt),
      Finset.card_univ,Nat.card_eq_fintype_card]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  ring

#print axioms free_count
#print axioms nonelt_card_one
#print axioms node_count
end Kourovka1599.R8NodeCount
