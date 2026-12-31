import Kourovka.A5.ElementaryModel
import Mathlib.Algebra.GroupWithZero.Action.End

/-! The exact non-elementary p⁴ model cannot have a prime actor whose
multiplicative order of p modulo the actor is at least 3. -/
noncomputable section
namespace Kourovka1599.A5.HighDegreeExclusion

open Kourovka1599.A5.P4Count Kourovka1599.A5.ElementaryModel
open Subgroup

variable {p x : ℕ} [Fact p.Prime] [Fact x.Prime] [Fact (3<p)]

theorem dvd_pow_sub_one_iff (j : ℕ) :
    x∣p^j-1 ↔ orderOf (p : ZMod x) ∣ j := by
  have hp1 : 1≤p^j := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [orderOf_dvd_iff_pow_eq_one,← Nat.cast_pow]
  rw [← ZMod.natCast_eq_zero_iff (p^j-1) x, Nat.cast_sub hp1,Nat.cast_one,sub_eq_zero]

theorem high_no_order (i : Tag) (he : i≠ .inl 0) (hxR : x≠p)
    (hdeg : 3≤orderOf (p : ZMod x)) (σ : MulAut (model p i)) :
    orderOf σ ≠ x := by
  intro ho
  let G := model p i
  have hG : Nat.card G=p^4 := model_card p i
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let Q := zpowers σ
  have hQ : Nat.card Q=x := (Nat.card_zpowers σ).trans ho
  letI : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; exact (Fact.out : x.Prime).ne_zero)
  letI : MulDistribMulAction Q G := MulDistribMulAction.compHom G Q.subtype
  have hPg : IsPGroup x Q := IsPGroup.of_card (n:=1) (by rwa [pow_one])
  have hne : ¬ ((∀ a b : G,a*b=b*a) ∧ ∀ g : G,g^p=1) := fun h => he ((elementary_iff p i).mp h)
  have hn (j : ℕ) (hj : 0<j) (hsmall : j<orderOf (p : ZMod x)) : ¬ x∣p^j-1 := by
    intro h
    exact (Nat.not_le_of_lt hsmall) (Nat.le_of_dvd hj ((dvd_pow_sub_one_iff j).mp h))
  have htr : ∀ (q : Q) (g : G), q • g=g := by
    by_cases h3 : orderOf (p : ZMod x)=3
    · exact action_trivial_deg3 (P:=G) (Q:=Q) (Fact.out : p.Prime) hxR hPg hG hne
        (by simpa using hn 1 (by decide) (by omega))
        (hn 2 (by decide) (by omega)) ((dvd_pow_sub_one_iff 3).mpr (by rw [h3]))
    · exact action_trivial_deg4 (P:=G) (Q:=Q) (Fact.out : p.Prime) hxR hPg hG hne
        (fun j hj hj3 => hn j (by omega) (by omega))
  have hs : σ=1 := by
    ext g
    exact htr ⟨σ,mem_zpowers σ⟩ g
  exact (Fact.out : x.Prime).ne_one (by simpa [hs] using ho.symm)

#print axioms dvd_pow_sub_one_iff
#print axioms high_no_order
end Kourovka1599.A5.HighDegreeExclusion
