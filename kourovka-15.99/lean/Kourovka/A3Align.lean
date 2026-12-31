import Kourovka.SemidirectIso
import Kourovka.ComplementConjNilpotent

/-!
Duet. Connection of A3 (`A3.Alignable`) with complement conjugacy: for finite `K` nilpotent and
`gcd(|K|, |A|) = 1`, every isomorphism `K ⋊[ρ] A ≃* K ⋊[ρ'] A` is alignable, hence `ρ, ρ'`
are in the same `Aut K × Aut A` orbit.
-/

namespace Kourovka1599

open SemidirectProduct Subgroup

variable {K A : Type*} [Group K] [Group A] [Finite K] [Finite A] {ρ ρ' : A →* MulAut K}

theorem alignable_of_nilpotent [Group.IsNilpotent K] (h : Nat.Coprime (Nat.card K) (Nat.card A))
    (e : K ⋊[ρ] A ≃* K ⋊[ρ'] A) : A3.Alignable e := by
  set N : Subgroup (K ⋊[ρ'] A) := (inl : K →* K ⋊[ρ'] A).range
  have hNc : Nat.card N = Nat.card K := Nat.card_congr (MonoidHom.ofInjective inl_injective).toEquiv.symm
  have hH₁c : Nat.card (inr : A →* K ⋊[ρ'] A).range = Nat.card A :=
    Nat.card_congr (MonoidHom.ofInjective inr_injective).toEquiv.symm
  set H₂ : Subgroup (K ⋊[ρ'] A) := ((inr : A →* K ⋊[ρ] A).range).map e.toMonoidHom
  have hH₂c : Nat.card H₂ = Nat.card A := by
    rw [card_map_of_injective e.injective]
    exact Nat.card_congr (MonoidHom.ofInjective inr_injective).toEquiv.symm
  have hG : Nat.card (K ⋊[ρ'] A) = Nat.card K * Nat.card A := SemidirectProduct.card
  have : Finite (K ⋊[ρ'] A) := Nat.finite_of_card_ne_zero (by
    rw [hG]; exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  have hN : N.Normal := by
    rw [show N = (rightHom : K ⋊[ρ'] A →* A).ker from range_inl_eq_ker_rightHom]
    infer_instance
  have : Group.IsNilpotent N :=
    Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective (inl_injective (φ := ρ')))
  have hc₁ : IsComplement' N (inr : A →* K ⋊[ρ'] A).range :=
    isComplement'_of_coprime (by rw [hNc, hH₁c, hG]) (by rw [hNc, hH₁c]; exact h)
  have hc₂ : IsComplement' N H₂ :=
    isComplement'_of_coprime (by rw [hNc, hH₂c, hG]) (by rw [hNc, hH₂c]; exact h)
  have hidx : (Nat.card N).Coprime N.index := by
    rw [hc₁.symm.index_eq_card, hNc, hH₁c]; exact h
  obtain ⟨g, hg⟩ := complements_conj_of_nilpotent N hidx hc₂ hc₁
  refine ⟨g, fun x => ?_⟩
  change (MulAut.conj g) (e x) ∈ (inr : A →* K ⋊[ρ'] A).range ↔ x ∈ (inr : A →* K ⋊[ρ] A).range
  rw [hg]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hy' : y = e x := (MulAut.conj g).injective hyx
    rw [hy'] at hy
    obtain ⟨z, hz, hzx⟩ := hy
    have : z = x := e.injective hzx
    rw [← this]; exact hz
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩

/-- With A3: isomorphic semidirect products with nilpotent kernel and coprime orders have
actions in the same `Aut K × Aut A` orbit. -/
theorem orbit_of_iso_nilpotent [Group.IsNilpotent K] (h : Nat.Coprime (Nat.card K) (Nat.card A))
    (e : K ⋊[ρ] A ≃* K ⋊[ρ'] A) : ∃ (α : MulAut K) (β : MulAut A), A3.Compatible ρ ρ' α β :=
  A3.orbit_of_alignable h e (alignable_of_nilpotent h e)

/-- Exact orbit criterion (both directions) for the F5 setting. -/
theorem iso_iff_orbit_nilpotent [Group.IsNilpotent K] (h : Nat.Coprime (Nat.card K) (Nat.card A))
    (ρ ρ' : A →* MulAut K) :
    Nonempty (K ⋊[ρ] A ≃* K ⋊[ρ'] A) ↔ ∃ (α : MulAut K) (β : MulAut A), A3.Compatible ρ ρ' α β :=
  ⟨fun ⟨e⟩ => orbit_of_iso_nilpotent h e, fun ⟨α, β, hc⟩ => ⟨A3.semidirectIso α β hc⟩⟩

#print axioms alignable_of_nilpotent
#print axioms iso_iff_orbit_nilpotent

end Kourovka1599
