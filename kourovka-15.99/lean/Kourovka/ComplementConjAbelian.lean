import Mathlib.GroupTheory.SchurZassenhaus

/-!
Duet draft. Conjugacy part of Schur–Zassenhaus for an abelian normal subgroup:
two complements of an abelian normal `N` with `gcd(|N|, [G:N]) = 1` are conjugate by an
element of `N`. Built on Mathlib's `QuotientDiff` action.
-/

namespace Kourovka1599

open Subgroup MulAction MulOpposite Pointwise

variable {G : Type*} [Group G] [Finite G]

/-- The class of a complement `K` of `N`, seen as a left transversal, in `N.QuotientDiff`. -/
noncomputable def complementClass (N : Subgroup G) [N.Normal] [IsMulCommutative N] {K : Subgroup G}
    (hK : IsComplement' N K) : N.QuotientDiff :=
  Quotient.mk'' (⟨(K : Set G), (isComplement'_def.mp hK.symm)⟩ : N.LeftTransversal)

theorem stabilizer_eq_complement (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hcop : (Nat.card N).Coprime N.index) {K : Subgroup G} (hK : IsComplement' N K) :
    stabilizer G (complementClass N hK) = K := by
  set α : N.LeftTransversal := ⟨(K : Set G), (isComplement'_def.mp hK.symm)⟩
  have hle : K ≤ stabilizer G (complementClass N hK) := by
    intro k hk
    rw [mem_stabilizer_iff]
    change Quotient.mk'' (op k⁻¹ • α) = Quotient.mk'' α
    congr 1
    apply Subtype.ext
    change op k⁻¹ • (K : Set G) = (K : Set G)
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [op_inv, inv_inv, smul_eq_mul_unop, unop_op, SetLike.mem_coe]
    constructor
    · intro hx
      have := mul_mem hx (inv_mem hk)
      simpa [mul_assoc] using this
    · intro hx
      exact mul_mem hx hk
  have hstab := isComplement'_stabilizer_of_coprime (α := complementClass N hK) hcop
  symm
  apply Subgroup.eq_of_le_of_card_ge hle
  rw [← hK.symm.index_eq_card, ← hstab.symm.index_eq_card]

theorem complements_conj_of_abelian (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hcop : (Nat.card N).Coprime N.index) {K₁ K₂ : Subgroup G}
    (h₁ : IsComplement' N K₁) (h₂ : IsComplement' N K₂) :
    ∃ n ∈ N, K₂ = K₁.map (MulAut.conj n).toMonoidHom := by
  obtain ⟨n, hn⟩ := exists_smul_eq hcop (complementClass N h₁) (complementClass N h₂)
  refine ⟨n, n.2, ?_⟩
  rw [← stabilizer_eq_complement N hcop h₂, ← stabilizer_eq_complement N hcop h₁, ← hn]
  exact stabilizer_smul_eq_stabilizer_map_conj (n : G) _

#print axioms complements_conj_of_abelian

end Kourovka1599
