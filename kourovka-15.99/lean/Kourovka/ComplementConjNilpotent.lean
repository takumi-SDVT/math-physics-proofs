import Kourovka.ComplementConjAbelian
import Mathlib.GroupTheory.Nilpotent

/-!
Duet draft. Conjugacy part of Schur–Zassenhaus for a nilpotent normal Hall subgroup:
if `N ⊴ G` is nilpotent and `gcd(|N|, [G:N]) = 1`, any two complements of `N` are conjugate.
Proof: induction on `|N|`, dividing by the centre of `N` and finishing with the abelian case.
-/

namespace Kourovka1599

open Subgroup

theorem card_map_of_disjoint_ker {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    {K : Subgroup G} (h : Disjoint f.ker K) : Nat.card (K.map f) = Nat.card K := by
  rw [← relIndex_ker, relIndex, (subgroupOf_eq_bot).mpr h, index_bot]

theorem map_conj_subgroupOf {G : Type*} [Group G] {L H : Subgroup G} (hHL : H ≤ L) (z : L) :
    ((H.subgroupOf L).map (MulAut.conj z).toMonoidHom).map L.subtype =
      H.map (MulAut.conj (z : G)).toMonoidHom := by
  ext x
  simp only [mem_map, mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    coe_subtype]
  constructor
  · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨z * ⟨w, hHL hw⟩ * z⁻¹, ⟨⟨w, hHL hw⟩, hw, rfl⟩, by simp⟩

universe u

theorem complements_conj_of_nilpotent_aux (n : ℕ) :
    ∀ {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [Group.IsNilpotent N],
      Nat.card N = n → (Nat.card N).Coprime N.index →
      ∀ {K₁ K₂ : Subgroup G}, IsComplement' N K₁ → IsComplement' N K₂ →
      ∃ g : G, K₂ = K₁.map (MulAut.conj g).toMonoidHom := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ N _ _ hn hcop K₁ K₂ h₁ h₂
  by_cases hcen : center N = ⊤
  · -- abelian case
    have : IsMulCommutative N :=
      ⟨⟨fun a b => (mem_center_iff.mp (hcen ▸ mem_top b) a)⟩⟩
    obtain ⟨m, -, hm⟩ := complements_conj_of_abelian N hcop h₁ h₂
    exact ⟨m, hm⟩
  -- the centre of `N`, as a normal subgroup of `G`
  set Z : Subgroup G := (center N).map N.subtype with hZdef
  have hZN : Z ≤ N := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  have : Z.Normal := by rw [hZdef]; infer_instance
  have hZcomm : IsMulCommutative Z := by
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨_, ⟨a', ha', rfl⟩⟩ := a
    obtain ⟨_, ⟨b', hb', rfl⟩⟩ := b
    apply Subtype.ext
    simp only [coe_mul, coe_subtype]
    exact congrArg Subtype.val (mem_center_iff.mp hb' a')
  have hNnt : Nontrivial N := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact hcen (Subsingleton.elim _ _)
  have hZne : Z ≠ ⊥ := by
    intro h
    apply Group.IsNilpotent.center_ne_bot (G := N)
    rw [eq_bot_iff]
    intro x hx
    have : (x : G) ∈ Z := ⟨x, hx, rfl⟩
    rw [h, mem_bot] at this
    exact (mem_bot).mpr (Subtype.ext this)
  have hZcard1 : 1 < Nat.card Z := by
    rw [Finite.one_lt_card_iff_nontrivial]
    exact (nontrivial_iff_ne_bot Z).mpr hZne
  -- pass to the quotient by `Z`
  set π := QuotientGroup.mk' Z
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hker : π.ker = Z := QuotientGroup.ker_mk' Z
  set N' := N.map π
  have : N'.Normal := Normal.map inferInstance π hπ
  have : Group.IsNilpotent N' := Group.nilpotent_of_surjective _ (π.subgroupMap_surjective N)
  have hidx : N'.index = N.index := index_map_eq N hπ (hker.symm ▸ hZN)
  have hQ : Nat.card (G ⧸ Z) * Nat.card Z = Nat.card G :=
    (card_eq_card_quotient_mul_card_subgroup Z).symm
  have hNN' : Nat.card N' * Nat.card Z = Nat.card N := by
    have a1 := N'.card_mul_index
    have a2 := N.card_mul_index
    rw [hidx] at a1
    have hi : 0 < N.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    have : (Nat.card N' * Nat.card Z) * N.index = Nat.card N * N.index := by
      rw [a2, ← hQ, ← a1]; ring
    exact Nat.eq_of_mul_eq_mul_right hi this
  have hlt : Nat.card N' < n := by
    rw [← hn, ← hNN']
    have : 0 < Nat.card N' := Nat.card_pos
    nlinarith
  have hcop' : (Nat.card N').Coprime N'.index := by
    rw [hidx]; exact hcop.coprime_dvd_left (card_map_dvd N π)
  -- complements map to complements
  have hcompl : ∀ {K : Subgroup G}, IsComplement' N K → IsComplement' N' (K.map π) ∧
      Nat.card (K.map π) = Nat.card K := by
    intro K hK
    have hKc : Nat.card K = N.index := hK.symm.index_eq_card.symm
    have hdis : Disjoint π.ker K := by
      rw [hker]
      apply disjoint_of_coprime_natCard
      rw [hKc]
      exact hcop.coprime_dvd_left (Subgroup.card_dvd_of_le hZN)
    have hcard : Nat.card (K.map π) = Nat.card K := card_map_of_disjoint_ker π hdis
    refine ⟨isComplement'_of_coprime ?_ ?_, hcard⟩
    · rw [hcard, hKc, hidx.symm, N'.card_mul_index]
    · rw [hcard, hKc, ← hidx]; exact hcop'
  obtain ⟨hc₁, hcard₁⟩ := hcompl h₁
  obtain ⟨hc₂, hcard₂⟩ := hcompl h₂
  obtain ⟨q, hq⟩ := ih _ hlt N' rfl hcop' hc₁ hc₂
  obtain ⟨g, rfl⟩ := hπ q
  -- work inside `L = π⁻¹(K₂')`
  set K₁g := K₁.map (MulAut.conj g).toMonoidHom
  set L := (K₂.map π).comap π
  have hK₂L : K₂ ≤ L := fun x hx => ⟨x, hx, rfl⟩
  have hK₁gL : K₁g ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    show π (g * x * g⁻¹) ∈ K₂.map π
    rw [hq]
    exact ⟨π x, ⟨x, hx, rfl⟩, by simp [π]⟩
  have hZL : Z ≤ L := by
    intro z hz
    show π z ∈ K₂.map π
    have h1 : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
    rw [h1]
    exact one_mem _
  -- cardinalities
  have hK₂c : Nat.card K₂ = N.index := h₂.symm.index_eq_card.symm
  have hK₁c : Nat.card K₁ = N.index := h₁.symm.index_eq_card.symm
  have hK₁gc : Nat.card K₁g = Nat.card K₁ :=
    card_map_of_injective (MulAut.conj g).injective
  have hLc : Nat.card L = Nat.card K₂ * Nat.card Z := by
    have a1 := L.card_mul_index
    have a2 : L.index = (K₂.map π).index := index_comap_of_surjective _ hπ
    have a3 := (K₂.map π).card_mul_index
    rw [a2] at a1
    rw [hcard₂] at a3
    have hi : 0 < (K₂.map π).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    have : Nat.card L * (K₂.map π).index = (Nat.card K₂ * Nat.card Z) * (K₂.map π).index := by
      rw [a1, ← hQ, ← a3]; ring
    exact Nat.eq_of_mul_eq_mul_right hi this
  have hcopZK : (Nat.card Z).Coprime (Nat.card K₂) := by
    rw [hK₂c]; exact hcop.coprime_dvd_left (Subgroup.card_dvd_of_le hZN)
  -- the abelian case inside `L`
  set Z' := Z.subgroupOf L
  have hZ'c : Nat.card Z' = Nat.card Z := Nat.card_congr (subgroupOfEquivOfLe hZL).toEquiv
  have hK₂'c : Nat.card (K₂.subgroupOf L) = Nat.card K₂ :=
    Nat.card_congr (subgroupOfEquivOfLe hK₂L).toEquiv
  have hK₁'c : Nat.card (K₁g.subgroupOf L) = Nat.card K₂ := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hK₁gL).toEquiv, hK₁gc, hK₁c, hK₂c]
  have : Z'.Normal := normal_subgroupOf
  have : IsMulCommutative Z' := by
    refine ⟨⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩⟩
    have ha : ((a : L) : G) ∈ Z := a.2
    have hb : ((b : L) : G) ∈ Z := b.2
    have := congrArg Subtype.val (hZcomm.is_comm.comm (⟨_, ha⟩ : Z) ⟨_, hb⟩)
    simpa using this
  have hZ'L : Nat.card Z' * Nat.card K₂ = Nat.card L := by rw [hZ'c, hLc]; ring
  have hc₁' : IsComplement' Z' (K₁g.subgroupOf L) :=
    isComplement'_of_coprime (by rw [hK₁'c]; exact hZ'L) (by rw [hK₁'c, hZ'c]; exact hcopZK)
  have hc₂' : IsComplement' Z' (K₂.subgroupOf L) :=
    isComplement'_of_coprime (by rw [hK₂'c]; exact hZ'L) (by rw [hK₂'c, hZ'c]; exact hcopZK)
  have hidxZ' : Z'.index = Nat.card K₂ := by
    have a := Z'.card_mul_index
    rw [← hZ'L] at a
    have hz : 0 < Nat.card Z' := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hz (a.trans (by ring))
  have hcopZ' : (Nat.card Z').Coprime Z'.index := by rw [hidxZ', hZ'c]; exact hcopZK
  obtain ⟨m, -, hm⟩ := complements_conj_of_abelian Z' hcopZ' hc₁' hc₂'
  have hK₂eq : K₂ = K₁g.map (MulAut.conj (m : G)).toMonoidHom := by
    have := congrArg (fun H => H.map L.subtype) hm
    rw [subgroupOf_map_subtype, inf_of_le_left hK₂L, map_conj_subgroupOf hK₁gL] at this
    exact this
  refine ⟨(m : G) * g, ?_⟩
  rw [hK₂eq, Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

theorem complements_conj_of_nilpotent {G : Type u} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] [Group.IsNilpotent N] (hcop : (Nat.card N).Coprime N.index)
    {K₁ K₂ : Subgroup G} (h₁ : IsComplement' N K₁) (h₂ : IsComplement' N K₂) :
    ∃ g : G, K₂ = K₁.map (MulAut.conj g).toMonoidHom :=
  complements_conj_of_nilpotent_aux _ N rfl hcop h₁ h₂

#print axioms complements_conj_of_nilpotent

end Kourovka1599
