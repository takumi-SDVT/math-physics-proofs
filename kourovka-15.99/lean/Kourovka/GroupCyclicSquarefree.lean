import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Nilpotent

/-!
Duet draft. Hölder-type criterion used for the F5 actor group `C_A`:
a finite group of squarefree order `n` with `gcd(n, φ(n)) = 1` is cyclic.
-/

namespace Kourovka1599

theorem isCyclic_of_squarefree_coprime_totient {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) (hcop : (Nat.card G).Coprime (Nat.card G).totient) :
    IsCyclic G := by
  have hZ : IsZGroup G := IsZGroup.of_squarefree hsq
  obtain ⟨N, H, φ, e, hH, hN, -⟩ := (isZGroup_iff_exists_mulEquiv (G := G)).mp hZ
  -- the action is trivial: |range φ| divides |H| and |MulAut N| = φ(|N|), which are coprime
  have hNdvd : Nat.card N ∣ Nat.card G := Subgroup.card_subgroup_dvd_card N
  have hHdvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
  have hcopHA : (Nat.card H).Coprime (Nat.card (MulAut N)) := by
    rw [IsCyclic.card_mulAut]
    exact (hcop.coprime_dvd_left hHdvd).coprime_dvd_right (Nat.totient_dvd_of_dvd hNdvd)
  have hrange : Nat.card φ.range = 1 := by
    apply Nat.eq_one_of_dvd_coprimes hcopHA
    · exact Subgroup.card_range_dvd φ
    · exact Subgroup.card_subgroup_dvd_card φ.range
  have hφ : ∀ h : H, φ h = 1 := by
    intro h
    have : φ.range = ⊥ := Subgroup.eq_bot_of_card_eq _ hrange
    have hmem : φ h ∈ φ.range := ⟨h, rfl⟩
    rw [this] at hmem
    exact hmem
  have hNc : ∀ a b : N, a * b = b * a := by
    let := IsCyclic.commGroup (α := N); exact fun a b => mul_comm a b
  have hHc : ∀ a b : H, a * b = b * a := by
    let := IsCyclic.commGroup (α := H); exact fun a b => mul_comm a b
  have hSc : ∀ x y : N ⋊[φ] H, x * y = y * x := by
    intro x y
    ext
    · simp [hφ, hNc]
    · simp [hHc]
  have hGc : ∀ a b : G, a * b = b * a := by
    intro a b
    apply e.injective
    simp [map_mul, hSc]
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hGc }
  exact inferInstance

#print axioms isCyclic_of_squarefree_coprime_totient

end Kourovka1599
