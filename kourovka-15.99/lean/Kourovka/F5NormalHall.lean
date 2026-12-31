import Kourovka.GroupSylowNormal
import Kourovka.GroupCyclicSquarefree
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Data.Nat.Factorization.Basic

/-!
Duet draft. F5 structural step: in a group of order `A·R1^4·R2^4·R3^4` with
`A < R1`, `A·R1^4 < R2`, `A·R1^4·R2^4 < R3` (all `R_j` prime), the three Sylow
subgroups generate a normal Hall subgroup `K`, and `K` has a complement, which is cyclic
when `A` is squarefree with `gcd(A, φ(A)) = 1`.
-/

namespace Kourovka1599

open Subgroup

/-- One step of the Sylow tower: enlarge a normal subgroup `K` of order `c`
by a normal Sylow `R`-subgroup of the quotient. -/
theorem tower_step {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    {c R k m : ℕ} (hR : R.Prime) (hK : Nat.card K = c)
    (hG : Nat.card G = c * (R ^ k * m)) (hm : ¬ R ∣ m) (hmR : m < R) :
    ∃ K' : Subgroup G, K'.Normal ∧ K ≤ K' ∧ Nat.card K' = c * R ^ k := by
  have : Fact R.Prime := ⟨hR⟩
  have hc : 0 < c := hK ▸ Nat.card_pos
  have hQ : Nat.card (G ⧸ K) = R ^ k * m := by
    have h := card_eq_card_quotient_mul_card_subgroup K
    rw [hG, hK] at h
    have : c * (R ^ k * m) = c * Nat.card (G ⧸ K) := by rw [h]; ring
    exact (Nat.eq_of_mul_eq_mul_left hc this).symm
  have hm0 : m ≠ 0 := by
    rintro rfl; simp at hQ
    exact (Nat.card_pos (α := G ⧸ K)).ne' hQ
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow R (G ⧸ K)))
  have hPcard : Nat.card (P : Subgroup (G ⧸ K)) = R ^ k := by
    rw [P.card_eq_multiplicity, hQ, Nat.factorization_mul (pow_ne_zero _ hR.ne_zero) hm0,
      hR.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd hm]
  have hPidx : (P : Subgroup (G ⧸ K)).index = m := by
    have h := (P : Subgroup (G ⧸ K)).card_mul_index
    rw [hPcard, hQ] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hR.pos k) h
  have hPn : (P : Subgroup (G ⧸ K)).Normal := sylow_normal_of_index_lt P (hPidx ▸ hmR)
  refine ⟨(P : Subgroup (G ⧸ K)).comap (QuotientGroup.mk' K), hPn.comap _, ?_, ?_⟩
  · intro x hx
    simp [mem_comap, (QuotientGroup.eq_one_iff x).mpr hx, one_mem]
  · have hidx : ((P : Subgroup (G ⧸ K)).comap (QuotientGroup.mk' K)).index = m := by
      rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective K), hPidx]
    have h := ((P : Subgroup (G ⧸ K)).comap (QuotientGroup.mk' K)).card_mul_index
    rw [hidx, hG] at h
    have hm' : 0 < m := Nat.pos_of_ne_zero hm0
    have : Nat.card ((P : Subgroup (G ⧸ K)).comap (QuotientGroup.mk' K)) * m =
        (c * R ^ k) * m := by rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_right hm' this

theorem not_dvd_of_lt_prime {R m : ℕ} (_hR : R.Prime) (hm0 : 0 < m) (hm : m < R) : ¬ R ∣ m :=
  fun h => absurd (Nat.le_of_dvd hm0 h) (by omega)

/-- The F5 normal Hall subgroup with a cyclic complement. -/
theorem f5_normal_hall {G : Type*} [Group G] [Finite G] {A R1 R2 R3 : ℕ}
    (hR1 : R1.Prime) (hR2 : R2.Prime) (hR3 : R3.Prime)
    (hcard : Nat.card G = A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4)
    (h1 : A < R1) (h2 : A * R1 ^ 4 < R2) (h3 : A * R1 ^ 4 * R2 ^ 4 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient) :
    ∃ K H : Subgroup G, K.Normal ∧ Nat.card K = R3 ^ 4 * R2 ^ 4 * R1 ^ 4 ∧
      Nat.card H = A ∧ IsComplement' K H ∧ IsCyclic H := by
  have hA : 0 < A := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
  have p1 := pow_pos hR1.pos 4
  have p2 := pow_pos hR2.pos 4
  -- step 1: Sylow R3
  obtain ⟨K3, hK3n, -, hK3⟩ := tower_step (G := G) ⊥ (c := 1) (R := R3) (k := 4)
    (m := A * R1 ^ 4 * R2 ^ 4) hR3 (by simp) (by rw [hcard]; ring)
    (not_dvd_of_lt_prime hR3 (by positivity) h3) h3
  -- step 2: Sylow R2 of the quotient
  obtain ⟨K32, hK32n, -, hK32⟩ := tower_step (G := G) K3 (c := 1 * R3 ^ 4) (R := R2) (k := 4)
    (m := A * R1 ^ 4) hR2 hK3 (by rw [hcard]; ring)
    (not_dvd_of_lt_prime hR2 (by positivity) h2) h2
  -- step 3: Sylow R1
  obtain ⟨K, hKn, -, hK⟩ := tower_step (G := G) K32 (c := 1 * R3 ^ 4 * R2 ^ 4) (R := R1) (k := 4)
    (m := A) hR1 hK32 (by rw [hcard]; ring)
    (not_dvd_of_lt_prime hR1 hA h1) h1
  have hKidx : K.index = A := by
    have h := K.card_mul_index
    rw [hK, hcard] at h
    have : (R3 ^ 4 * R2 ^ 4 * R1 ^ 4) * K.index = (R3 ^ 4 * R2 ^ 4 * R1 ^ 4) * A := by
      rw [show 1 * R3 ^ 4 * R2 ^ 4 * R1 ^ 4 = R3 ^ 4 * R2 ^ 4 * R1 ^ 4 by ring] at h
      rw [h]; ring
    have p3 := pow_pos hR3.pos 4
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have c1 : R1.Coprime A := (Nat.Prime.coprime_iff_not_dvd hR1).mpr (not_dvd_of_lt_prime hR1 hA h1)
  have c2 : R2.Coprime A := (Nat.Prime.coprime_iff_not_dvd hR2).mpr
    (not_dvd_of_lt_prime hR2 hA (lt_of_le_of_lt (Nat.le_mul_of_pos_right A p1) h2))
  have c3 : R3.Coprime A := (Nat.Prime.coprime_iff_not_dvd hR3).mpr
    (not_dvd_of_lt_prime hR3 hA (lt_of_le_of_lt
      (le_trans (Nat.le_mul_of_pos_right A p1) (Nat.le_mul_of_pos_right _ p2)) h3))
  have hK' : Nat.card K = R3 ^ 4 * R2 ^ 4 * R1 ^ 4 := by rw [hK]; ring
  have hcopK : (Nat.card K).Coprime K.index := by
    rw [hK', hKidx]
    exact Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨c3.pow_left 4, c2.pow_left 4⟩, c1.pow_left 4⟩
  obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime hcopK
  have hHcard : Nat.card H = A := by
    rw [← hKidx]; exact hH.card_right.trans rfl |>.symm.symm
  refine ⟨K, H, hKn, hK', hHcard, hH, ?_⟩
  apply isCyclic_of_squarefree_coprime_totient
  · rwa [hHcard]
  · rwa [hHcard]

#print axioms tower_step
#print axioms f5_normal_hall

end Kourovka1599
