import Kourovka.F5Structure

/-! Generalized three-kernel tower with arbitrary prime power exponents.
The already checked F5 normal-Hall and Sylow-count arguments are reused;
this is needed for the R2/R3 (4,3,3) construction. -/
namespace Kourovka1599
open Subgroup

theorem tower_normal_hall {G : Type*} [Group G] [Finite G] {A R1 R2 R3 e1 e2 e3 : ℕ}
    (hR1 : R1.Prime) (hR2 : R2.Prime) (hR3 : R3.Prime)
    (hcard : Nat.card G = A * R1 ^ e1 * R2 ^ e2 * R3 ^ e3)
    (h1 : A < R1) (h2 : A * R1 ^ e1 < R2) (h3 : A * R1 ^ e1 * R2 ^ e2 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient) :
    ∃ K H : Subgroup G, K.Normal ∧ Nat.card K = R3 ^ e3 * R2 ^ e2 * R1 ^ e1 ∧
      Nat.card H = A ∧ IsComplement' K H ∧ IsCyclic H := by
  have hA : 0 < A := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
  have p1 := pow_pos hR1.pos e1
  have p2 := pow_pos hR2.pos e2
  -- step 1: Sylow R3
  obtain ⟨K3, hK3n, -, hK3⟩ := tower_step (G := G) ⊥ (c := 1) (R := R3) (k := e3)
    (m := A * R1 ^ e1 * R2 ^ e2) hR3 (by simp) (by rw [hcard]; ring)
    (not_dvd_of_lt_prime hR3 (by positivity) h3) h3
  -- step 2: Sylow R2 of the quotient
  obtain ⟨K32, hK32n, -, hK32⟩ := tower_step (G := G) K3 (c := 1 * R3 ^ e3) (R := R2) (k := e2)
    (m := A * R1 ^ e1) hR2 hK3 (by rw [hcard]; ring)
    (not_dvd_of_lt_prime hR2 (by positivity) h2) h2
  -- step 3: Sylow R1
  obtain ⟨K, hKn, -, hK⟩ := tower_step (G := G) K32 (c := 1 * R3 ^ e3 * R2 ^ e2) (R := R1) (k := e1)
    (m := A) hR1 hK32 (by rw [hcard]; ring)
    (not_dvd_of_lt_prime hR1 hA h1) h1
  have hKidx : K.index = A := by
    have h := K.card_mul_index
    rw [hK, hcard] at h
    have : (R3 ^ e3 * R2 ^ e2 * R1 ^ e1) * K.index = (R3 ^ e3 * R2 ^ e2 * R1 ^ e1) * A := by
      rw [show 1 * R3 ^ e3 * R2 ^ e2 * R1 ^ e1 = R3 ^ e3 * R2 ^ e2 * R1 ^ e1 by ring] at h
      rw [h]; ring
    have p3 := pow_pos hR3.pos e3
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have c1 : R1.Coprime A := (Nat.Prime.coprime_iff_not_dvd hR1).mpr (not_dvd_of_lt_prime hR1 hA h1)
  have c2 : R2.Coprime A := (Nat.Prime.coprime_iff_not_dvd hR2).mpr
    (not_dvd_of_lt_prime hR2 hA (lt_of_le_of_lt (Nat.le_mul_of_pos_right A p1) h2))
  have c3 : R3.Coprime A := (Nat.Prime.coprime_iff_not_dvd hR3).mpr
    (not_dvd_of_lt_prime hR3 hA (lt_of_le_of_lt
      (le_trans (Nat.le_mul_of_pos_right A p1) (Nat.le_mul_of_pos_right _ p2)) h3))
  have hK' : Nat.card K = R3 ^ e3 * R2 ^ e2 * R1 ^ e1 := by rw [hK]; ring
  have hcopK : (Nat.card K).Coprime K.index := by
    rw [hK', hKidx]
    exact Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨c3.pow_left e3, c2.pow_left e2⟩, c1.pow_left e1⟩
  obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime hcopK
  have hHcard : Nat.card H = A := by
    rw [← hKidx]; exact hH.card_right.trans rfl |>.symm.symm
  refine ⟨K, H, hKn, hK', hHcard, hH, ?_⟩
  apply isCyclic_of_squarefree_coprime_totient
  · rwa [hHcard]
  · rwa [hHcard]

theorem sylow_normal_three_prime_pows {G : Type*} [Group G] [Finite G] {x y z ex ey ez : ℕ}
    [Fact x.Prime] (hy : y.Prime) (hz : z.Prime)
    (hG : Nat.card G = x ^ ex * (y ^ ey * z ^ ez)) (hxy : x ≠ y) (hxz : x ≠ z)
    (hcong : ∀ a b : ℕ, a ≤ ey → b ≤ ez → a + b ≠ 0 → ¬ y ^ a * z ^ b ≡ 1 [MOD x])
    (P : Sylow x G) : (P : Subgroup G).Normal := by
  have hx : x.Prime := Fact.out
  have hndvd : ¬ x ∣ y ^ ey * z ^ ez := by
    intro h
    rcases (Nat.Prime.dvd_mul hx).mp h with h | h
    · exact hxy ((Nat.prime_dvd_prime_iff_eq hx hy).mp (hx.dvd_of_dvd_pow h))
    · exact hxz ((Nat.prime_dvd_prime_iff_eq hx hz).mp (hx.dvd_of_dvd_pow h))
  apply sylow_normal_of_no_divisor_cong_one P
  rw [sylow_index_of_card P hG hndvd]
  intro d hd hmod
  obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hy).mp hd1
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hz).mp hd2
  by_cases hab : a + b = 0
  · have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; simp
  · exact absurd hmod (hcong a b ha hb hab)

theorem cong_condition_prime_pows_large {x y z ey ez : ℕ} (hy : y.Prime) (hz : z.Prime)
    (hlt : y ^ ey * z ^ ez < x) :
    ∀ a b : ℕ, a ≤ ey → b ≤ ez → a + b ≠ 0 → ¬ y ^ a * z ^ b ≡ 1 [MOD x] := by
  intro a b ha hb hab hmod
  have hle : y ^ a * z ^ b ≤ y ^ ey * z ^ ez :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hy.pos ha) (Nat.pow_le_pow_right hz.pos hb)
  have hlt' : y ^ a * z ^ b < x := lt_of_le_of_lt hle hlt
  have hgt : 1 < y ^ a * z ^ b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have hb0 : 0 < b := by omega
      simpa using Nat.one_lt_pow hb0.ne' hz.one_lt
    · exact lt_of_lt_of_le (Nat.one_lt_pow ha0.ne' hy.one_lt)
        (Nat.le_mul_of_pos_right _ (pow_pos hz.pos b))
  have h1x : 1 < x := lt_trans hgt hlt'
  have : y ^ a * z ^ b % x = 1 % x := hmod
  rw [Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt h1x] at this
  omega

theorem tower_structure {G : Type*} [Group G] [Finite G] {A R1 R2 R3 e1 e2 e3 : ℕ}
    (he1 : e1≠0) (he2 : e2≠0) (hR1 : R1.Prime) (hR2 : R2.Prime) (hR3 : R3.Prime)
    (hcard : Nat.card G = A * R1 ^ e1 * R2 ^ e2 * R3 ^ e3)
    (h1 : A < R1) (h2 : A * R1 ^ e1 < R2) (h3 : A * R1 ^ e1 * R2 ^ e2 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a ≤ e2 → b ≤ e3 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a ≤ e1 → b ≤ e3 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2]) :
    ∃ (K H : Subgroup G) (_ : K.Normal), Nat.card K = R3 ^ e3 * R2 ^ e2 * R1 ^ e1 ∧
      Nat.card H = A ∧ IsCyclic H ∧ IsComplement' K H ∧
      Nonempty (K ⋊[(K.normalizerMonoidHom).comp
        (inclusion (K.normalizer_eq_top ▸ le_top))] H ≃* G) ∧
      (∀ (P : Sylow R1 K), (P : Subgroup K).Normal) ∧
      (∀ (P : Sylow R2 K), (P : Subgroup K).Normal) ∧
      (∀ (P : Sylow R3 K), (P : Subgroup K).Normal) := by
  obtain ⟨K, H, hKn, hK, hH, hc, hcyc⟩ := tower_normal_hall hR1 hR2 hR3 hcard h1 h2 h3 hsq hcop
  have p1 := pow_pos hR1.pos e1
  have p2 := pow_pos hR2.pos e2
  have hA : 0 < A := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
  have r12 : R1 < R2 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow he1 R1) (Nat.le_mul_of_pos_left _ hA)) h2
  have r23 : R2 < R3 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow he2 R2) (Nat.le_mul_of_pos_left _ (by positivity))) h3
  refine ⟨K, H, hKn, hK, hH, hcyc, hc, ⟨SemidirectProduct.mulEquivSubgroup hc⟩, ?_, ?_, ?_⟩
  · have : Fact R1.Prime := ⟨hR1⟩
    intro P
    exact sylow_normal_three_prime_pows (ex:=e1) (ey:=e2) (ez:=e3) hR2 hR3 (by rw [hK]; ring) (by omega) (by omega) hc1 P
  · have : Fact R2.Prime := ⟨hR2⟩
    intro P
    exact sylow_normal_three_prime_pows (ex:=e2) (ey:=e1) (ez:=e3) hR1 hR3 (by rw [hK]; ring) (by omega) (by omega) hc2 P
  · have : Fact R3.Prime := ⟨hR3⟩
    intro P
    have hlt : R1 ^ e1 * R2 ^ e2 < R3 := by
      have : R1 ^ e1 * R2 ^ e2 ≤ A * R1 ^ e1 * R2 ^ e2 := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hA
      omega
    exact sylow_normal_three_prime_pows (ex:=e3) (ey:=e1) (ez:=e2) hR1 hR2 (by rw [hK]; ring) (by omega) (by omega)
      (cong_condition_prime_pows_large hR1 hR2 hlt) P


#print axioms tower_normal_hall
#print axioms sylow_normal_three_prime_pows
#print axioms cong_condition_prime_pows_large
#print axioms tower_structure
end Kourovka1599
