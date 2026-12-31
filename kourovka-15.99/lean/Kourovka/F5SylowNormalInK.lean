import Kourovka.GroupSylowNormal
import Mathlib.Data.Nat.Factorization.Basic

/-!
Duet draft. In a group `K` of order `x^4 * (y^4 * z^4)` (distinct primes `x, y, z`), the Sylow
`x`-subgroup is normal as soon as no `y^a z^b` with `0 ≤ a, b ≤ 4`, `(a,b) ≠ (0,0)`, is `≡ 1 [MOD x]`.
This replaces the Burnside-basis argument of the F5 manuscript by Sylow counting; the
congruence hypotheses are realisable by CRT + Dirichlet when choosing `R2, R3`.
-/

namespace Kourovka1599

theorem sylow_index_of_card {G : Type*} [Group G] [Finite G] {p k m : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) :
    (P : Subgroup G).index = m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hPcard : Nat.card (P : Subgroup G) = p ^ k := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) hm0,
      hp.out.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd hm]
  have h := (P : Subgroup G).card_mul_index
  rw [hPcard, hG] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k) h

theorem sylow_normal_three_primes {G : Type*} [Group G] [Finite G] {x y z : ℕ}
    [Fact x.Prime] (hy : y.Prime) (hz : z.Prime)
    (hG : Nat.card G = x ^ 4 * (y ^ 4 * z ^ 4)) (hxy : x ≠ y) (hxz : x ≠ z)
    (hcong : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ y ^ a * z ^ b ≡ 1 [MOD x])
    (P : Sylow x G) : (P : Subgroup G).Normal := by
  have hx : x.Prime := Fact.out
  have hndvd : ¬ x ∣ y ^ 4 * z ^ 4 := by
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

#print axioms sylow_normal_three_primes

/-- For the largest prime the congruence condition is automatic by size. -/
theorem cong_condition_of_large {x y z : ℕ} (hy : y.Prime) (hz : z.Prime)
    (hlt : y ^ 4 * z ^ 4 < x) :
    ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ y ^ a * z ^ b ≡ 1 [MOD x] := by
  intro a b ha hb hab hmod
  have hle : y ^ a * z ^ b ≤ y ^ 4 * z ^ 4 :=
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

#print axioms cong_condition_of_large

end Kourovka1599
