import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Kourovka.Analytic
/-- A simple integer power bound sufficient for the absolute convergence
of the five-coefficient denominator series, counting at most Q numerators. -/
theorem good_totient_pow (n : ℕ) (hs : Squarefree n)
    (hp : ∀ p, p.Prime → p∣n → 5≤p) : n^3 ≤ n.totient^5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n=1
    · subst n; decide
    obtain ⟨p,hpr,hpd⟩ := Nat.exists_prime_and_dvd h1
    have h5 := hp p hpr hpd
    obtain ⟨d,rfl⟩ := hpd
    have hn := hs.ne_zero
    have hd : d≠0 := right_ne_zero_of_mul hn
    have hsmall : d < p*d := by nlinarith [Nat.pos_of_ne_zero hd,hpr.two_le]
    have hsq := Squarefree.of_mul_right hs
    have hcop := Nat.coprime_of_squarefree_mul hs
    have hih := ih d hsmall hsq (fun r hr hrd => hp r hr (dvd_mul_of_dvd_right hrd p))
    rw [Nat.totient_mul hcop,Nat.totient_prime hpr,mul_pow,mul_pow]
    apply Nat.mul_le_mul _ hih
    have hpp : p ≤ (p-1)^2 := by
      have he : p = (p-1)+1 := by omega
      nlinarith [show 4≤p-1 by omega]
    have hpp' : p^2 ≤ (p-1)^3 := by
      have he : p = (p-1)+1 := by omega
      nlinarith [show 4≤p-1 by omega, show 0≤(p-1)*(p-1) by omega,
        Nat.mul_le_mul_right ((p-1)^2) (show 4≤p-1 by omega)]
    calc p^3 = p*p^2 := by ring
      _ ≤ (p-1)^2 * (p-1)^3 := Nat.mul_le_mul hpp hpp'
      _ = (p-1)^5 := by ring

#print axioms good_totient_pow
end Kourovka.Analytic
