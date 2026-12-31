import Kourovka.Analytic.MajorCertBounds
import Kourovka.Analytic.MajorCertExtremes
import Mathlib.Data.Nat.Factorization.Induction

namespace Kourovka.Analytic
open Nat

private def penalty (n : ℕ) : ℕ := if 2 ∣ n then 2 else 1

theorem totient_square_sharp (n : ℕ) : n ≤ penalty n * n.totient^2 := by
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => decide
  | prime_pow_mul a p n hp hpa hn ih =>
    have hcop : (p^n).Coprime a :=
      (hp.coprime_iff_not_dvd.mpr hpa).pow_left n
    have hpk : p^n ≤ penalty (p^n) * (p^n).totient^2 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Nat.totient_prime_pow_succ hp]
      have hp1 := hp.two_le
      have hpow : 1≤p^k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
      by_cases hp2 : p=2
      · subst p
        unfold penalty
        rw [if_pos (dvd_pow_self _ (by positivity : k+1≠0)),pow_succ]
        simp
        nlinarith
      · have hp3 : 3≤p := by omega
        have hndvd : ¬2∣p^ (k+1) := fun h => hp2
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)).symm
        unfold penalty
        rw [if_neg hndvd,one_mul,pow_succ,mul_pow]
        have hp_le : p≤(p-1)^2 := by
          have e : p=(p-1)+1 := by omega
          nlinarith
        calc
          p^k*p ≤ p^k*(p-1)^2 := Nat.mul_le_mul_left _ hp_le
          _ ≤ (p^k)^2*(p-1)^2 := Nat.mul_le_mul_right _ (by nlinarith)
    have hpen : penalty (p^n*a) = penalty (p^n)*penalty a := by
      unfold penalty
      simp only [Nat.prime_two.dvd_mul]
      by_cases hp' : 2∣p^n
      · have ha' : ¬2∣a := by
          intro ha
          have hd := Nat.dvd_gcd hp' ha
          rw [hcop.gcd_eq_one] at hd
          norm_num at hd
        simp [hp',ha']
      · simp [hp']
    rw [hpen,Nat.totient_mul hcop,mul_pow]
    calc
      p^n*a ≤ (penalty (p^n)*(p^n).totient^2)*(penalty a*a.totient^2) := Nat.mul_le_mul hpk ih
      _ = _ := by ring

theorem totient_square_bound (n : ℕ) : n ≤ 2*n.totient^2 := by
  apply (totient_square_sharp n).trans
  apply Nat.mul_le_mul_right
  unfold penalty
  split <;> decide

theorem minor_totient_ge32 {q : ℕ} (hq : 91≤q) : 32≤q.totient := by
  by_cases h : q≤2048
  · exact MajorCert.totient_ge_32_on_91_2048 hq h
  · have hb := totient_square_bound q
    by_contra! hh
    nlinarith
#print axioms minor_totient_ge32
end Kourovka.Analytic
