import Kourovka.Analytic.SingularFiniteJoin
import Mathlib.Data.Nat.Factorization.Basic

/-! Every nonzero R12b denominator term divides the finite modulus once
the prime set includes its prime factors; this is the cofinal-support
mechanism used when absolute convergence of the series is established. -/
namespace Kourovka.Analytic.SingularSupportCofinal
open scoped BigOperators
open Kourovka.Analytic.ReducedDenominator
open Kourovka.Analytic.SingularFiniteJoin
open Kourovka.Analytic.LocalDensity

noncomputable def singularTerm (Q : ℕ) (N : ℤ) : ℂ :=
  ∑ A ∈ reducedNumerators Q, Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑N * ↑A / ↑Q)) *
    ∏ i, localCoeff (r12bModuli i) (r12bCoeffs i) A Q

theorem term_zero_two {Q : ℕ} (hQ : 0<Q) (h8 : 8∣Q) (N : ℤ) :
    singularTerm Q N = 0 := by
  apply Finset.sum_eq_zero
  intro A hA
  rw [actual_support_two hQ (mem_reducedNumerators.mp hA).2 h8,mul_zero]

theorem term_zero_three {Q : ℕ} (hQ : 0<Q) (h9 : 9∣Q) (N : ℤ) :
    singularTerm Q N = 0 := by
  apply Finset.sum_eq_zero
  intro A hA
  rw [actual_support_three hQ (mem_reducedNumerators.mp hA).2 h9,mul_zero]

theorem term_zero_ge5 {Q p : ℕ} (hQ : 0<Q) (hp : p.Prime) (h5 : 5≤p)
    (hsq : p^2∣Q) (N : ℤ) : singularTerm Q N = 0 := by
  apply Finset.sum_eq_zero
  intro A hA
  rw [actual_support_ge5 hQ (mem_reducedNumerators.mp hA).2 hp h5 hsq,mul_zero]

theorem term_zero_zero (N : ℤ) : singularTerm 0 N = 0 := by
  simp [singularTerm,reducedNumerators]

theorem term_nonzero_factor_exp {Q p : ℕ} (hQ : 0<Q) (hp : p.Prime) {N : ℤ}
    (hnz : singularTerm Q N ≠ 0) : Q.factorization p ≤ if p=2 then 2 else 1 := by
  by_cases h2 : p=2
  · subst p
    simp only [↓reduceIte]
    by_contra! hh
    have h8 : 8 ∣ Q := (Nat.prime_two.pow_dvd_iff_le_factorization hQ.ne').mpr hh
    exact hnz (term_zero_two hQ h8 N)
  · simp only [h2,↓reduceIte]
    by_contra! hh
    have hsq : p^2∣Q := (hp.pow_dvd_iff_le_factorization hQ.ne').mpr hh
    by_cases h3 : p=3
    · subst p
      exact hnz (term_zero_three hQ hsq N)
    · have h4 : p≠4 := fun h => by subst p; exact absurd hp (by decide)
      have h5 : 5≤p := by have hh := hp.two_le; omega
      exact hnz (term_zero_ge5 hQ hp h5 hsq N)

theorem nonzero_term_dvd_modulus (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    {Q : ℕ} {N : ℤ} (hnz : singularTerm Q N ≠ 0)
    (hall : ∀ p, p.Prime → p∣Q → p∈S) : Q∣finiteModulus S := by
  have hQ : 0<Q := Nat.pos_of_ne_zero (fun h => hnz (h ▸ term_zero_zero N))
  have hM := finiteModulus_pos S hS
  apply (Nat.factorization_le_iff_dvd hQ.ne' hM.ne').mp
  intro p
  by_cases hz : Q.factorization p = 0
  · simp [hz]
  have hp : p.Prime := by
    by_contra h
    exact hz ((Nat.factorization_eq_zero_iff Q p).mpr (Or.inl h))
  have hdp := Nat.dvd_of_factorization_pos hz
  have hmem := hall p hp hdp
  have hdv : p ^ Q.factorization p ∣ localModulus p := by
    rw [localModulus_eq_pow]
    exact pow_dvd_pow p (term_nonzero_factor_exp hQ hp hnz)
  have hM' : localModulus p ∣ finiteModulus S := Finset.dvd_prod_of_mem localModulus hmem
  exact (hp.pow_dvd_iff_le_factorization hM.ne').mp (hdv.trans hM')

#print axioms term_nonzero_factor_exp
#print axioms nonzero_term_dvd_modulus
end Kourovka.Analytic.SingularSupportCofinal
