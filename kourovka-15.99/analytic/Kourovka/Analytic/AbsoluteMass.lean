import Kourovka.Analytic.ActualCoeffExact
import Kourovka.Analytic.SingularAbsolute

namespace Kourovka.Analytic
open scoped BigOperators
open Kourovka.Analytic.FiniteFourier
open Kourovka.Analytic.ReducedDenominator
open Kourovka.Analytic.SingularSupportCofinal

def absoluteMass (Q : ℕ) : ℚ :=
  Q.totient * ∏ i : Fin 5, normCoeffRat (r12bModuli i) (r12bCoeffs i) Q

theorem normCoeffRat_nonneg (m c Q : ℕ) : 0≤normCoeffRat m c Q := by
  unfold normCoeffRat
  split_ifs <;> positivity

theorem mass_nonneg (Q : ℕ) : 0≤absoluteMass Q := by
  unfold absoluteMass
  apply mul_nonneg (by positivity)
  exact Finset.prod_nonneg (fun i _ => normCoeffRat_nonneg _ _ _)

theorem absoluteMass_eq_actual (Q : ℕ) (hQ : 0<Q) :
    (absoluteMass Q : ℝ) = ∑ A ∈ reducedNumerators Q,
      ∏ i : Fin 5, ‖localCoeff (r12bModuli i) (r12bCoeffs i) A Q‖ := by
  unfold absoluteMass
  push_cast
  rw [← reducedNumerators_card]
  conv_lhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.prod_congr rfl
  intro i hi
  have hm : 0<r12bModuli i := by fin_cases i <;> decide
  exact (actual_coeff_norm_rat hm hQ (mem_reducedNumerators.mp hA).2).symm

theorem normSupport_mul_good {m c b n : ℕ} (hb : 0<b) (hn : 0<n)
    (hbn : b.Coprime n) (hcn : c.Coprime n) (hsq : Squarefree n) :
    normSupport m c (b*n) ↔ normSupport m c b := by
  unfold normSupport
  rw [qMod_mul_good hbn hcn,Nat.factorization_mul (qMod_pos c hb).ne' hn.ne']
  constructor
  · intro h p hp
    have hh := h p hp
    rw [Finsupp.add_apply] at hh
    omega
  · intro h p hp
    rw [Finsupp.add_apply]
    by_cases hpn : p∣n
    · have hq : ¬p∣qMod c b := fun hh => hp.not_dvd_one
        (hbn.gcd_eq_one ▸ Nat.dvd_gcd (hh.trans (qMod_dvd_self c b)) hpn)
      rw [Nat.factorization_eq_zero_of_not_dvd hq,zero_add]
      have hh := (Nat.squarefree_iff_factorization_le_one hn.ne').mp hsq p
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn,add_zero]
      exact h p hp

theorem normCoeffRat_mul_good {m c b n : ℕ} (hm : 0<m) (hb : 0<b) (hn : 0<n)
    (hbn : b.Coprime n) (hcn : c.Coprime n) (hmn : m.Coprime n)
    (hsq : Squarefree n) :
    normCoeffRat m c (b*n) = normCoeffRat m c b / n.totient := by
  unfold normCoeffRat
  have hs := (normSupport_iff_finset m c (b*n) (Nat.mul_pos hb hn)).symm.trans
    ((normSupport_mul_good hb hn hbn hcn hsq).trans (normSupport_iff_finset m c b hb))
  by_cases h : ∀ p ∈ (qMod c b).primeFactors,
        (qMod c b).factorization p ≤ max 1 (m.factorization p)
  · rw [if_pos (hs.mpr h),if_pos h,dMod_mul_good hbn hcn hmn]
    have hdn : (dMod m c b).Coprime n :=
      (hmn.mul_left (hbn.of_dvd_left (qMod_dvd_self c b))).of_dvd_left
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    rw [Nat.totient_mul hdn,Nat.cast_mul,div_div]
  · rw [if_neg (fun hh => h (hs.mp hh)),if_neg h,zero_div]

theorem mass_mul_good {b n : ℕ} (hb : 0<b) (hn : 0<n) (hbn : b.Coprime n)
    (hcop : n.Coprime 3876) (hsq : Squarefree n) :
    absoluteMass (b*n) = absoluteMass b / ((n.totient : ℚ)^4) := by
  have hc2 := hcop.of_dvd_right (by decide : 2∣3876)
  have hr (i : Fin 5) : normCoeffRat (r12bModuli i) (r12bCoeffs i) (b*n) =
      normCoeffRat (r12bModuli i) (r12bCoeffs i) b / n.totient := by
    have hm : 0<r12bModuli i := by fin_cases i <;> decide
    exact normCoeffRat_mul_good hm hb hn hbn
      ((hc2.mul_right hcop).symm.of_dvd_left (r12_coeff_dvd_twice_special i))
      (hcop.symm.of_dvd_left (r12_mod_dvd_special i)) hsq
  unfold absoluteMass
  simp only [Nat.totient_mul hbn,Nat.cast_mul,hr,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  have hp : (n.totient : ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  field_simp

set_option maxHeartbeats 1000000 in
theorem base_mass : (∑ b ∈ (3876:ℕ).divisors, absoluteMass b) =
    (3/32 : ℚ)*(17/16)*(19/18) := by
  decide +kernel

theorem mass_zero_of_product_zero {Q : ℕ} (hQ : 0<Q)
    (hz : (∏ i : Fin 5, localCoeff (r12bModuli i) (r12bCoeffs i) 1 Q) = 0) :
    absoluteMass Q = 0 := by
  have ha : (1:ℕ).Coprime Q := Nat.coprime_one_left Q
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hz
  rw [norm_prod,norm_zero] at hnorm
  have hr : ∀ i : Fin 5, ‖localCoeff (r12bModuli i) (r12bCoeffs i) 1 Q‖ =
      (normCoeffRat (r12bModuli i) (r12bCoeffs i) Q : ℝ) := by
    intro i
    exact actual_coeff_norm_rat (by fin_cases i <;> decide) hQ ha
  simp_rw [hr] at hnorm
  have h' : (absoluteMass Q : ℝ) = 0 := by
    unfold absoluteMass; push_cast; rw [hnorm,mul_zero]
  exact_mod_cast h'

theorem mass_nonzero_factor_exp {Q p : ℕ} (hQ : 0<Q) (hp : p.Prime)
    (hnz : absoluteMass Q ≠ 0) : Q.factorization p ≤ if p=2 then 2 else 1 := by
  have ha : (1:ℕ).Coprime Q := Nat.coprime_one_left Q
  by_cases h2 : p=2
  · subst p
    simp only [↓reduceIte]
    by_contra! hh
    have h8 : 8∣Q := (Nat.prime_two.pow_dvd_iff_le_factorization hQ.ne').mpr hh
    exact hnz (mass_zero_of_product_zero hQ (SingularFiniteJoin.actual_support_two hQ ha h8))
  · simp only [h2,↓reduceIte]
    by_contra! hh
    have hsq : p^2∣Q := (hp.pow_dvd_iff_le_factorization hQ.ne').mpr hh
    by_cases h3 : p=3
    · subst p
      exact hnz (mass_zero_of_product_zero hQ (SingularFiniteJoin.actual_support_three hQ ha hsq))
    · have h4 : p≠4 := fun h => by subst p; exact absurd hp (by decide)
      have h5 : 5≤p := by have := hp.two_le; omega
      exact hnz (mass_zero_of_product_zero hQ (SingularFiniteJoin.actual_support_ge5 hQ ha hp h5 hsq))

theorem mass_nonzero_dvd_modulus (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    {Q : ℕ} (hnz : absoluteMass Q ≠ 0)
    (hall : ∀ p, p.Prime → p∣Q → p∈S) : Q∣SingularFiniteJoin.finiteModulus S := by
  open SingularFiniteJoin in
  have hQ : 0<Q := Nat.pos_of_ne_zero (fun h => hnz (h ▸ (by simp [absoluteMass])))
  open SingularFiniteJoin in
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
  have hdv : p ^ Q.factorization p ∣ LocalDensity.localModulus p := by
    rw [SingularFiniteJoin.localModulus_eq_pow]
    exact pow_dvd_pow p (mass_nonzero_factor_exp hQ hp hnz)
  have hM' : LocalDensity.localModulus p ∣ SingularFiniteJoin.finiteModulus S :=
    Finset.dvd_prod_of_mem LocalDensity.localModulus hmem
  exact (hp.pow_dvd_iff_le_factorization hM.ne').mp (hdv.trans hM')

#print axioms mass_nonzero_dvd_modulus
#print axioms base_mass
#print axioms absoluteMass_eq_actual
#print axioms mass_mul_good
end Kourovka.Analytic
