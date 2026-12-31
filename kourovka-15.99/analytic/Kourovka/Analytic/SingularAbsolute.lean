import Kourovka.Analytic.ActualCoeffBound
import Kourovka.Analytic.GoodTotient
import Kourovka.Analytic.SingularIdentification

namespace Kourovka.Analytic
open scoped BigOperators
open Kourovka.Analytic.FiniteFourier
open Kourovka.Analytic.ReducedDenominator
open Kourovka.Analytic.SingularSupportCofinal
open Kourovka.Analytic.SingularIdentification
open Kourovka.Analytic.SingularNetLimit
open Kourovka.Analytic.LocalDensityBridge

theorem r12_mod_dvd_special (i : Fin 5) : r12bModuli i ∣ 3876 := by
  fin_cases i <;> decide

theorem r12_coeff_dvd_twice_special (i : Fin 5) : r12bCoeffs i ∣ 2*3876 := by
  fin_cases i <;> decide

theorem actual_coeff_bound_goodPart {A Q : ℕ} {N : ℤ}
    (hnz : singularTerm Q N ≠ 0) (hA : A.Coprime Q) (i : Fin 5) :
    ‖localCoeff (r12bModuli i) (r12bCoeffs i) A Q‖ ≤ ((goodPart Q).totient : ℝ)⁻¹ := by
  obtain ⟨hn,hcop,hsq,hpr⟩ := goodPart_properties hnz
  have hQ : 0<Q := Nat.pos_of_ne_zero (fun h => hnz (h ▸ term_zero_zero N))
  have he := special_mul_good Q
  have hb : 0<specialPart Q := by
    by_contra! h
    have hb0 := Nat.eq_zero_of_le_zero h
    rw [hb0,zero_mul] at he
    exact hQ.ne' he.symm
  have hbn := hcop.symm.of_dvd_left (specialPart_dvd Q)
  have hcop2 := hcop.of_dvd_right (by decide : 2∣3876)
  have hcm := (hcop2.mul_right hcop).symm.of_dvd_left (r12_coeff_dvd_twice_special i)
  have hmm := hcop.symm.of_dvd_left (r12_mod_dvd_special i)
  have hm : 0<r12bModuli i := by fin_cases i <;> decide
  have h := actual_coeff_bound_split hb hn hm hbn hcm hmm hsq (he.symm ▸ hA)
  rw [he] at h
  exact h

theorem actual_term_norm_bound {Q : ℕ} {N : ℤ} (hnz : singularTerm Q N ≠ 0) :
    ‖singularTerm Q N‖ ≤ (Q : ℝ) / ((goodPart Q).totient : ℝ)^5 := by
  classical
  have hphase (A : ℕ) : ‖Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑N * ↑A / ↑Q))‖ = 1 := by
    rw [Complex.norm_exp]
    have he : (-(2 * ↑Real.pi * Complex.I * ↑N * ↑A / ↑Q) : ℂ).re = 0 := by
      simp [Complex.div_re,Complex.mul_re,Complex.mul_im]
    rw [he,Real.exp_zero]
  have hcard : (reducedNumerators Q).card ≤ Q := by
    unfold reducedNumerators
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range Q)
  unfold singularTerm
  calc
    _ ≤ ∑ A ∈ reducedNumerators Q,
      ‖Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑N * ↑A / ↑Q)) *
      ∏ i, localCoeff (r12bModuli i) (r12bCoeffs i) A Q‖ := norm_sum_le _ _
    _ ≤ ∑ _A ∈ reducedNumerators Q, (((goodPart Q).totient : ℝ)⁻¹)^5 := by
      apply Finset.sum_le_sum
      intro A hA
      rw [norm_mul,hphase,one_mul,norm_prod]
      have hprod : (∏ i : Fin 5, ‖localCoeff (r12bModuli i) (r12bCoeffs i) A Q‖) ≤
          ∏ _i : Fin 5, ((goodPart Q).totient : ℝ)⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro i hi; positivity
        · intro i hi
          exact actual_coeff_bound_goodPart hnz (mem_reducedNumerators.mp hA).2 i
      simpa using hprod
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,inv_pow,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem denominator_pseries_bound (Q : ℕ) (N : ℤ) :
    ‖singularTerm Q N‖ ≤ (3876:ℝ)^3 / (Q : ℝ)^2 := by
  by_cases hnz : singularTerm Q N = 0
  · rw [hnz,norm_zero]; positivity
  · obtain ⟨hn,hcop,hsq,hpr⟩ := goodPart_properties hnz
    have hpow := good_totient_pow _ hsq hpr
    have hQ : 0<Q := Nat.pos_of_ne_zero (fun h => hnz (h ▸ term_zero_zero N))
    have hB := Nat.le_of_dvd (by decide : 0 < 3876) (specialPart_dvd Q)
    have he := special_mul_good Q
    have htp : 0 < (goodPart Q).totient := Nat.totient_pos.mpr hn
    have hrpow : ((goodPart Q : ℕ) : ℝ)^3 ≤ ((goodPart Q).totient : ℝ)^5 := by exact_mod_cast hpow
    have hQle : (Q : ℝ) ≤ 3876 * (goodPart Q : ℝ) := by
      exact_mod_cast (he.symm.le.trans (Nat.mul_le_mul_right _ hB))
    have hnreal : 0 < (goodPart Q : ℝ) := by exact_mod_cast hn
    have hQreal : 0 < (Q : ℝ) := by exact_mod_cast hQ
    have htreal : 0 < ((goodPart Q).totient : ℝ) := by exact_mod_cast htp
    calc
      _ ≤ (Q : ℝ) / ((goodPart Q).totient : ℝ)^5 := actual_term_norm_bound hnz
      _ ≤ (Q : ℝ) / (goodPart Q : ℝ)^3 := by
        exact div_le_div_of_nonneg_left hQreal.le (pow_pos hnreal _) hrpow
      _ ≤ (3876:ℝ)^3 / (Q : ℝ)^2 := by
        apply (div_le_div_iff₀ (pow_pos hnreal _) (pow_pos hQreal _)).mpr
        have hcube := pow_le_pow_left₀ hQreal.le hQle 3
        convert hcube using 1 <;> ring

theorem actual_absolute_summable (N : ℤ) : Summable (fun Q => ‖singularTerm Q N‖) := by
  have h : Summable (fun Q : ℕ => 1 / (Q : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h' : Summable (fun Q : ℕ => (3876:ℝ)^3 / (Q : ℝ)^2) := by
    simpa [div_eq_mul_inv] using h.mul_left ((3876:ℝ)^3)
  exact h'.of_nonneg_of_le (fun _ => norm_nonneg _) (fun Q => denominator_pseries_bound Q N)

theorem actual_singular_series_lower (N : ℤ) (hN : N ≡ 1499 [ZMOD 12]) :
    (∑' Q, singularTerm Q N) =
      ((actualSpecialFactor N * ∏' p,actualGoodFactor N p : ℝ) : ℂ) ∧
      (9264/100000 : ℝ) < actualSpecialFactor N * ∏' p,actualGoodFactor N p :=
  ⟨actual_series_identification N hN (actual_absolute_summable N).of_norm,
    (actual_net_converges N hN).2⟩

#print axioms actual_coeff_bound_goodPart
#print axioms denominator_pseries_bound
#print axioms actual_absolute_summable
#print axioms actual_singular_series_lower
end Kourovka.Analytic
