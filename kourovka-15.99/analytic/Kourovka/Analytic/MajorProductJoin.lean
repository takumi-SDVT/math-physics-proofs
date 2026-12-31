import Kourovka.Analytic.MajorProductError
import Kourovka.Analytic.AbsoluteMass
import Kourovka.Analytic.FourierTailBounds

noncomputable section
namespace Kourovka.Analytic
open ReducedDenominator FourierTransform
open scoped BigOperators

def r12Weights : Fin 5 → ℝ := ![0.12,0.07,0.25,0.25,0.07]
def r12ErrorRat : Fin 5 → ℚ := ![6/1000000,88/10000000,250/100000000,340/100000000,86/10000000]
def r12Eta (i : Fin 5) : ℝ → ℝ := if i=2 ∨ i=3 then A17.b else A18.s

def r12Hat (i : Fin 5) (y : ℝ) : ℂ :=
  𝓕 (fun t => (r12Eta i t : ℂ)) (- (r12Weights i*y)) / L1

def r12LocalMain (A Q : ℕ) (y : ℝ) (i : Fin 5) : ℂ :=
  localCoeff (r12bModuli i) (r12bCoeffs i) A Q * r12Hat i y

def r12ErrorMass (Q : ℕ) : ℚ :=
  (∏ i : Fin 5, (normCoeffRat (r12bModuli i) (r12bCoeffs i) Q + r12ErrorRat i)) -
    ∏ i : Fin 5, normCoeffRat (r12bModuli i) (r12bCoeffs i) Q

theorem r12Hat_le_one (i : Fin 5) (y : ℝ) : ‖r12Hat i y‖ ≤ 1 := by
  unfold r12Hat
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos L1_pos]
  by_cases h : i=2 ∨ i=3
  · simp only [r12Eta,h,if_true]
    exact normHatB_le_one _
  · simp only [r12Eta,h,if_false]
    exact normHatS_le_one _

theorem r12LocalMain_bound {A Q : ℕ} (hQ : 0<Q) (hA : A.Coprime Q)
    (y : ℝ) (i : Fin 5) :
    ‖r12LocalMain A Q y i‖ ≤ (normCoeffRat (r12bModuli i) (r12bCoeffs i) Q : ℝ) := by
  unfold r12LocalMain
  rw [norm_mul,actual_coeff_norm_rat (by fin_cases i <;> decide) hQ hA]
  have hnon : 0 ≤ (normCoeffRat (r12bModuli i) (r12bCoeffs i) Q : ℝ) := by
    exact_mod_cast normCoeffRat_nonneg (r12bModuli i) (r12bCoeffs i) Q
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (r12Hat_le_one i y) hnon

/-- The real error constant computed by the rational major checker bounds the
actual product at each point, once the five numerical pointwise errors are certified.
No assumption that any coefficient is nonzero. -/
theorem r12_actual_product_error {A Q : ℕ} (hQ : 0<Q) (hA : A.Coprime Q)
    (y : ℝ) (S : Fin 5 → ℂ)
    (hS : ∀ i, ‖S i - r12LocalMain A Q y i‖ ≤ (r12ErrorRat i : ℝ)) :
    ‖(∏ i, S i) - ∏ i, r12LocalMain A Q y i‖ ≤ (r12ErrorMass Q : ℝ) := by
  have h := norm_prod_perturbation Finset.univ (r12LocalMain A Q y)
    (fun i => S i - r12LocalMain A Q y i)
    (fun i => (normCoeffRat (r12bModuli i) (r12bCoeffs i) Q : ℝ))
    (fun i => (r12ErrorRat i : ℝ))
    (fun i _ => r12LocalMain_bound hQ hA y i) (fun i _ => hS i)
  have he : ∀ i, r12LocalMain A Q y i + (S i - r12LocalMain A Q y i) = S i := by
    intro i; ring
  simp_rw [he] at h
  unfold r12ErrorMass
  push_cast
  exact h

#print axioms r12_actual_product_error
end Kourovka.Analytic
