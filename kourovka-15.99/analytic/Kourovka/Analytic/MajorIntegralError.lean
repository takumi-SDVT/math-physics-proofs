import Kourovka.Analytic.MajorProductJoin
import Kourovka.Analytic.MajorDenominators

noncomputable section
namespace Kourovka.Analytic
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
open MeasureTheory Set ReducedDenominator MajorDenominators
open scoped BigOperators

def r12MajorProductErr : ℚ := 60 * ∑ Q ∈ denoms, Q.totient * r12ErrorMass Q

/-- Integrated product error for the exact major arcs in the y=N(α-A/Q)
coordinate. The argument E_i is the actual normalized sum at that coordinate.
Twists of absolute value 1 include the original e(-Nα). -/
theorem r12_major_integral_error
    (S : ℕ → ℕ → ℝ → Fin 5 → ℂ)
    (twist : ℕ → ℕ → ℝ → ℂ)
    (hS : ∀ Q ∈ denoms, ∀ A ∈ reducedNumerators Q, ∀ y ∈ Icc (-30:ℝ) 30,
      ∀ i, ‖S A Q y i - r12LocalMain A Q y i‖ ≤ (r12ErrorRat i : ℝ))
    (hT : ∀ A Q y, ‖twist A Q y‖ = 1)
    (hint : ∀ Q ∈ denoms, ∀ A ∈ reducedNumerators Q,
      IntegrableOn (fun y => twist A Q y *
        ((∏ i, S A Q y i) - ∏ i, r12LocalMain A Q y i)) (Icc (-30:ℝ) 30)) :
    ‖∑ Q ∈ denoms, ∑ A ∈ reducedNumerators Q, ∫ y in Icc (-30:ℝ) 30,
        twist A Q y * ((∏ i, S A Q y i) - ∏ i, r12LocalMain A Q y i)‖
      ≤ (r12MajorProductErr : ℝ) := by
  classical
  have hh {Q A : ℕ} (hQ : Q ∈ denoms) (hA : A ∈ reducedNumerators Q) :
      ‖∫ y in Icc (-30:ℝ) 30, twist A Q y *
        ((∏ i, S A Q y i) - ∏ i, r12LocalMain A Q y i)‖ ≤ 60*(r12ErrorMass Q:ℝ) := by
    let I := Icc (-30:ℝ) 30
    have hc : IntegrableOn (fun _ : ℝ => (r12ErrorMass Q:ℝ)) I :=
      integrableOn_const (μ:=volume) isCompact_Icc.measure_lt_top.ne
    have hb : ∀ y ∈ I, ‖twist A Q y *
        ((∏ i, S A Q y i) - ∏ i, r12LocalMain A Q y i)‖ ≤ (r12ErrorMass Q:ℝ) := by
      intro y hy
      rw [norm_mul,hT,one_mul]
      exact r12_actual_product_error (mem_denoms.mp hQ).1 (mem_reducedNumerators.mp hA).2
        y (S A Q y) (hS Q hQ A hA y hy)
    calc
      _ ≤ ∫ y in I, ‖twist A Q y *
        ((∏ i, S A Q y i) - ∏ i, r12LocalMain A Q y i)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y in I, (r12ErrorMass Q:ℝ) :=
        setIntegral_mono_on (hint Q hQ A hA).norm hc measurableSet_Icc hb
      _ = _ := by norm_num [I,Real.volume_real_Icc]
  calc
    _ ≤ ∑ Q ∈ denoms, ‖∑ A ∈ reducedNumerators Q, ∫ y in Icc (-30:ℝ) 30,
        twist A Q y * ((∏ i, S A Q y i) - ∏ i, r12LocalMain A Q y i)‖ := norm_sum_le _ _
    _ ≤ ∑ Q ∈ denoms, ∑ A ∈ reducedNumerators Q, 60*(r12ErrorMass Q:ℝ) := by
      apply Finset.sum_le_sum
      intro Q hQ
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun A hA => hh hQ hA)
    _ = _ := by
      unfold r12MajorProductErr
      push_cast
      simp only [Finset.sum_const, nsmul_eq_mul,reducedNumerators_card,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q hQ
      ring

#print axioms r12_major_integral_error
end Kourovka.Analytic
