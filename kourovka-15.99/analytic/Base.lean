import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
open Real MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace A17
def b (t : ℝ) := if 0 < t then t^2 * exp (-(t^2)/2) else 0
def B2 : ℝ := 3 * √π / 8
def term (X : ℝ) (n : ℕ) : ℝ :=
  if n % 12 = 1 then (Λ n : ℝ)^2 * b ((n : ℝ)/X)^2 else 0
def coeff (X : ℝ) (n : ℕ) : ℂ :=
  if n % 12 = 1 then ((Λ n * b ((n : ℝ)/X) : ℝ) : ℂ) else 0
def Target (X : ℝ) : Prop := (∑' n : ℕ, term X n) ≤ X * B2 / 4 * (log X + 0.4)
theorem b_sq {t : ℝ} (ht : 0 < t) : b t ^ 2 = t^4 * exp (-(t^2)) := by
  rw [b, if_pos ht, mul_pow, sq (exp _), ← exp_add]
  ring_nf
#print axioms b_sq
end A17
