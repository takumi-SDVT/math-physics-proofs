import New.Main
import TernaryGoldbach.MajorArcs.Prop932
import TernaryGoldbach.MinorArcs.PointwiseBound
import TernaryGoldbach.MinorArcs.LargeSieveProof
import TernaryGoldbach.Prelim.RamareMoebius

-- Source proposal, uncompiled. See the accompanying report for both pins.
-- Estimate signatures adapted from calr3/ternary-goldbach at 2301f041.
set_option autoImplicit false
namespace TernaryGoldbach

theorem r12Zeros (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    MajorArcs.GRHUpTo χ T :=
  fun ρ hz hpos hlt _ => New.zeros_on_line New.grh q χ ρ hpos hlt hz

theorem r12Platt : PlattGRH :=
  fun q _ χ _ =>
    ⟨fun _ _ => r12Zeros q χ _, fun _ _ => r12Zeros q χ _⟩

theorem r12Ramare : RamareMoebius :=
  Prelim.ramareMoebius_of_plattGRH r12Platt

namespace MajorArcs
open Real MeasureTheory FourierTransform
open scoped ArithmeticFunction.vonMangoldt
open TernaryGoldbach.Helfgott (phi)

theorem r12Major {x : ℝ} (hx : 1 ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) :
    ‖Schar χ (fun n => ((Λ n * phi (n / x) : ℝ) : ℂ)) (δ / x) -
        (if q = 1 then 𝓕 (fun u => (phiPos u : ℂ)) (-δ) * x else 0)‖ ≤ err932N q T0 δ x * x := by
  exact prop_9_3_2 hx δ χ hχ hT0 (r12Zeros q χ T0)

end MajorArcs
namespace MinorArcs
section
open Real
open TernaryGoldbach.Helfgott (eta2 S)

theorem r12Pointwise {α x δ : ℝ} {a : ℤ} {q : ℕ} (hx : 2.16e20 ≤ x)
    (h : Approx2 α x δ a q (3 / 4 * x ^ (2 / 3 : ℝ))) :
    let δ₀ := max 2 (|δ| / 4)
    ((q : ℝ) ≤ x ^ (1 / 3 : ℝ) / 6 →
      ‖S eta2 x α‖ ≤
        (R x (δ₀ * q) * Real.log (δ₀ * q) + 0.8764) / √(δ₀ * Nat.totient q) * x +
          2.526 * x / √(δ₀ * q) + 2 * x / (δ₀ * q) * L (δ₀ * q) q + 3.8 * x ^ (5 / 6 : ℝ)) ∧
    (x ^ (1 / 3 : ℝ) / 6 < q →
      ‖S eta2 x α‖ ≤
        0.276 * x ^ (5 / 6 : ℝ) * Real.log x ^ (3 / 2 : ℝ) + 1234 * x ^ (2 / 3 : ℝ) * Real.log x) := by
  letI : Fact PlattGRH := ⟨r12Platt⟩
  letI : Fact RamareMoebius := ⟨r12Ramare⟩
  exact theorem_3_1_1 hx h
end

open MeasureTheory Set
open TernaryGoldbach.Helfgott (majorArcs)

theorem r12Sieve {x δ₀ Q₀ : ℝ} {a : ℕ → ℂ} (ha : PrimeSupported x a)
    (hQ₀ : 1e5 ≤ Q₀) (hδ₀ : 2 ≤ δ₀) (hx : (20000 * Q₀) ^ 2 ≤ x / (2 * δ₀))
    (hρ : 2 * Q₀ ≤ (2 * √(x / (2 * δ₀))) ^ (0.6 : ℝ)) :
    ∫ α in Ioc (0 : ℝ) 1 ∩ majorArcs δ₀ Q₀ x, ‖expTsum a α‖ ^ 2 ≤
      (Real.log (2 * Q₀) + 2) / (Real.log (2 * √(x / (2 * δ₀))) + cE) * ∑' n, ‖a n‖ ^ 2 := by
  letI : Fact PlattGRH := ⟨r12Platt⟩
  exact cor_12_2_5 ha hQ₀ hδ₀ hx hρ

end MinorArcs
#print r12Platt
#print axioms r12Platt
#print axioms r12Ramare
#check @MajorArcs.r12Major
#check @MinorArcs.r12Pointwise
#check @MinorArcs.r12Sieve
#print axioms MajorArcs.r12Major
#print axioms MinorArcs.r12Pointwise
#print axioms MinorArcs.r12Sieve
end TernaryGoldbach

