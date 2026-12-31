import Twist
import Errors
import Mass
open Real FourierTransform
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace A17
def phi (t : ℝ) := t^2 * exp (-t^2/2)
def Schar {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ) :=
  ∑' n : ℕ, a n * χ (n : ZMod q) * A17Local.e (n * β)
def Bound {q : ℕ} (χ : DirichletCharacter ℂ q) (x δ T0 : ℝ) : Prop :=
  ‖Schar χ (fun n => ((Λ n * phi (n / x) : ℝ) : ℂ)) (δ / x) -
    (if q = 1 then 𝓕 (fun u => (b u : ℂ)) (-δ) * x else 0)‖ ≤ Raw.err932N q T0 δ x * x
def MajorAt (t : ℝ) : Prop :=
  ∀ {x : ℝ}, 1 ≤ x → ∀ {q : ℕ} [NeZero q], q ≤ 12 →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → Bound χ x 0 t
end A17
