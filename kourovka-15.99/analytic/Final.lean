import Weighted
open Real MeasureTheory FourierTransform
open scoped ArithmeticFunction.vonMangoldt
namespace A17
-- Exact R12Discharge.r12Major type with local, definitionally matching names.
def R12Major : Prop :=
  ∀ {x : ℝ}, 1 ≤ x → ∀ (δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ {T0 : ℝ}, max (10 * π * |δ|) 50 ≤ T0 →
    ‖Schar χ (fun n => ((Λ n * phi (n / x) : ℝ) : ℂ)) (δ / x) -
        (if q = 1 then 𝓕 (fun u => (b u : ℂ)) (-δ) * x else 0)‖ ≤ Raw.err932N q T0 δ x * x

theorem of_r12Major (major : R12Major) {X : ℝ} (hx : 4*10^22 ≤ X) :
    (∑' n : ℕ, if n % 12 = 1 then (Λ n : ℝ)^2 * b ((n:ℝ)/X)^2 else 0)
      ≤ X*B2/4*(log X+0.4) := by
  apply weighted hx
  intro x hp q _ _ χ prim
  exact major hp 0 χ prim (by simp; linarith [(growth hx).1])

theorem L2 (major : R12Major) {X : ℝ} (hx : 4*10^22 ≤ X) :
    (∫ β in Set.Ioc (0:ℝ) 1, ‖S X β‖^2) ≤ X*B2/4*(log X+0.4) := by
  rw [parseval (onset hx).1]
  exact of_r12Major major hx

theorem scales {k : ℤ} (hk : 2*10^24 ≤ k) :
    let N : ℝ := 12*((k:ℝ)-9410)+1499
    4.4*10^22 < N/544 ∧ N/544 < N/152 := by
  have h : (2:ℝ)*10^24 ≤ k := by exact_mod_cast hk
  dsimp
  constructor <;> linarith
#print R12Major
#print axioms of_r12Major
#print axioms L2
#print axioms scales
end A17
