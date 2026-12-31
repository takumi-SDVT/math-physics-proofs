import Tool2Geometry
import Tool2MellinSwap

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real
open scoped ArithmeticFunction.vonMangoldt

/-- Literally the upstream Approx2 proposition, including integral shifts. -/
def Approx2 (α x δ : ℝ) (a : ℤ) (q : ℕ) (Q₀ : ℝ) : Prop :=
  1 ≤ q ∧ IsCoprime a (q : ℤ) ∧ (∃ k : ℤ, 2 * α = a / q + δ / x + k) ∧
    |δ / x| ≤ 1 / (q * Q₀) ∧ (q : ℝ) ≤ Q₀

def delta (θ x : ℝ) (r : ℚ) := x*(2*θ-r)

theorem close_approx2 {θ x : ℝ} (hx : 0<x) {r : ℚ} (hr : close θ x r) :
    Approx2 θ x (delta θ x r) r.num r.den (Q x) := by
  have hq : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  refine ⟨r.den_pos,?_,⟨0,?_⟩,?_,hr.1⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  · unfold delta
    rw [mul_div_cancel_left₀ _ hx.ne',Rat.cast_def r]
    push_cast
    ring
  · unfold delta
    rw [mul_div_cancel_left₀ _ hx.ne']
    exact hr.2

lemma t_eq_delta {θ x : ℝ} (hx : 0<x) (r : ℚ) :
    t θ x r=max 2 (|delta θ x r|/4)*(r.den:ℝ) := by
  have hq : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  unfold t delta
  rw [max_mul_of_nonneg _ _ hq.le,abs_mul,abs_of_pos hx]
  congr 1 <;> ring

theorem small_t_bound {θ x : ℝ} (hx : x0≤x) {r : ℚ} (hr : close θ x r)
    (hq : (r.den:ℝ)≤x^(1/3:ℝ)/6) :
    t θ x r≤x^(1/3:ℝ)/3 := by
  have xp : 0<x := lt_of_lt_of_le (by norm_num [x0]) hx
  have hqp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hQ : 0<Q x := by unfold Q; positivity
  have hδ := (le_div_iff₀ (mul_pos hqp hQ)).mp hr.2
  have hδ' : x*r.den*|2*θ-r|/4≤x/(4*Q x) := by
    apply (le_div_iff₀ (by positivity : 0<4*Q x)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hδ xp.le]
  have he : x/(4*Q x)=x^(1/3:ℝ)/3 := by
    unfold Q
    have hx23 : 0<x^(2/3:ℝ) := by positivity
    have hprod : x^(1/3:ℝ)*x^(2/3:ℝ)=x := by
      rw [←rpow_add xp,show (1/3:ℝ)+2/3=1 by norm_num,rpow_one]
    field_simp [hx23.ne'] <;> linarith
  unfold t
  exact max_le (by linarith) (hδ'.trans_eq he)

#print axioms close_approx2
#print axioms t_eq_delta
#print axioms small_t_bound
end Kourovka.Analytic.Tool2
