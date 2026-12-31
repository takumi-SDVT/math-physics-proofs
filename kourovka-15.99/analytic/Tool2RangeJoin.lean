import Tool2ApproxExact
import Tool1Join

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real

/-- Any candidate at scale Xv has t at least min(1,v) times the
unscaled max. This is the uniform infinite-range geometric bound. -/
lemma scale_t_lower (θ : ℝ) {X v : ℝ} (hX : 0<X) (hv : 0≤v) (r : ℚ) :
    min 1 v*t θ X r≤t θ (X*v) r := by
  unfold t
  rw [mul_max_of_nonneg _ _ (le_min zero_le_one hv)]
  apply max_le
  · exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans (le_max_left _ _)
  · have hC : 0≤X*r.den*|2*θ-r|/4 := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hC).trans
      ((show v*(X*r.den*|2*θ-r|/4)=X*v*r.den*|2*θ-r|/4 by ring).le.trans (le_max_right _ _))

theorem uniform_t_lower (θ : ℝ) {X v ρ : ℝ} (hX : 0<X) (hv : 0≤v)
    (hρ : ∀ r : ℚ,ρ≤t θ X r) (r : ℚ) : min 1 v*ρ≤t θ (X*v) r :=
  (mul_le_mul_of_nonneg_left (hρ r) (le_min zero_le_one hv)).trans (scale_t_lower θ hX hv r)

/-- Exact logical complement of Tool1. On the actual nonnegative shifted
phases a qualifying rational must have nonnegative numerator. -/
theorem tool1_candidate_or_outside {θ X : ℝ} (hθ : 0≤θ) (hX : 1.2e6<X) :
    (∃ q : ℕ,0<q ∧ q≤150000 ∧ ∃ a : ℕ,
       |2*θ-(a:ℝ)/q|≤1.2e6/((q:ℝ)*X)) ∨ outsideTool1 θ X := by
  classical
  by_cases ho : outsideTool1 θ X
  · exact Or.inr ho
  left
  unfold outsideTool1 at ho
  push Not at ho
  obtain ⟨r,hr,herr⟩:=ho
  have hqp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have xp : 0<X := by linarith
  have hnum : 0≤r.num := by
    by_contra! hneg
    have h1 : (r.num:ℝ)≤ -1 := by exact_mod_cast (show r.num≤ -1 by omega)
    have hcast : (r:ℝ)≤ -1/(r.den:ℝ) := by
      rw [Rat.cast_def]
      exact div_le_div_of_nonneg_right h1 hqp.le
    have hdiff : 1/(r.den:ℝ)≤2*θ-(r:ℝ) := by rw [neg_div] at hcast; linarith
    have hdiff' := hdiff.trans (le_abs_self _)
    have he := hdiff'.trans herr
    have he' := (le_div_iff₀ (mul_pos hqp xp)).mp he
    have hcancel : 1/(r.den:ℝ)*((r.den:ℝ)*X)=X := by field_simp
    rw [hcancel] at he'
    linarith
  refine ⟨r.den,r.den_pos,hr,r.num.natAbs,?_⟩
  have hcast : (r.num.natAbs:ℝ)=(r.num:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℝ)) (Int.natAbs_of_nonneg hnum)
  rw [hcast,←Rat.cast_def]
  exact herr

#print axioms uniform_t_lower
#print axioms tool1_candidate_or_outside
end Kourovka.Analytic.Tool2
