import InfiniteProjection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory ReducedDenominator
set_option maxHeartbeats 600000

def shiftedPhase (α : ℝ) (i b : Fin 3) : ℝ :=
  (r12bCoeffs (sRow i):ℝ)*α+r12Shift (sRow i) b
abbrev LevelIndex := Fin 3 × Fin 3 × ℚ
def levelTerm (N α : ℝ) (z : LevelIndex) : ℝ :=
  Tool2.t (shiftedPhase α z.1 z.2.1) (r12X N (sRow z.1)) z.2.2
def rawLevel (N α : ℝ) : ℝ := ⨅ z : LevelIndex, levelTerm N α z
def rLevel (N α : ℝ) : ℝ := max 300000 (rawLevel N α)

lemma levelTerm_ge_two (N α : ℝ) (z : LevelIndex) : 2≤levelTerm N α z := by
  have h : (1:ℝ)≤z.2.2.den := by exact_mod_cast z.2.2.den_pos
  exact (by linarith : (2:ℝ)≤2*(z.2.2.den:ℝ)).trans (le_max_left _ _)
lemma level_bddBelow (N α : ℝ) : BddBelow (Set.range (levelTerm N α)) :=
  ⟨2,by rintro x ⟨z,rfl⟩; exact levelTerm_ge_two N α z⟩
lemma rawLevel_le (N α : ℝ) (z : LevelIndex) : rawLevel N α≤levelTerm N α z :=
  ciInf_le (level_bddBelow N α) z
lemma rLevel_min (N α : ℝ) : 300000≤rLevel N α := le_max_left _ _
lemma levelTerm_continuous (N : ℝ) (z : LevelIndex) : Continuous (fun α => levelTerm N α z) := by
  unfold levelTerm Tool2.t shiftedPhase
  fun_prop
lemma rLevel_measurable (N : ℝ) : Measurable (rLevel N) := by
  unfold rLevel rawLevel
  exact measurable_const.max (Measurable.iInf (fun z => (levelTerm_continuous N z).measurable))

/-- All v>0 scale choices are controlled by the infimum at the original X,
rather than freezing any one approximation across the Mellin integral. -/
lemma scale_t_lower {θ X v : ℝ} (hv : 0≤v) (r : ℚ) :
    min 1 v*Tool2.t θ X r≤Tool2.t θ (X*v) r := by
  unfold Tool2.t
  rcases le_total v 1 with h|h
  · rw [min_eq_right h, mul_max_of_nonneg _ _ hv]
    apply max_le
    · exact (mul_le_of_le_one_left (by positivity) h).trans (le_max_left _ _)
    · exact (show v*(X*r.den*|2*θ-r|/4)=X*v*r.den*|2*θ-r|/4 by ring).le.trans (le_max_right _ _)
  · rw [min_eq_left h, one_mul]
    apply max_le (le_max_left _ _)
    have hh : 0≤X*r.den*|2*θ-r|/4 ∨ X*r.den*|2*θ-r|/4≤0 := le_total _ _
    rcases hh with hp|hn
    · exact ((le_mul_of_one_le_left hp h).trans (show v*(X*r.den*|2*θ-r|/4)≤X*v*r.den*|2*θ-r|/4 by ring_nf <;> rfl)).trans (le_max_right _ _)
    · exact hn.trans (le_trans (by positivity : (0:ℝ)≤2*(r.den:ℝ)) (le_max_left _ _))

lemma outside_t_base {θ X : ℝ} (hX : 0<X) (hout : Tool2.outsideTool1 θ X) (r : ℚ) :
    300000≤Tool2.t θ X r := by
  by_cases hr : r.den≤150000
  · exact (Tool2.outside_C hX hout hr).le.trans (le_max_right _ _)
  · have hq : (150000:ℝ)<r.den := by exact_mod_cast (lt_of_not_ge hr)
    exact (by linarith : (300000:ℝ)≤2*(r.den:ℝ)).trans (le_max_left _ _)

theorem rLevel_scaled_lower {N α v : ℝ} (hN : 0<N) (hv : 0≤v)
    (i b : Fin 3) (r : ℚ) (hout : Tool2.outsideTool1 (shiftedPhase α i b) (r12X N (sRow i))) :
    min 1 v*rLevel N α≤Tool2.t (shiftedPhase α i b) (r12X N (sRow i)*v) r := by
  have hX : 0<r12X N (sRow i) := by fin_cases i <;> norm_num [r12X,sRow,r12Weights,r12bCoeffs] <;> positivity
  apply le_trans _ (scale_t_lower hv r)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le (outside_t_base hX hout r)
  exact rawLevel_le N α (i,b,r)

theorem tool1_outside_of_rLevel_gt {N α : ℝ} (hN : 0<N) (hr : 300000<rLevel N α)
    (i b : Fin 3) : Tool2.outsideTool1 (shiftedPhase α i b) (r12X N (sRow i)) := by
  intro r hq
  by_contra!(hbad)
  have hX : 0<r12X N (sRow i) := by fin_cases i <;> norm_num [r12X,sRow,r12Weights,r12bCoeffs] <;> positivity
  have hqpos : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have he := (le_div_iff₀ (mul_pos hqpos hX)).mp hbad
  have hq' : (r.den:ℝ)≤150000 := by exact_mod_cast hq
  have ht : levelTerm N α (i,b,r)≤300000 := by
    apply max_le (by linarith)
    nlinarith only [he]
  have hbase : rLevel N α≤300000 := max_le le_rfl ((rawLevel_le N α (i,b,r)).trans ht)
  linarith

/-- Projection into the enlarged common large-sieve cutoff Q₀=205R.
This uses a 0.1% approximation to the infimum, not attainment; the exact
margin 204*1.001 < 205 is sufficient. No multiplicity of shifts. -/
theorem level_projection {N α R : ℝ} (hN : 0<N) (hR : 300000≤R) (hlev : rLevel N α≤R)
    (j : Fin 2) : ∃ r : ℚ, (r.den:ℝ)≤205*R ∧
      |(r12bCoeffs (bRow j):ℝ)*α-r|<15*(205*R)/(r.den*r12X N (bRow j)) := by
  have hRp : 0<R := by linarith
  have hraw : rawLevel N α < 1.001*R := by
    have hh := (le_max_right (300000:ℝ) _).trans hlev
    linarith
  obtain ⟨⟨i,b,r⟩,hr⟩ := exists_lt_of_ciInf_lt hraw
  obtain ⟨hd,ha⟩ := projection_bound hN (by positivity : 0<1.001*R) j i b r hr.le
  refine ⟨projectedRat j i b r, hd.trans ?_,ha.trans_le ?_⟩
  · fin_cases j <;> norm_num [Kproj] <;> linarith
  · apply div_le_div_of_nonneg_right
    · fin_cases j <;> norm_num [Kproj] <;> linarith
    · have hx : 0<r12X N (bRow j) := by fin_cases j <;> norm_num [r12X,bRow,r12Weights,r12bCoeffs] <;> positivity
      positivity

#print axioms rLevel_measurable
#print axioms rLevel_scaled_lower
#print axioms tool1_outside_of_rLevel_gt
#print axioms level_projection
end Kourovka.Analytic
