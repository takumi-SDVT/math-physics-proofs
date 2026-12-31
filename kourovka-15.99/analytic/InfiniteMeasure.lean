import InfiniteLevel
import ActualMinorL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory ReducedDenominator
set_option maxHeartbeats 600000

def projectedArcs (X Q : ℝ) : Set ℝ :=
  {α | ∃ r : ℚ, (r.den:ℝ)≤Q ∧ |α-r|<15*Q/(r.den*X)}

lemma projectedArcs_measurable (X Q : ℝ) : MeasurableSet (projectedArcs X Q) := by
  have he : projectedArcs X Q = ⋃ r : ℚ, {α : ℝ | (r.den:ℝ)≤Q ∧ |α-r|<15*Q/(r.den*X)} := by
    ext α; simp [projectedArcs]
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  by_cases h : (r.den:ℝ)≤Q
  · simpa only [h,true_and] using (measurableSet_lt (by fun_prop : Measurable (fun α : ℝ => |α-(r:ℝ)|)) measurable_const)
  · simp [h]

lemma projectedArcs_add_one (X Q α : ℝ) :
    α+1∈projectedArcs X Q ↔ α∈projectedArcs X Q := by
  change (∃ r : ℚ, (r.den:ℝ)≤Q ∧ |α+1-r|<15*Q/(r.den*X)) ↔
    (∃ r : ℚ, (r.den:ℝ)≤Q ∧ |α-r|<15*Q/(r.den*X))
  constructor
  · rintro ⟨r,hq,hr⟩
    have he : (r-1).den=r.den := by
      rw [sub_eq_add_neg, show -(1:ℚ)=((-1:ℤ):ℚ) by norm_num,Rat.add_intCast_den]
    refine ⟨r-1,?_,?_⟩
    · simpa [he] using hq
    · rw [he, Rat.cast_sub, Rat.cast_one, show α-((r:ℝ)-1)=α+1-r by ring]
      exact hr
  · rintro ⟨r,hq,hr⟩
    have he : (r+1).den=r.den := by simpa using Rat.add_intCast_den r 1
    refine ⟨r+1,?_,?_⟩
    · simpa [he] using hq
    · rw [he,Rat.cast_add,Rat.cast_one,show α+1-((r:ℝ)+1)=α-r by ring]
      exact hr

def levelRegion (N R : ℝ) : Set ℝ := minor N ∩ {α | rLevel N α≤R}
lemma levelRegion_measurable (N R : ℝ) : MeasurableSet (levelRegion N R) :=
  (measurableSet_Icc.diff (major_measurable N)).inter
    (measurableSet_le (rLevel_measurable N) measurable_const)

lemma levelRegion_projected {N R α : ℝ} (hN : 0<N) (hR : 300000≤R)
    (hα : α∈levelRegion N R) (j : Fin 2) :
    (r12bCoeffs (bRow j):ℝ)*α∈projectedArcs (r12X N (bRow j)) (205*R) :=
  level_projection hN hR hα.2 j

lemma periodic_indicator_scale (f : ℝ→ℝ) (hc : Continuous f) (hp : Function.Periodic f 1)
    (X Q a : ℝ) (c : ℕ) (hcn : 0<c) :
    (∫ α in Icc a (a+1),(projectedArcs X Q).indicator f ((c:ℝ)*α)) =
      ∫ α in Ioc (0:ℝ) 1 ∩ projectedArcs X Q,f α := by
  let g := (projectedArcs X Q).indicator f
  have hs := projectedArcs_measurable X Q
  have hg : ∀ t s, IntervalIntegrable g volume t s := by
    intro t s
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hc.intervalIntegrable t s)).indicator hs
  have hgper : Function.Periodic g 1 := by
    intro α
    unfold g
    by_cases hα : α∈projectedArcs X Q
    · rw [indicator_of_mem ((projectedArcs_add_one X Q α).2 hα),indicator_of_mem hα,hp α]
    · rw [indicator_of_notMem (mt (projectedArcs_add_one X Q α).1 hα),indicator_of_notMem hα]
  have hcp : (0:ℝ)<c := by exact_mod_cast hcn
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : a≤a+1)]
  change (∫ α in a..a+1,g ((c:ℝ)*α))=_
  rw [intervalIntegral.integral_comp_mul_left g hcp.ne']
  have he : (c:ℝ)*(a+1)=c*a+(c:ℝ) := by ring
  rw [he]
  have hperiod := hgper.intervalIntegral_add_zsmul_eq (c:ℤ) ((c:ℝ)*a) hg
  simp only [zsmul_eq_mul,Int.cast_natCast,mul_one] at hperiod
  rw [hperiod]
  rw [hgper.intervalIntegral_add_eq ((c:ℝ)*a) 0]
  simp only [zero_add,smul_eq_mul,Int.cast_natCast]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      setIntegral_indicator hs]
  field_simp

theorem level_integral_le_projected {N R : ℝ} (hN : 0<N) (hR : 300000≤R)
    (j : Fin 2) (f : ℝ→ℝ) (hc : Continuous f) (hp : Function.Periodic f 1)
    (hf : ∀ x,0≤f x) :
    (∫ α in levelRegion N R,f ((r12bCoeffs (bRow j):ℝ)*α)) ≤
    ∫ α in Ioc (0:ℝ) 1 ∩ projectedArcs (r12X N (bRow j)) (205*R),f α := by
  let P := projectedArcs (r12X N (bRow j)) (205*R)
  let c := r12bCoeffs (bRow j)
  let g := fun α => P.indicator f ((c:ℝ)*α)
  let a := -30/N
  have hsubset : levelRegion N R⊆Icc a (a+1) := by
    intro α hα
    have hh := hα.1.1
    change -30/N≤α ∧ α≤1-30/N at hh
    exact ⟨hh.1,by convert hh.2 using 1 <;> dsimp [a] <;> ring⟩
  have hg : IntegrableOn g (Icc a (a+1)) := by
    have hms : MeasurableSet ((fun α : ℝ => (c:ℝ)*α) ⁻¹' P) :=
      (projectedArcs_measurable _ _).preimage (by fun_prop)
    have he : g = ((fun α : ℝ => (c:ℝ)*α) ⁻¹' P).indicator (fun α => f ((c:ℝ)*α)) := by rfl
    rw [he]
    exact (hc.comp (by fun_prop)).integrableOn_Icc.indicator hms
  have hg0 : ∀ x,0≤g x := by intro x; exact indicator_nonneg (fun y _=>hf y) _
  have he : (∫ α in levelRegion N R,f ((c:ℝ)*α)) = ∫ α in levelRegion N R,g α := by
    apply setIntegral_congr_fun (levelRegion_measurable _ _)
    intro x hx
    exact (indicator_of_mem (levelRegion_projected hN hR hx j) f).symm
  rw [he]
  have hcpos : 0<c := by fin_cases j <;> norm_num [c,bRow,r12bCoeffs]
  exact (setIntegral_mono_set hg (Filter.Eventually.of_forall hg0) (Filter.Eventually.of_forall hsubset)).trans_eq
    (periodic_indicator_scale f hc hp _ _ a c hcpos)

#print axioms level_integral_le_projected
end Kourovka.Analytic
