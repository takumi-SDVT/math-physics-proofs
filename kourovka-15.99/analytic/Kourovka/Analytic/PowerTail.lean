import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Kourovka.Analytic
open MeasureTheory Set Filter Topology

noncomputable def powerTail (R C : ℝ) (n : ℕ) (x : ℝ) :=
  (Ioi R).indicator (fun t => C/t^n) |x|

theorem pos_inverse_integrable (R C : ℝ) (n : ℕ) (hR : 0<R) (hn : 1<n) :
    IntegrableOn (fun t : ℝ => C/t^n) (Ioi R) := by
  have h := (integrableOn_Ioi_rpow_of_lt (a:=-(n:ℝ))
    (by exact_mod_cast (show -(n:ℤ) < -1 by omega)) hR).const_mul C
  apply Integrable.congr h
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi R) measurableSet_Ioi] with x hx
  change C * x ^ (-(n:ℝ)) = C/x^n
  rw [Real.rpow_neg (hR.trans hx).le,Real.rpow_natCast,div_eq_mul_inv]

theorem pos_inverse_integral (R C : ℝ) (n : ℕ) (hR : 0<R) (hn : 1<n) :
    (∫ t in Ioi R, C/t^n) = C/(((n-1:ℕ):ℝ)*R^(n-1)) := by
  have he : (∫ t in Ioi R, C/t^n) = ∫ t in Ioi R, C*t^(-(n:ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change C/x^n = C*x^(-(n:ℝ))
    rw [Real.rpow_neg (hR.trans hx).le,Real.rpow_natCast,div_eq_mul_inv]
  rw [he,integral_const_mul,integral_Ioi_rpow_of_lt (by exact_mod_cast (show -(n:ℤ)< -1 by omega)) hR]
  have hh : -(n:ℝ)+1 = -((n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤n)]
    push_cast; ring
  rw [hh,Real.rpow_neg hR.le,Real.rpow_natCast]
  have hnn : ((n-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n-1≠0 by omega)
  field_simp
  <;> ring

theorem powerTail_integrable (R C : ℝ) (n : ℕ) (hR : 0<R) (hn : 1<n) :
    Integrable (powerTail R C n) := by
  let f : ℝ→ℝ := (Ioi R).indicator (fun t => C/t^n)
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioi).mpr
    (pos_inverse_integrable R C n hR hn)
  have hi : IntegrableOn (fun x => f |x|) (Ioi 0) := by
    apply hf.integrableOn.congr_fun _ measurableSet_Ioi
    intro x hx
    change f x = f |x|
    rw [abs_of_pos (show 0<x from hx)]
  have hj : IntegrableOn (fun x => f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp_rw [Function.comp_def,abs_neg,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hi
  have h := hj.union hi
  rw [Iic_union_Ioi] at h
  exact integrableOn_univ.mp h

theorem powerTail_integral (R C : ℝ) (n : ℕ) (hR : 0<R) (hn : 1<n) :
    (∫ x : ℝ, powerTail R C n x) = 2*C/(((n-1:ℕ):ℝ)*R^(n-1)) := by
  unfold powerTail
  rw [integral_comp_abs, setIntegral_indicator measurableSet_Ioi]
  rw [inter_eq_right.mpr (Ioi_subset_Ioi hR.le),pos_inverse_integral R C n hR hn]
  ring

theorem symmetric_tail_le (f : ℝ → ℝ) (R C : ℝ) (n : ℕ)
    (hR : 0<R) (hn : 1<n) (hf : AEStronglyMeasurable f volume)
    (hpos : ∀ x, 0≤f x) (hbound : ∀ x, R < |x| → f x≤C/|x|^n) :
    IntegrableOn f {x | R < |x|} ∧
      (∫ x in {x | R < |x|}, f x) ≤ 2*C/(((n-1:ℕ):ℝ)*R^(n-1)) := by
  let s := {x : ℝ | R < |x|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have hmeas : AEStronglyMeasurable (s.indicator f) volume := hf.indicator hs
  have hi : Integrable (s.indicator f) := by
    apply (powerTail_integrable R C n hR hn).mono' hmeas
    filter_upwards with x
    by_cases hx : x∈s
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (hpos x)]
      change f x ≤ (Ioi R).indicator (fun t => C/t^n) |x|
      rw [indicator_of_mem (show |x|∈Ioi R from hx)]
      exact hbound x hx
    · rw [indicator_of_notMem hx,norm_zero]
      change 0≤(Ioi R).indicator (fun t => C/t^n) |x|
      rw [indicator_of_notMem (show |x|∉Ioi R from hx)]
  refine ⟨(integrable_indicator_iff hs).mp hi,?_⟩
  change (∫ x in s,f x) ≤ _
  rw [← integral_indicator hs,← powerTail_integral R C n hR hn]
  apply integral_mono hi (powerTail_integrable R C n hR hn)
  intro x
  by_cases hx : x∈s
  · rw [indicator_of_mem hx]
    change f x≤(Ioi R).indicator (fun t => C/t^n) |x|
    rw [indicator_of_mem (show |x|∈Ioi R from hx)]
    exact hbound x hx
  · rw [indicator_of_notMem hx]
    change 0≤(Ioi R).indicator (fun t => C/t^n) |x|
    rw [indicator_of_notMem (show |x|∉Ioi R from hx)]

#print axioms symmetric_tail_le
end Kourovka.Analytic
