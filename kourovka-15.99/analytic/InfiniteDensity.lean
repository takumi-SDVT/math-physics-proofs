import InfiniteCumulative
import InfiniteRow
import MinorRatio

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory ReducedDenominator Tool2
set_option maxHeartbeats 1000000

def bDensity (N α : ℝ) : ℝ :=
    (‖r12S N 2 α‖^2/minorL2Scale N 2+‖r12S N 3 α‖^2/minorL2Scale N 3)/2

def bScaleProduct (N : ℝ) : ℝ := √(minorL2Scale N 2*minorL2Scale N 3)
def intermediateMeasure (N : ℝ) : Measure ℝ :=
    Measure.map (rLevel N) ((volume.restrict (levelRegion N (R1inf N))).withDensity
      (fun α=>ENNReal.ofReal (bDensity N α)))

lemma bScale_pos {N : ℝ} (hN : 0<N) (i : Fin 5) : 0<minorL2Scale N i := by
  have hc : (0:ℝ)<r12bCoeffs i := by fin_cases i <;> norm_num [r12bCoeffs]
  have hb : 0<A17.B2 := by linarith [B2_lower]
  unfold minorL2Scale
  exact div_pos (mul_pos hc hb) (mul_pos (sq_pos_of_pos L1_pos) hN)

lemma bDensity_nonneg {N : ℝ} (hN : 0<N) (α : ℝ) : 0≤bDensity N α := by
  unfold bDensity
  have h2 := bScale_pos hN 2
  have h3 := bScale_pos hN 3
  positivity

lemma bDensity_cont {N : ℝ} (hN : MajorRaw.Nmin≤N) : Continuous (bDensity N) := by
  unfold bDensity
  exact ((((r12S_cont hN 2).norm.pow 2).div_const _).add
    (((r12S_cont hN 3).norm.pow 2).div_const _)).div_const _

lemma bDensity_integrable {N : ℝ} (hN : MajorRaw.Nmin≤N) :
    IntegrableOn (bDensity N) (minor N) :=
  (bDensity_cont hN).integrableOn_Icc.mono_set diff_subset

lemma bProduct_le_density {N : ℝ} (hN : 0<N) (α : ℝ) :
    ‖r12S N 2 α‖*‖r12S N 3 α‖≤bScaleProduct N*bDensity N α := by
  let X := ‖r12S N 2 α‖
  let Y := ‖r12S N 3 α‖
  let a := minorL2Scale N 2
  let b := minorL2Scale N 3
  have ha : 0<a := bScale_pos hN 2
  have hb : 0<b := bScale_pos hN 3
  have hs := sqrt_pos_of_pos ha
  have ht := sqrt_pos_of_pos hb
  have h : X*Y≤(√a*√b)*((X/√a)^2+(Y/√b)^2)/2 := by
    have hsq : 0≤(X/√a-Y/√b)^2 := sq_nonneg _
    have hmul := mul_nonneg hsq (mul_nonneg hs.le ht.le)
    have he : (√a*√b)*(X/√a)*(Y/√b)=X*Y := by field_simp [hs.ne',ht.ne']
    nlinarith only [hmul,he]
  rw [div_pow,div_pow,sq_sqrt ha.le,sq_sqrt hb.le] at h
  unfold bScaleProduct bDensity
  rw [sqrt_mul ha.le]
  convert h using 1 <;> ring

lemma bDensity_integral {N : ℝ} (hN : MajorRaw.Nmin≤N) {s : Set ℝ}
    (hs : s⊆minor N) :
    (∫ α in s,bDensity N α) =
      ((∫ α in s,‖r12S N 2 α‖^2)/minorL2Scale N 2+
        (∫ α in s,‖r12S N 3 α‖^2)/minorL2Scale N 3)/2 := by
  unfold bDensity
  have h2 : IntegrableOn (fun α=>‖r12S N 2 α‖^2) s := ((r12S_cont hN 2).norm.pow 2).integrableOn_Icc.mono_set (hs.trans diff_subset)
  have h3 : IntegrableOn (fun α=>‖r12S N 3 α‖^2) s := ((r12S_cont hN 3).norm.pow 2).integrableOn_Icc.mono_set (hs.trans diff_subset)
  rw [integral_div,integral_add (h2.div_const _) (h3.div_const _),integral_div,integral_div]

lemma cumulativeBound_mono {R S : ℝ} (hR : 300000≤R) (hRS : R≤S) :
    cumulativeBound R≤cumulativeBound S := by
  unfold cumulativeBound
  have hkp : 0≤kappa := by
    unfold kappa sieveRatio
    have h1 : 0≤log XinfMin := log_nonneg (by linarith [XinfMin_large])
    have h2 : 0≤log (XinfMin/15) := log_nonneg (by linarith [XinfMin_large])
    positivity
  have hh : log (410*R)≤log (410*S) := log_le_log (by positivity) (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hkp

lemma bDensity_cumulative (major : A17.R12Major) (hnp : A22.NonprimeCumulative) (sieve : SieveInput)
    {N R : ℝ} (hN : Ninf≤N) (hR : 300000≤R) (hR1 : R≤R1inf N) :
    (∫ α in levelRegion N R,bDensity N α)≤cumulativeBound R := by
  have hNp := Ninf_pos.trans_le hN
  have hNmaj := Ninf_major hN
  rw [bDensity_integral hNmaj (s:=levelRegion N R) (show levelRegion N R⊆minor N from inter_subset_left)]
  have h2 := actual_cumulative_l2 major hnp sieve hN hR hR1 0
  have h3 := actual_cumulative_l2 major hnp sieve hN hR hR1 1
  change (∫ α in levelRegion N R,‖r12S N 2 α‖^2)≤minorL2Scale N 2*cumulativeBound R at h2
  change (∫ α in levelRegion N R,‖r12S N 3 α‖^2)≤minorL2Scale N 3*cumulativeBound R at h3
  have h2' : (∫ α in levelRegion N R,‖r12S N 2 α‖^2)/minorL2Scale N 2≤cumulativeBound R := (div_le_iff₀ (bScale_pos hNp 2)).2 (by rwa [mul_comm])
  have h3' : (∫ α in levelRegion N R,‖r12S N 3 α‖^2)/minorL2Scale N 3≤cumulativeBound R := (div_le_iff₀ (bScale_pos hNp 3)).2 (by rwa [mul_comm])
  linarith

lemma intermediateMeasure_apply {N R : ℝ} (hN : Ninf≤N) :
    (intermediateMeasure N).real (Iic R) =
      ∫ α in levelRegion N (min R (R1inf N)),bDensity N α := by
  have hNp := Ninf_pos.trans_le hN
  have hNmaj := Ninf_major hN
  have hm : MeasurableSet ((rLevel N) ⁻¹' Iic R) :=
    (rLevel_measurable N) measurableSet_Iic
  unfold intermediateMeasure Measure.real
  rw [Measure.map_apply (rLevel_measurable N) measurableSet_Iic,withDensity_apply _ hm,
    Measure.restrict_restrict hm]
  have he : (rLevel N ⁻¹' Iic R) ∩ levelRegion N (R1inf N) =
      levelRegion N (min R (R1inf N)) := by
    ext α; simp only [mem_inter_iff,mem_preimage,mem_Iic,levelRegion,mem_setOf_eq,le_min_iff]
    tauto
  rw [he,integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (bDensity_nonneg hNp))
    (bDensity_cont hNmaj).aestronglyMeasurable]

theorem intermediateMeasure_cumulative (major : A17.R12Major) (hnp : A22.NonprimeCumulative) (sieve : SieveInput)
    {N R : ℝ} (hN : Ninf≤N) (hR : 300000≤R) :
    (intermediateMeasure N).real (Iic R)≤cumulativeBound R := by
  rw [intermediateMeasure_apply hN]
  have hmin : 300000≤min R (R1inf N) := le_min hR (R1inf_min hN)
  exact (bDensity_cumulative major hnp sieve hN hmin (min_le_right _ _)).trans
    (cumulativeBound_mono hmin (min_le_left _ _))

#print axioms bProduct_le_density
#print axioms intermediateMeasure_cumulative
lemma intermediateMeasure_finite {N : ℝ} (hN : Ninf≤N) :
    IsFiniteMeasure (intermediateMeasure N) := by
  have hNp := Ninf_pos.trans_le hN
  have hi := (bDensity_integrable (Ninf_major hN)).mono_set
    (show levelRegion N (R1inf N)⊆minor N from inter_subset_left)
  have hfin := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (bDensity_nonneg hNp))).mp hi.hasFiniteIntegral
  unfold intermediateMeasure
  letI := isFiniteMeasure_withDensity hfin.ne
  exact Measure.isFiniteMeasure_map _ _

lemma intermediateMeasure_below (N : ℝ) :
    intermediateMeasure N (Iio 300000)=0 := by
  unfold intermediateMeasure
  rw [Measure.map_apply (rLevel_measurable N) measurableSet_Iio]
  have he : rLevel N ⁻¹' Iio 300000=∅ := by
    ext α; simp only [mem_preimage,mem_Iio,mem_empty_iff_false,iff_false]
    exact not_lt_of_ge (rLevel_min N α)
  rw [he,measure_empty]

lemma intermediateMeasure_integral {N : ℝ} (hN : Ninf≤N) {F : ℝ→ℝ} (hF : Measurable F) :
    (∫ r, F r ∂intermediateMeasure N) =
      ∫ α in levelRegion N (R1inf N),bDensity N α*F (rLevel N α) := by
  have hNp := Ninf_pos.trans_le hN
  have hNmaj := Ninf_major hN
  unfold intermediateMeasure
  rw [integral_map (rLevel_measurable N).aemeasurable hF.aestronglyMeasurable]
  have he : (fun α=>ENNReal.ofReal (bDensity N α)) =
      (fun α=>(Real.toNNReal (bDensity N α):ENNReal)) := rfl
  rw [he,integral_withDensity_eq_integral_smul ((bDensity_cont hNmaj).measurable.real_toNNReal)]
  apply integral_congr_ae
  filter_upwards with α
  simp [NNReal.smul_def,Real.coe_toNNReal _ (bDensity_nonneg hNp α)]

#print axioms intermediateMeasure_finite
#print axioms intermediateMeasure_below
#print axioms intermediateMeasure_integral
end Kourovka.Analytic
