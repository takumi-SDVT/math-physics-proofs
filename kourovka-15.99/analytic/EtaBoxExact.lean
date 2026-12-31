import MellinGrid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Kourovka.Analytic
open Real MeasureTheory Set A18

def eta2Local (t : ℝ) : ℝ :=
  if 0<t then 4*max (log 2-|log (2*t)|) 0 else 0

lemma eta_interval (t : ℝ) (ht : t∈A18.I) :
    A18.eta t = ∫ u in Icc (max (1/2:ℝ) t) (min 1 (2*t)),4/u := by
  rw [A18.eta_eq]
  let B := Icc (max (1/2:ℝ) t) (min 1 (2*t))
  have hB : B⊆A18.J := by
    intro u hu
    exact ⟨(le_max_left _ _).trans hu.1,hu.2.trans (min_le_left _ _)⟩
  have hmeas : MeasurableSet B := measurableSet_Icc
  calc
    _ = ∫ u in A18.J, B.indicator (fun u=>4/u) u := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      have up : 0<u := by linarith [hu.1]
      have he : t/u∈A18.J ↔ u∈B := by
        constructor
        · intro h
          refine ⟨max_le hu.1 ?_,le_min hu.2 ?_⟩
          · linarith [(div_le_iff₀ up).mp h.2]
          · linarith [(le_div_iff₀ up).mp h.1]
        · intro h
          exact ⟨(le_div_iff₀ up).mpr (by linarith [h.2.trans (min_le_right _ _)]),
            (div_le_iff₀ up).mpr (by linarith [(le_max_right _ _).trans h.1])⟩
      change 2/u*A18.box (t/u)=B.indicator (fun u=>4/u) u
      by_cases h : u∈B
      · rw [A18.box,indicator_of_mem (he.mpr h),indicator_of_mem h]
        ring
      · rw [A18.box,indicator_of_notMem (fun hh=>h (he.mp hh)),indicator_of_notMem h]
        ring
    _ = ∫ u in B,4/u := by
      rw [integral_indicator hmeas,Measure.restrict_restrict hmeas,inter_eq_left.mpr hB]

lemma eta_left {t : ℝ} (ht1 : 1/4≤t) (ht2 : t≤1/2) :
    A18.eta t=4*log (4*t) := by
  rw [eta_interval t ⟨ht1,by linarith⟩,max_eq_left ht2,min_eq_right (by linarith)]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : (1/2:ℝ)≤2*t)]
  simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul]
  rw [integral_inv_of_pos (by norm_num) (by linarith)]
  rw [show 2*t/(1*(2:ℝ)⁻¹)=4*t by ring]

lemma eta_right {t : ℝ} (ht1 : 1/2≤t) (ht2 : t≤1) :
    A18.eta t= -4*log t := by
  rw [eta_interval t ⟨by linarith,ht2⟩,max_eq_right ht1,min_eq_left (by linarith)]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht2]
  simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul]
  rw [integral_inv_of_pos (by linarith) (by norm_num),one_div,log_inv]
  ring

theorem eta_box_exact : A18.eta=eta2Local := by
  funext t
  by_cases h : t∈A18.I
  · have hp : 0<t := A18.ip h
    unfold eta2Local
    rw [if_pos hp]
    rcases le_or_gt t (1/2) with hl|hr
    · rw [eta_left h.1 hl,abs_of_nonpos (log_nonpos (by positivity) (by linarith))]
      have ht : 0≤log (4*t) := log_nonneg (by linarith [h.1])
      have he : log 2+log (2*t)=log (4*t) := by
        rw [←log_mul (by norm_num : (2:ℝ)≠0) (by positivity : 2*t≠0)]
        congr 1
        ring
      rw [sub_neg_eq_add,he,max_eq_left ht]
    · rw [eta_right hr.le h.2,abs_of_nonneg (log_nonneg (by linarith))]
      have he : log (2*t)=log 2+log t := by rw [log_mul (by norm_num) hp.ne']
      rw [he,show log 2-(log 2+log t)= -log t by ring,max_eq_left (neg_nonneg.mpr (log_nonpos hp.le h.2))]
      ring
  · rw [A18.eta_support h]
    unfold eta2Local
    by_cases hp : 0<t
    · rw [if_pos hp]
      have hout : t<1/4 ∨ 1<t := by
        by_contra! hn
        exact h ⟨hn.1,hn.2⟩
      rcases hout with hl|hr
      · have hlog : log (2*t)≤ -log 2 := by
          have hh := log_le_log (show 0<2*t by positivity) (show 2*t≤1/2 by linarith)
          rwa [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,log_inv] at hh
        have hn : log (2*t)≤0 := by linarith [log_nonneg (show (1:ℝ)≤2 by norm_num)]
        rw [abs_of_nonpos hn,max_eq_right (by linarith)]
        ring
      · have hlog : log 2≤log (2*t) := log_le_log (by norm_num) (by linarith)
        rw [abs_of_nonneg ((log_nonneg (by norm_num : (1:ℝ)≤2)).trans hlog),max_eq_right (by linarith)]
        ring
    · rw [if_neg hp]
#print axioms eta_box_exact
end Kourovka.Analytic
