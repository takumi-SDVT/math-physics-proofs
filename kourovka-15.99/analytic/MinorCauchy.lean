import ActualMinorL2Join

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set Real
set_option maxHeartbeats 1000000

lemma continuous_minor_memLp (N : ℝ) {f : ℝ→ℝ} (hf : Continuous f) (p : ENNReal) :
    MemLp f p (volume.restrict (minor N)) := by
  have hc : IsCompact (periodWindow N) := isCompact_Icc
  have hfin : volume (minor N)<⊤ := (measure_mono (show minor N⊆periodWindow N from diff_subset)).trans_lt hc.measure_lt_top
  letI : IsFiniteMeasure (volume.restrict (minor N)) := isFiniteMeasure_restrict.mpr hfin.ne
  obtain ⟨C,hC⟩ := (hc.image hf.norm).bddAbove
  have hm : MeasurableSet (minor N) := measurableSet_Icc.diff (major_measurable N)
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hm] with α hα
  exact hC ⟨α,hα.1,rfl⟩

lemma minor_cauchy (N : ℝ) {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x,0≤f x) (hg0 : ∀ x,0≤g x) :
    (∫ α in minor N,f α*g α)≤
      √(∫ α in minor N,(f α)^2)*√(∫ α in minor N,(g α)^2) := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume.restrict (minor N))
      Real.HolderConjugate.two_two (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
      (continuous_minor_memLp N hf (ENNReal.ofReal 2))
      (continuous_minor_memLp N hg (ENNReal.ofReal 2))
  simpa only [Real.sqrt_eq_rpow,←Real.rpow_natCast,Nat.cast_ofNat] using hh

theorem actual_minor_cauchy (major : A17.R12Major) {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ))
    {E0 E1 E4 : ℝ} (h0 : 0≤E0) (h1 : 0≤E1) (h4 : 0≤E4)
    (he0 : ∀ᵐ α ∂volume.restrict (minor N), ‖r12S N 0 α‖≤E0)
    (he1 : ∀ᵐ α ∂volume.restrict (minor N), ‖r12S N 1 α‖≤E1)
    (he4 : ∀ᵐ α ∂volume.restrict (minor N), ‖r12S N 4 α‖≤E4) :
    ‖∫ α in minor N,r12Circle N α‖ ≤ E0*E1*E4 *
      (√(minorL2Scale N 2*(log (r12X N 2)+0.4-minorDelta 2)) *
       √(minorL2Scale N 3*(log (r12X N 3)+0.4-minorDelta 3))) := by
  let f := fun α : ℝ => ‖r12S N 2 α‖
  let g := fun α : ℝ => ‖r12S N 3 α‖
  have hf : Continuous f := (r12S_cont hN 2).norm
  have hg : Continuous g := (r12S_cont hN 3).norm
  have hf0 (α : ℝ) : 0≤f α := norm_nonneg _
  have hg0 (α : ℝ) : 0≤g α := norm_nonneg _
  have H := minor_cauchy N hf hg hf0 hg0
  have hL2 := actual_minor_l2 major hN 2 (Or.inl rfl)
  have hL3 := actual_minor_l2 major hN 3 (Or.inr rfl)
  have hp : 0≤E0*E1*E4 := by positivity
  have hI : IntegrableOn (fun α => ‖r12Circle N α‖) (minor N) :=
    (r12Circle_cont hN).norm.integrableOn_Icc.mono_set diff_subset
  have hJ : IntegrableOn (fun α => E0*E1*E4*(f α*g α)) (minor N) :=
    ((hf.mul hg).const_mul (E0*E1*E4)).integrableOn_Icc.mono_set diff_subset
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ α in minor N,E0*E1*E4*(f α*g α) := by
      apply integral_mono_ae hI hJ
      filter_upwards [he0,he1,he4] with α hα0 hα1 hα4
      unfold r12Circle
      rw [norm_mul,A17Local.norm_e,one_mul,norm_prod,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
      change ‖r12S N 0 α‖*(‖r12S N 1 α‖*(f α*(g α*‖r12S N 4 α‖)))≤_
      calc
        _ ≤ E0*(E1*(f α*(g α*E4))) := by gcongr
        _ = _ := by ring
    _ = E0*E1*E4*(∫ α in minor N,f α*g α) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (H.trans (mul_le_mul (sqrt_le_sqrt hL2) (sqrt_le_sqrt hL3) (sqrt_nonneg _) (sqrt_nonneg _))) hp

#print axioms minor_cauchy
#print axioms actual_minor_cauchy
end Kourovka.Analytic
