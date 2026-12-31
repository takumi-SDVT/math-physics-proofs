import InfiniteDensity

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory ReducedDenominator Tool2 MinorEnvelope
set_option maxHeartbeats 1000000

def farRegion (N : ℝ) : Set ℝ := minor N ∩ {α | R1inf N<rLevel N α}
lemma farRegion_measurable (N : ℝ) : MeasurableSet (farRegion N) := by
  exact (measurableSet_Icc.diff (major_measurable N)).inter
    (measurableSet_lt measurable_const (rLevel_measurable N))
lemma EInf_measurable : Measurable EInf := by
  unfold EInf epsInf maxAInf maxBInf ACapInf capInf capCore A B Ru Z
  fun_prop
lemma EInf_nonneg {r : ℝ} (hr : 300000≤r) : 0≤EInf r := by unfold EInf; exact pow_nonneg (epsInf_nonneg hr) _
lemma bScaleProduct_nonneg (N : ℝ) : 0≤bScaleProduct N := sqrt_nonneg _
lemma bDensity_weight_integrable {N : ℝ} (hN : Ninf≤N) {s : Set ℝ} (hs : s⊆minor N) :
    IntegrableOn (fun α=>bDensity N α*EInf (rLevel N α)) s := by
  have hp := Ninf_pos.trans_le hN
  have hNmaj := Ninf_major hN
  have hi := ((bDensity_integrable hNmaj).mono_set hs).mul_const (EInf 300000)
  refine Integrable.mono' hi (((bDensity_cont hNmaj).measurable.mul
    (EInf_measurable.comp (rLevel_measurable N))).aestronglyMeasurable) ?_
  filter_upwards with α
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bDensity_nonneg hp α) (EInf_nonneg (rLevel_min N α)))]
  exact mul_le_mul_of_nonneg_left (EInf_antitone (by simp : (300000:ℝ)∈Ici 300000) (rLevel_min N α) (rLevel_min N α)) (bDensity_nonneg hp α)

lemma circle_density_bound (major : A17.R12Major) (ψ : PsiInput) (pp : PointwiseInput) (tz : TotientInput)
    (hFloor : 0.032≤epsInf 300000) {N : ℕ} {α r : ℝ} (hN : Ninf≤(N:ℝ))
    (hr : 300000≤r) (hr1 : r≤R1inf N) (hlev : r≤rLevel N α)
    (ha : OutsideMajor N α ∧ 0≤α) :
    ‖r12Circle N α‖≤bScaleProduct N*(bDensity N α*EInf r) := by
  have h0 := infinite_actual_row major ψ pp tz hFloor hN hr hr1 hlev ha 0
  have h1 := infinite_actual_row major ψ pp tz hFloor hN hr hr1 hlev ha 1
  have h4 := infinite_actual_row major ψ pp tz hFloor hN hr hr1 hlev ha 2
  change ‖r12S N 0 α‖≤epsInf r at h0
  change ‖r12S N 1 α‖≤epsInf r at h1
  change ‖r12S N 4 α‖≤epsInf r at h4
  have hE := epsInf_nonneg hr
  have hD := bDensity_nonneg (Ninf_pos.trans_le hN) α
  unfold r12Circle
  rw [norm_mul,A17Local.norm_e,one_mul,norm_prod,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
  change ‖r12S N 0 α‖*(‖r12S N 1 α‖*(‖r12S N 2 α‖*(‖r12S N 3 α‖*‖r12S N 4 α‖)))≤_
  calc
    _ ≤ epsInf r*(epsInf r*(‖r12S N 2 α‖*(‖r12S N 3 α‖*epsInf r))) := by gcongr
    _ = EInf r*(‖r12S N 2 α‖*‖r12S N 3 α‖) := by unfold EInf; ring
    _ ≤ EInf r*(bScaleProduct N*bDensity N α) :=
      mul_le_mul_of_nonneg_left (bProduct_le_density (Ninf_pos.trans_le hN) α) (EInf_nonneg hr)
    _ = _ := by ring

theorem intermediate_actual_bound (major : A17.R12Major) (ψ : PsiInput) (pp : PointwiseInput)
    (tz : TotientInput) (hFloor : 0.032≤epsInf 300000) {N : ℕ} (hN : Ninf≤(N:ℝ)) :
    (∫ α in levelRegion N (R1inf N),‖r12Circle N α‖)≤
      bScaleProduct N*(∫ r,EInf r ∂intermediateMeasure N) := by
  have hNmaj := Ninf_major hN
  have hN14 : (10^14:ℝ)≤(N:ℝ) := (by norm_num [MajorRaw.Nmin] : 10^14≤MajorRaw.Nmin).trans hNmaj
  let s := levelRegion N (R1inf N)
  have hs : s⊆minor N := inter_subset_left
  have hI : IntegrableOn (fun α=>‖r12Circle N α‖) s :=
    ((r12Circle_cont hNmaj).norm.integrableOn_Icc).mono_set (hs.trans diff_subset)
  have hJ := (bDensity_weight_integrable hN hs).const_mul (bScaleProduct N)
  rw [intermediateMeasure_integral hN EInf_measurable,←integral_const_mul]
  apply integral_mono_ae hI hJ
  have ha := (minor_ae_outside_nonneg hN14).filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  filter_upwards [ha,ae_restrict_mem (levelRegion_measurable N (R1inf N))] with α ha hsα
  exact circle_density_bound major ψ pp tz hFloor hN (rLevel_min N α) hsα.2 le_rfl ha

lemma far_uniform {N : ℝ} (hN : Ninf≤N) :
    EInf (R1inf N)*(log N+0.4)≤EInf Rinf0*(log Ninf+0.4) := by
  have hNp := Ninf_pos.trans_le hN
  have hL : 83≤log N := log_Ninf_ge.trans (log_le_log Ninf_pos hN)
  have hR := R1inf_mono hN
  have h0 : 300000≤Rinf0 := R1inf_min le_rfl
  have hE := EInf_decay h0 le_rfl hR
  have h0E := EInf_nonneg h0
  have hmul := mul_le_mul_of_nonneg_right hE (by linarith : 0≤log N+0.4)
  have hmono := far_log_factor_antitone log_Ninf_ge hL (log_le_log Ninf_pos hN)
  have hpow : (Rinf0/R1inf N)^(0.6:ℝ) =
      (log Ninf)^(2.1:ℝ)*(log N)^(-2.1:ℝ) := by
    unfold Rinf0 R1inf
    rw [div_rpow (rpow_nonneg (by linarith [log_Ninf_ge]) _) (rpow_nonneg (by linarith) _),←rpow_mul (by linarith [log_Ninf_ge] : 0≤log Ninf),
      ←rpow_mul (by linarith : 0≤log N),show (3.5:ℝ)*0.6=2.1 by norm_num,
      rpow_neg (by linarith : 0≤log N)]
    rw [div_eq_mul_inv]
  rw [hpow] at hmul
  change (log N)^(-2.1:ℝ)*(log N+0.4)≤(log Ninf)^(-2.1:ℝ)*(log Ninf+0.4) at hmono
  have hpow0 : 0≤(log Ninf)^(2.1:ℝ) := rpow_nonneg (by linarith [log_Ninf_ge]) _
  have hm := mul_le_mul_of_nonneg_left hmono (mul_nonneg h0E hpow0)
  have he : (log Ninf)^(2.1:ℝ)*(log Ninf)^(-2.1:ℝ)=1 := by
    rw [←rpow_add (by linarith [log_Ninf_ge] : 0<log Ninf)]; norm_num
  calc
    _ ≤ EInf Rinf0*((log Ninf)^(2.1:ℝ)*(log N)^(-2.1:ℝ))*(log N+0.4) := hmul
    _ ≤ _ := by nlinarith only [hm,he,show EInf Rinf0*((log Ninf)^(2.1:ℝ)*(log Ninf)^(-2.1:ℝ))*(log Ninf+0.4)=EInf Rinf0*(log Ninf+0.4) by rw [he,mul_one]]

lemma bDensity_total_bound (major : A17.R12Major) {N : ℕ} (hN : Ninf≤(N:ℝ)) :
    (∫ α in minor N,bDensity N α)≤log (N:ℝ)+0.4 := by
  have hNmaj := Ninf_major hN
  have hNp := Ninf_pos.trans_le hN
  rw [bDensity_integral hNmaj (s:=minor N) Subset.rfl]
  have hh (i : Fin 5) (hi : i=2 ∨ i=3) :
      (∫ α in minor N,‖r12S N i α‖^2)/minorL2Scale N i≤log (N:ℝ)+0.4 := by
    have h := actual_minor_l2 major hNmaj i hi
    have h' := (div_le_iff₀ (bScale_pos hNp i)).2 (show
      (∫ α in minor N,‖r12S N i α‖^2)≤
        (log (r12X N i)+0.4-minorDelta i)*minorL2Scale N i from by rwa [mul_comm])
    have hx : 0<r12X N i := (by norm_num : (0:ℝ)<7e20).trans_le (r12X_lower hNmaj i)
    have hxle : r12X N i≤N := by
      rcases hi with h|h <;> subst i <;> norm_num [r12X,r12Weights,r12bCoeffs] <;> linarith
    have hd : 0≤minorDelta i := by rcases hi with h|h <;> subst i <;> norm_num [minorDelta]
    linarith [log_le_log hx hxle]
  linarith only [hh 2 (Or.inl rfl),hh 3 (Or.inr rfl)]

theorem far_actual_bound (major : A17.R12Major) (ψ : PsiInput) (pp : PointwiseInput)
    (tz : TotientInput) (hFloor : 0.032≤epsInf 300000) {N : ℕ} (hN : Ninf≤(N:ℝ)) :
    (∫ α in farRegion N,‖r12Circle N α‖)≤
      bScaleProduct N*(EInf Rinf0*(log Ninf+0.4)) := by
  have hNmaj := Ninf_major hN
  have hN14 : (10^14:ℝ)≤(N:ℝ) := (by norm_num [MajorRaw.Nmin] : 10^14≤MajorRaw.Nmin).trans hNmaj
  have hNp := Ninf_pos.trans_le hN
  let s := farRegion N
  have hs : s⊆minor N := inter_subset_left
  have hI : IntegrableOn (fun α=>‖r12Circle N α‖) s :=
    ((r12Circle_cont hNmaj).norm.integrableOn_Icc).mono_set (hs.trans diff_subset)
  have hJ := (((bDensity_integrable hNmaj).mono_set hs).mul_const (EInf (R1inf N))).const_mul (bScaleProduct N)
  have hbound : (∫ α in s,‖r12Circle N α‖)≤
      ∫ α in s,bScaleProduct N*(bDensity N α*EInf (R1inf N)) := by
    apply integral_mono_ae hI hJ
    have ha := (minor_ae_outside_nonneg hN14).filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
    filter_upwards [ha,ae_restrict_mem (farRegion_measurable N)] with α ha hsα
    exact circle_density_bound major ψ pp tz hFloor hN (R1inf_min hN) le_rfl hsα.2.le ha
  have hmeasure := setIntegral_mono_set (bDensity_integrable hNmaj)
    (Filter.Eventually.of_forall (bDensity_nonneg hNp)) (show s≤ᵐ[volume] minor N from Filter.Eventually.of_forall hs)
  have hE := EInf_nonneg (R1inf_min hN)
  calc
    _ ≤ bScaleProduct N*((∫ α in s,bDensity N α)*EInf (R1inf N)) := by
      rwa [integral_const_mul,integral_mul_const] at hbound
    _ ≤ bScaleProduct N*((log (N:ℝ)+0.4)*EInf (R1inf N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hmeasure.trans (bDensity_total_bound major hN)) hE) (bScaleProduct_nonneg N)
    _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (bScaleProduct_nonneg N); rw [mul_comm]; exact far_uniform hN

#print axioms far_actual_bound
#print axioms intermediate_actual_bound
#print axioms far_uniform
end Kourovka.Analytic
