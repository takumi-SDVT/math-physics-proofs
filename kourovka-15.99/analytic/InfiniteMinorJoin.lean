import InfiniteMinorMass

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory ReducedDenominator Tool2
set_option maxHeartbeats 1000000

lemma level_far_union (N : ℝ) : levelRegion N (R1inf N) ∪ farRegion N=minor N := by
  ext α; simp only [mem_union,levelRegion,farRegion,mem_inter_iff,mem_setOf_eq]
  constructor
  · tauto
  · intro h
    rcases le_or_gt (rLevel N α) (R1inf N) with hh|hh
    · exact Or.inl ⟨h,hh⟩
    · exact Or.inr ⟨h,hh⟩
lemma level_far_disjoint (N : ℝ) : Disjoint (levelRegion N (R1inf N)) (farRegion N) := by
  rw [Set.disjoint_left]
  intro α h1 h2
  exact (not_lt_of_ge (show rLevel N α≤R1inf N from h1.2)) (show R1inf N<rLevel N α from h2.2)

lemma bScaleProduct_normalize {N : ℝ} (hN : 0<N) :
    N*bScaleProduct N/mainLower=minorK := by
  have hb : 0<A17.B2 := by linarith [B2_lower]
  have hL : 0<L1^2*N := mul_pos (sq_pos_of_pos L1_pos) hN
  have hs2 : minorL2Scale N 2 = 38*(A17.B2/(L1^2*N)) := by norm_num [minorL2Scale,r12bCoeffs]; ring
  have hs3 : minorL2Scale N 3 = 136*(A17.B2/(L1^2*N)) := by norm_num [minorL2Scale,r12bCoeffs]; ring
  have hsc : 0≤A17.B2/(L1^2*N) := div_nonneg hb.le hL.le
  unfold bScaleProduct minorK
  rw [hs2,hs3,show 38*(A17.B2/(L1^2*N))*(136*(A17.B2/(L1^2*N)))=
      (38*136)*(A17.B2/(L1^2*N))^2 by ring,
    sqrt_mul (by norm_num),sqrt_sq hsc]
  field_simp [hN.ne',L1_pos.ne',mainLower_pos.ne']

/-- Actual infinite minor ratio, reduced to the scalar layer-cake bound.
The finite measure is the exact b-row AM-GM pushforward, not a free input. -/
theorem infinite_minor_of_layer (major : A17.R12Major) (ψ : PsiInput) (pp : PointwiseInput)
    (tz : TotientInput) (hFloor : 0.032≤epsInf 300000) {N : ℕ} (hN : Ninf≤(N:ℝ))
    {B : ℝ} (hB : 0≤B) (hLayer : (∫ r,EInf r ∂intermediateMeasure N)≤B) :
    (N:ℝ)*‖∫ α in minor N,r12Circle N α‖/mainLower ≤
      213.221*(B+EInf Rinf0*(log Ninf+0.4)) := by
  have hNp := Ninf_pos.trans_le hN
  have hNmaj := Ninf_major hN
  have hcont : IntegrableOn (fun α=>‖r12Circle N α‖) (minor N) :=
    ((r12Circle_cont hNmaj).norm.integrableOn_Icc).mono_set diff_subset
  have hI : IntegrableOn (fun α=>‖r12Circle N α‖) (levelRegion N (R1inf N)) :=
    hcont.mono_set inter_subset_left
  have hF : IntegrableOn (fun α=>‖r12Circle N α‖) (farRegion N) :=
    hcont.mono_set inter_subset_left
  have hsplit := setIntegral_union (level_far_disjoint N) (farRegion_measurable N) hI hF
  rw [level_far_union] at hsplit
  have hmid := intermediate_actual_bound major ψ pp tz hFloor hN
  have hfar := far_actual_bound major ψ pp tz hFloor hN
  have hmid' := hmid.trans (mul_le_mul_of_nonneg_left hLayer (bScaleProduct_nonneg N))
  have htot : (∫ α in minor N,‖r12Circle N α‖)≤
      bScaleProduct N*(B+EInf Rinf0*(log Ninf+0.4)) := by
    rw [hsplit]; linarith only [hmid',hfar]
  have hnorm := (norm_integral_le_integral_norm _).trans htot
  have hz : 0≤B+EInf Rinf0*(log Ninf+0.4) := by
    have he : 0≤EInf Rinf0 := EInf_nonneg (R1inf_min (N:=Ninf) le_rfl)
    have hl := log_Ninf_ge
    exact add_nonneg hB (mul_nonneg he (by linarith))
  calc
    _ ≤ (N:ℝ)*(bScaleProduct N*(B+EInf Rinf0*(log Ninf+0.4)))/mainLower :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hNp.le) mainLower_pos.le
    _ = minorK*(B+EInf Rinf0*(log Ninf+0.4)) := by
      rw [←bScaleProduct_normalize hNp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right minorK_lt.le hz

#print axioms infinite_minor_of_layer
end Kourovka.Analytic
