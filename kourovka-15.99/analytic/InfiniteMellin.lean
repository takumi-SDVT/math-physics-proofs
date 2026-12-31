import InfiniteEnvelopeIntegral

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MeasureTheory MinorEnvelope ReducedDenominator Kourovka.Analytic
set_option maxHeartbeats 1000000

lemma inf_envelope_weight_eq (X r : ℝ) :
    (fun v => infPointEnvelope X r v*rho v) =
    fun v => largePoint r v*rho v+(Ioc (0:ℝ) Vinf).indicator (smallPoint r) v*rho v+
      (Ioc (0:ℝ) (tinyV r)).indicator (fun _=>G31.TRIV) v*rho v+
      (Ioc (0:ℝ) (tinyX X)).indicator (fun _=>G31.TRIV) v*rho v := by
  funext v; unfold infPointEnvelope; ring

lemma tiny_weight_integrable (V : ℝ) :
    IntegrableOn (fun v=>(Ioc (0:ℝ) V).indicator (fun _=>G31.TRIV) v*rho v) (Ioi 0) :=
  indicator_weight_integrable (rho_integrable.integrableOn.const_mul _)

lemma inf_envelope_integrable (X r : ℝ) :
    IntegrableOn (fun v=>infPointEnvelope X r v*rho v) (Ioi 0) := by
  rw [inf_envelope_weight_eq]
  exact (((large_point_integrable r).add
    (indicator_weight_integrable (small_point_integrableOn r))).add
    (tiny_weight_integrable (tinyV r))).add (tiny_weight_integrable (tinyX X))

theorem inf_envelope_integral {N X r : ℝ} (hN : Ninf≤N) (hX : cS*N≤X)
    (hr : 300000≤r) (hr1 : r≤R1inf N) :
    (∫ v in Ioi (0:ℝ),infPointEnvelope X r v*rho v)≤epsInf r-1e-12/r := by
  rw [inf_envelope_weight_eq]
  have h1 := large_point_integrable r
  have h2 := indicator_weight_integrable (small_point_integrableOn r)
  have h3 := tiny_weight_integrable (tinyV r)
  have h4 := tiny_weight_integrable (tinyX X)
  have hsum := integral_add ((h1.add h2).add h3) h4
  have hsum' := integral_add (h1.add h2) h3
  simp only [Pi.add_apply] at hsum hsum'
  rw [hsum,hsum',integral_add h1 h2,indicator_weight_integral]
  unfold epsInf
  linarith only [large_point_integral hr,small_point_integral hr,tiny_sum_integral hN hX hr hr1]

/-- Real shifted s-row, before progression projection. -/
theorem actual_inf_mellin (ψ : PsiInput) (pp : PointwiseInput) (tz : TotientInput)
    {N α r : ℝ} (hN : Ninf≤N) (hr : 300000≤r) (hr1 : r≤R1inf N)
    (hlev : r≤rLevel N α) (i b : Fin 3)
    (hout : outsideTool1 (shiftedPhase α i b) (r12X N (sRow i))) :
    ‖A18.S 1 A18.s (r12X N (sRow i)) (shiftedPhase α i b) /
      (L1*r12X N (sRow i):ℝ)‖≤epsInf r-1e-12/r := by
  let X := r12X N (sRow i)
  let θ := shiftedPhase α i b
  have hNp := Ninf_pos.trans_le hN
  have hXmin := small_row_scale hNp i
  change cS*N≤X at hXmin
  have hXp : 0<X := (by unfold cS; positivity : 0<cS*N).trans_le hXmin
  refine (normalized_mellin_le hXp θ).trans ((integral_mono_ae
    (intFun_integrable ψ hXp θ) (inf_envelope_integrable X r) ?_).trans
    (inf_envelope_integral hN hXmin hr hr1))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact mul_le_mul_of_nonneg_right (actual_inf_point ψ pp tz hN hr hr1 hlev hv i b hout) (rho_nonneg v)

#print axioms inf_envelope_integral
#print axioms actual_inf_mellin
end Kourovka.Analytic.Tool2
