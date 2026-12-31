import InfiniteFloor
import Kourovka.R12b.G43CumulativeIntegral

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory Tool2
set_option maxHeartbeats 1000000

def infMesh (i : ℕ) : ℝ := 300000*(102/100:ℝ)^i

def infLayerBudget : ℝ := EInf 300000*cumulativeBound 300000 +
    (∑ i ∈ Finset.range 1000, EInf (infMesh i)*(cumulativeBound (infMesh (i+1))-cumulativeBound (infMesh i))) +
    EInf (infMesh 1000)*kappa/(3/5:ℝ)

lemma infMesh_zero : infMesh 0=300000 := by norm_num [infMesh]

lemma infMesh_ge (i : ℕ) : 300000≤ infMesh i := by
  unfold infMesh
  have h : (1:ℝ)≤(102/100:ℝ)^i := one_le_pow₀ (by norm_num)
  linarith

lemma infMesh_strict (i : ℕ) : infMesh i< infMesh (i+1) := by
  unfold infMesh
  rw [pow_succ]
  have hp : 0<(102/100:ℝ)^i := by positivity
  nlinarith

lemma infMesh_end : Rinf0≤ infMesh 1000 := by
  refine Rinf0_upper.trans ?_
  have h100 : (7:ℝ)≤(102/100:ℝ)^100 := by norm_num
  have h1000 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7) h100 10
  rw [←pow_mul] at h1000
  norm_num only [Nat.reduceMul] at h1000
  unfold infMesh
  norm_num at h1000 ⊢
  linarith

lemma kappa_nonneg : 0≤kappa := by
  unfold kappa sieveRatio
  have h1 : 0≤log XinfMin := log_nonneg (by linarith [XinfMin_large])
  have h2 : 0≤log (XinfMin/15) := log_nonneg (by linarith [XinfMin_large])
  positivity

lemma cumulativeBound_nonneg {r : ℝ} (hr : 300000≤r) : 0≤cumulativeBound r := by
  unfold cumulativeBound
  exact mul_nonneg kappa_nonneg (by have h := log_nonneg (show 1≤410*r by linarith); linarith)

lemma infLayerBudget_nonneg : 0≤ infLayerBudget := by
  unfold infLayerBudget
  refine add_nonneg (add_nonneg (mul_nonneg (EInf_nonneg le_rfl) (cumulativeBound_nonneg le_rfl)) ?_) ?_
  · apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (EInf_nonneg (infMesh_ge i))
      (sub_nonneg.mpr (cumulativeBound_mono (infMesh_ge i) (infMesh_strict i).le))
  · exact div_nonneg (mul_nonneg (EInf_nonneg (infMesh_ge 1000)) kappa_nonneg) (by norm_num)

theorem actual_intermediate_layer (major : A17.R12Major) (hnp : A22.NonprimeCumulative)
    (sieve : SieveInput) {N : ℝ} (hN : Ninf≤N) :
    (∫ r,EInf r ∂intermediateMeasure N)≤ infLayerBudget := by
  letI := intermediateMeasure_finite hN
  have hR : 300000≤Rinf0 := R1inf_min (N:=Ninf) le_rfl
  have ht : ∀ ⦃s x : ℝ⦄, Rinf0≤s → s≤x → EInf x≤EInf s*(s/x)^((3:ℝ)/5) := by
    intro s x hs hx
    convert EInf_decay (hR.trans hs) hs hx using 1 <;> norm_num
  have hcum : ∀ s : ℝ, 300000≤s → (intermediateMeasure N).real (Iic s)≤Kourovka.R12b.G43.cumulativeL kappa s := by
    intro s hs
    exact intermediateMeasure_cumulative major hnp sieve hN hs
  exact (Kourovka.R12b.G43.g43_weighted_integral_bound_r12b
    (μ:=intermediateMeasure N) (R0:=Rinf0) (κ:=kappa) kappa_nonneg
    (intermediateMeasure_below N) hcum EInf_measurable (fun _ hx=>EInf_nonneg hx)
    EInf_antitone ht (m:=1000) (r:=infMesh) infMesh_zero
    (fun i _=>infMesh_strict i) infMesh_end).2

/-- The exact original R12b theorem is now reduced solely to the scalar
numerical certificate and upstream inputs. -/
theorem analytic_of_numeric (major : A17.R12Major) (hnp : A22.NonprimeCumulative)
    (ψ : PsiInput) (pp : PointwiseInput) (tz : TotientInput) (sieve : SieveInput)
    (hNumeric : 213.221*(infLayerBudget+EInf Rinf0*(log Ninf+0.4))<0.976) :
    Kourovka1599.AnalyticStatement :=
  analytic_of_infinite_layer major hnp ψ pp tz infLayerBudget_nonneg epsInf_floor hNumeric
    (fun _ hN=>actual_intermediate_layer major hnp sieve hN)

#print axioms infMesh_end
#print axioms actual_intermediate_layer
#print axioms analytic_of_numeric
end Kourovka.Analytic
