import InfiniteMinorJoin
import R12FiniteComplete

noncomputable section
namespace Kourovka.Analytic
open Real MeasureTheory Set Tool2 ReducedDenominator
set_option maxHeartbeats 1000000

lemma Ninf_le_r12N {k : ℕ} (hk : 2*10^35≤k) : Ninf≤(r12N k:ℝ) := by
  have he : Ninf=(r12N (2*10^35):ℝ) := by norm_num [Ninf,r12N]
  rw [he]
  exact_mod_cast (show r12N (2*10^35)≤r12N k from by unfold r12N; omega)

/-- Entire actual mathematical range, including the overlap of the finite
and infinite minor estimates. The only remaining scalar obligation is the
numerical bound on the layer-cake integral for the actual pushforward. -/
theorem analytic_of_infinite_layer (major : A17.R12Major) (hnp : A22.NonprimeCumulative)
    (ψ : PsiInput) (pp : PointwiseInput) (tz : TotientInput)
    {B : ℝ} (hB : 0≤B) (hFloor : 0.032≤epsInf 300000)
    (hNumeric : 213.221*(B+EInf Rinf0*(log Ninf+0.4))<0.976)
    (hLayer : ∀ N : ℕ, Ninf≤(N:ℝ) → (∫ r,EInf r ∂intermediateMeasure N)≤B) :
    Kourovka1599.AnalyticStatement := by
  apply analytic_of_minor major hnp
  intro k hk
  by_cases hfin : k≤3*10^35
  · exact (finite_actual_minor_closed major ψ pp hk hfin).trans (by norm_num)
  · have hn := Ninf_le_r12N (show 2*10^35≤k by omega)
    exact (infinite_minor_of_layer major ψ pp tz hFloor hn hB (hLayer _ hn)).trans_lt hNumeric

#print axioms analytic_of_infinite_layer
end Kourovka.Analytic
