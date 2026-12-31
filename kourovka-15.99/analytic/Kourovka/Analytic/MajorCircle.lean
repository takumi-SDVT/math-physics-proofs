import Kourovka.Analytic.MajorArcGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set MajorDenominators ReducedDenominator
set_option maxRecDepth 5000
attribute [local irreducible] MajorDenominators.denoms
set_option maxHeartbeats 800000

def arcIndices : Finset (Σ _ : ℕ, ℕ) := denoms.sigma reducedNumerators

def arcCenter (p : Σ _ : ℕ, ℕ) : ℝ := (p.2:ℝ)/p.1

def arc (N : ℝ) (p : Σ _ : ℕ, ℕ) : Set ℝ :=
  Icc (arcCenter p-30/N) (arcCenter p+30/N)

def major (N : ℝ) : Set ℝ := ⋃ p∈arcIndices,arc N p

def periodWindow (N : ℝ) : Set ℝ := Icc (-30/N) (1-30/N)

def minor (N : ℝ) : Set ℝ := periodWindow N \ major N

theorem arcIndex_mem {p : Σ _ : ℕ, ℕ} :
    p∈arcIndices ↔ p.1∈denoms ∧ p.2∈reducedNumerators p.1 := by
  simp only [arcIndices,Finset.mem_sigma]

#print axioms arcIndex_mem

theorem arc_mem_iff (N : ℝ) (p : Σ _ : ℕ, ℕ) (x : ℝ) :
    x ∈ arc N p ↔ |x-arcCenter p|≤30/N := by
  change (arcCenter p-30/N≤x ∧ x≤arcCenter p+30/N) ↔ |x-arcCenter p|≤30/N
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem arc_pairwise {N : ℝ} (hN : 10^14≤N) :
    Set.Pairwise (↑arcIndices : Set (Σ _ : ℕ, ℕ)) (fun p q => Disjoint (arc N p) (arc N q)) := by
  intro p hp q hq hne
  change Disjoint (arc N p) (arc N q)
  rw [Set.disjoint_left]
  intro x hpx hqx
  have hp' := arcIndex_mem.mp hp
  have hq' := arcIndex_mem.mp hq
  have hneq : (p.2,p.1) ≠ (q.2,q.1) := by
    intro h
    apply hne
    obtain ⟨p1,p2⟩ := p
    obtain ⟨q1,q2⟩ := q
    have h1 : p1=q1 := (Prod.mk.inj h).2
    have h2 : p2=q2 := (Prod.mk.inj h).1
    cases h1; cases h2; rfl
  have h := major_arcs_disjoint hp'.1 hq'.1 hp'.2 hq'.2 hneq (x:=x) hN 0
  apply h
  refine ⟨(arc_mem_iff N p x).mp hpx,?_⟩
  simpa [arcCenter] using (arc_mem_iff N q x).mp hqx

#print axioms arc_pairwise

theorem arc_subset_window {N : ℝ} (hN : 10^14≤N) {p : Σ _ : ℕ, ℕ} (hp : p∈arcIndices) :
    arc N p ⊆ periodWindow N := by
  have hp' := arcIndex_mem.mp hp
  have hQ := (mem_denoms.mp hp'.1).1
  have hQreal : 0<(p.1:ℝ) := by exact_mod_cast hQ
  have hQmax : (p.1:ℝ) ≤ 348840 := by exact_mod_cast denoms_bound hp'.1
  have hA := (mem_reducedNumerators.mp hp'.2).1
  have hAplus : (p.2:ℝ)+1 ≤ (p.1:ℝ) := by exact_mod_cast (show p.2+1≤p.1 by omega)
  have hNpos : 0<N := by linarith
  have hcenter : arcCenter p ≤ 1-(1:ℝ)/348840 := by
    unfold arcCenter
    apply (div_le_iff₀ hQreal).2
    nlinarith
  have hsmall : 60/N ≤ (1:ℝ)/348840 := (div_le_iff₀ hNpos).2 (by linarith)
  intro x hx
  rcases hx with ⟨hl,hr⟩
  change (-30:ℝ)/N≤x ∧ x≤1-30/N
  have hsmall' : 30/N+30/N≤(1:ℝ)/348840 := by convert hsmall using 1 <;> ring
  constructor
  · have hc : 0≤arcCenter p := by unfold arcCenter; positivity
    rw [neg_div]
    linarith only [hl,hc]
  · linarith only [hr,hcenter,hsmall']

theorem major_subset_window {N : ℝ} (hN : 10^14≤N) : major N ⊆ periodWindow N := by
  intro x hx
  simp only [major,mem_iUnion] at hx
  obtain ⟨p,hp,hx⟩ := hx
  exact arc_subset_window hN hp hx

theorem major_measurable (N : ℝ) : MeasurableSet (major N) := by
  unfold major
  exact Finset.measurableSet_biUnion _ (fun p _ => measurableSet_Icc)

theorem circle_window_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℝ} (hN : 0<N) (f : ℝ → E) (hf : Function.Periodic f 1) :
    (∫ x in periodWindow N,f x) = ∫ x in Icc (0:ℝ) 1,f x := by
  unfold periodWindow
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by rw [neg_div]; linarith : -30/N ≤ 1-30/N),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have h := hf.intervalIntegral_add_eq (-30/N) 0
  convert h using 2 <;> ring

theorem arc_integral_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℝ} (hN : 0<N) (p : Σ _ : ℕ, ℕ) (f : ℝ→E) :
    (∫ x in arc N p,f x) = N⁻¹ • (∫ y in Icc (-30:ℝ) 30, f (arcCenter p+y/N)) := by
  unfold arc
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith [div_nonneg (by norm_num : (0:ℝ)≤30) hN.le] :
    arcCenter p-30/N ≤ arcCenter p+30/N),
    ← intervalIntegral.integral_of_le (by norm_num : (-30:ℝ)≤30)]
  rw [intervalIntegral.inv_smul_integral_comp_add_div]
  congr 2 <;> ring

theorem major_integral_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℝ} (hN : 10^14≤N) (f : ℝ→E)
    (hf : ∀ p∈arcIndices, IntegrableOn f (arc N p)) :
    (∫ x in major N,f x) =
      N⁻¹ • ∑ Q∈denoms,∑ A∈reducedNumerators Q,
        ∫ y in Icc (-30:ℝ) 30, f ((A:ℝ)/Q+y/N) := by
  unfold major
  rw [integral_biUnion_finset arcIndices (s:=arc N) (fun _ _ => measurableSet_Icc) (arc_pairwise hN) hf]
  simp_rw [arc_integral_rescale (by linarith : 0<N)]
  rw [← Finset.smul_sum]
  unfold arcIndices
  rw [Finset.sum_sigma]
  rfl

theorem circle_integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℝ} (hN : 10^14≤N) (f : ℝ→E) (hp : Function.Periodic f 1)
    (hf : IntegrableOn f (periodWindow N)) :
    (∫ x in Icc (0:ℝ) 1,f x) =
      (∫ x in major N,f x) + ∫ x in minor N,f x := by
  rw [← circle_window_integral (by linarith : 0<N) f hp]
  have h := integral_inter_add_sdiff (major_measurable N) hf
  rw [inter_eq_right.mpr (major_subset_window hN)] at h
  exact h.symm
#print axioms major_integral_rescale
#print axioms circle_integral_split
end Kourovka.Analytic
