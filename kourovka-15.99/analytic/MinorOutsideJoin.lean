import Tool1Geometry
import Kourovka.Analytic.MajorCircle

noncomputable section
namespace Kourovka.Analytic
open Set MajorDenominators ReducedDenominator
attribute [local irreducible] MajorDenominators.denoms
set_option maxHeartbeats 1000000

/-- The single right endpoint of the chosen period window is excluded here:
it is the only possible periodic endpoint not covered by the closed arcs
with representatives in [0,1). -/
theorem minor_interior_outside {N α : ℝ} (hN : 10^14≤N)
    (hm : α∈minor N) (hi : α<1-30/N) : OutsideMajor N α := by
  intro r hr
  by_contra! hnear
  have hNp : 0<N := by linarith
  have hD : 0<(r.den:ℝ) := by exact_mod_cast r.den_pos
  have hDmax : (r.den:ℝ)≤348840 := by exact_mod_cast denoms_bound hr
  have hsmall : 60/N<(1:ℝ)/r.den := by
    apply (div_lt_div_iff₀ hNp hD).2
    nlinarith
  have h1 := abs_le.mp hnear
  have hα := hm.1
  change -30/N≤α ∧ α≤1-30/N at hα
  have hnonneg : 0≤r.num := by
    by_contra! hneg
    have hneg1 : (r.num:ℝ)≤-1 := by exact_mod_cast (show r.num≤ -1 by omega)
    have hneg2 : (r:ℝ)≤-(1:ℝ)/r.den := by
      rw [Rat.cast_def]
      exact div_le_div_of_nonneg_right hneg1 hD.le
    have hsum : 60/N = 2*(30/N) := by ring
    simp only [neg_div] at hα hneg2
    linarith only [hα.1,h1.2,hneg2,hsmall,hsum]
  have hlt : (r:ℝ)<1 := by linarith only [hi,h1.1]
  let A := r.num.natAbs
  have hcast : (A:ℤ)=r.num := Int.natAbs_of_nonneg hnonneg
  have hreal : (A:ℝ)=(r.num:ℝ) := by exact_mod_cast hcast
  have hA : A<r.den := by
    rw [Rat.cast_def,←hreal,div_lt_iff₀ hD,one_mul] at hlt
    exact_mod_cast hlt
  have hac : A.Coprime r.den := r.reduced
  let p : Σ _ : ℕ, ℕ := ⟨r.den,A⟩
  have hp : p∈arcIndices := arcIndex_mem.mpr ⟨hr,mem_reducedNumerators.mpr ⟨hA,hac⟩⟩
  have hc : arcCenter p=(r:ℝ) := by unfold arcCenter p; rw [Rat.cast_def,hreal]
  apply hm.2
  unfold major
  exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,(arc_mem_iff N p α).mpr (by rw [hc];exact hnear)⟩⟩

theorem minor_interior_nonnegative {N α : ℝ} (hN : 10^14≤N)
    (hm : α∈minor N) (hi : α<1-30/N) : 0≤α := by
  have hOut := minor_interior_outside hN hm hi
  have hd : (0:ℚ).den∈denoms := by
    apply mem_denoms.mpr
    exact ⟨by decide,969*4,by decide,by decide⟩
  have h := hOut 0 hd
  norm_num at h
  by_contra! hneg
  rw [abs_of_neg hneg] at h
  have hα := hm.1
  change -30/N≤α ∧ α≤1-30/N at hα
  rw [neg_div] at hα
  linarith [hα.1]

/-- Boundary of the window contributes zero to the minor integral. -/
theorem minor_ae_outside_nonneg {N : ℝ} (hN : 10^14≤N) :
    ∀ᵐ α ∂MeasureTheory.volume.restrict (minor N), OutsideMajor N α ∧ 0≤α := by
  open MeasureTheory in
  have he : ∀ᵐ α : ℝ ∂volume, α≠1-30/N := by
    rw [ae_iff]
    simpa using (measure_singleton (1-30/N : ℝ) : volume {1-30/N}=0)
  have hm : MeasurableSet (minor N) := measurableSet_Icc.diff (major_measurable N)
  filter_upwards [MeasureTheory.ae_restrict_mem hm,MeasureTheory.ae_restrict_of_ae he] with α hα hne
  have hα' := hα.1
  change -30/N≤α ∧ α≤1-30/N at hα'
  have hi : α<1-30/N := lt_of_le_of_ne hα'.2 hne
  exact ⟨minor_interior_outside hN hα hi,minor_interior_nonnegative hN hα hi⟩

#print axioms minor_ae_outside_nonneg
#print axioms minor_interior_outside
#print axioms minor_interior_nonnegative
end Kourovka.Analytic
