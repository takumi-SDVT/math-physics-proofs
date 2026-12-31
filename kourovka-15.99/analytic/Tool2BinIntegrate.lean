import Tool2GaussianMass

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MeasureTheory A17Local
open scoped ArithmeticFunction.vonMangoldt
set_option maxHeartbeats 1000000

/-- The actual normalized Mellin integrand (nonnegative). -/
def intFun (X α v : ℝ) : ℝ :=
  (‖A18.S 1 eta2Local (X*v) α‖/(X*v))*(A17.b v/Kourovka.Analytic.L1)

lemma intFun_measurable (X α : ℝ) : Measurable (intFun X α) := by
  have he : Measurable eta2Local := by rw [←eta_box_exact]; exact A18.eta_meas
  have hS : Measurable (fun v : ℝ=> A18.S 1 eta2Local (X*v) α) := by
    unfold A18.S
    simp_rw [term_one]
    apply Measurable.tsum
    intro n
    have h := he.comp (measurable_const.div (measurable_const.mul measurable_id) : Measurable (fun v : ℝ=>(n:ℝ)/(X*v)))
    exact (Complex.continuous_ofReal.measurable.comp (measurable_const.mul h)).mul_const _
  unfold intFun
  exact (hS.norm.div (measurable_const.mul measurable_id)).mul (A18.bm.div_const _)

lemma intFun_nonneg {X v : ℝ} (hX : 0<X) (hv : 0<v) (α : ℝ) : 0 ≤ intFun X α v := by
  unfold intFun
  have hB := grid_b_nonneg v
  have hL := L1_pos
  positivity

lemma intFun_cap (ψ : PsiInput) {X : ℝ} (hX : 0<X) {v : ℝ} (hv : 0<v) (α : ℝ) :
    intFun X α v≤G31.TRIV*(A17.b v/Kourovka.Analytic.L1) :=
  mul_le_mul_of_nonneg_right (eta2_trivial ψ (mul_pos hX hv) α)
    (div_nonneg (grid_b_nonneg _) L1_pos.le)

lemma intFun_integrable (ψ : PsiInput) {X : ℝ} (hX : 0<X) (α : ℝ) :
    IntegrableOn (intFun X α) (Ioi 0) := by
  refine Integrable.mono' (((grid_b_integrable.div_const Kourovka.Analytic.L1).const_mul G31.TRIV).integrableOn)
    (intFun_measurable X α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_eq_abs,abs_of_nonneg (intFun_nonneg hX hv α)]
  exact intFun_cap ψ hX hv α

theorem normalized_mellin_le {X : ℝ} (hX : 0<X) (α : ℝ) :
    ‖A18.S 1 A18.s X α/(Kourovka.Analytic.L1*X:ℝ)‖≤∫ v in Ioi 0,intFun X α v := by
  have hL := L1_pos
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤Kourovka.Analytic.L1*X)]
  refine (div_le_div_of_nonneg_right (actual_s_mellin_norm hX α) (by positivity)).trans_eq ?_
  rw [←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  unfold intFun
  have hvp : 0<v := hv
  field_simp

lemma intFun_tail (ψ : PsiInput) {X : ℝ} (hX : 0<X) (α : ℝ) :
    (∫ v in Ioi (10:ℝ),intFun X α v)<1e-18 := by
  have hi := (intFun_integrable ψ hX α).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤10))
  have hj := ((grid_b_integrable.div_const Kourovka.Analytic.L1).const_mul G31.TRIV).integrableOn (s:=Ioi (10:ℝ))
  have h := integral_mono_ae hi hj (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact intFun_cap ψ hX (lt_trans (by norm_num : (0:ℝ)<10) hv) α)
  rw [integral_const_mul] at h
  exact h.trans_lt actual_tail_error

lemma intFun_bin_le (ψ : PsiInput) {X : ℝ} (hX : 0<X) (α : ℝ) (j : Fin 1000)
    {U : ℝ} (hU : 0≤U)
    (hbound : ∀ v ∈ Ioc (G31.vA j) (G31.vB j), ‖A18.S 1 eta2Local (X*v) α‖/(X*v)≤U) :
    (∫ v in Ioc (G31.vA j) (G31.vB j), intFun X α v)≤G31.mass j*U := by
  have hsub : Ioc (G31.vA j) (G31.vB j)⊆Ioi (0:ℝ) :=
    fun v hv=>(vA_nonneg j).trans_lt hv.1
  have hi := (intFun_integrable ψ hX α).mono_set hsub
  have hj := ((grid_b_integrable.div_const Kourovka.Analytic.L1).const_mul U).integrableOn
    (s:=Ioc (G31.vA j) (G31.vB j))
  have h := integral_mono_ae hi hj (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_le_mul_of_nonneg_right (hbound v hv) (div_nonneg (grid_b_nonneg _) L1_pos.le))
  rw [integral_const_mul] at h
  calc
    _ ≤ U*(∫ v in Ioc (G31.vA j) (G31.vB j), A17.b v/Kourovka.Analytic.L1) := h
    _ ≤ U*G31.mass j := mul_le_mul_of_nonneg_left (actual_bin_mass j) hU
    _ = _ := mul_comm _ _

/-- Partition (0,10] into the exact 1000 certificate bins. -/
lemma intFun_partition (ψ : PsiInput) {X : ℝ} (hX : 0<X) (α : ℝ) :
    (∫ v in Ioc (0:ℝ) 10,intFun X α v) =
      ∑ j : Fin 1000, ∫ v in Ioc (G31.vA j) (G31.vB j),intFun X α v := by
  let a : ℕ→ℝ := fun n=>(n:ℝ)/100
  have ha (n : ℕ) : a n≤a (n+1) := by unfold a; push_cast; linarith
  have hi (n : ℕ) (_ : n<1000) : IntervalIntegrable (intFun X α) volume (a n) (a (n+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha n)]
    exact (intFun_integrable ψ hX α).mono_set (fun v hv=>(show 0≤a n by unfold a; positivity).trans_lt hv.1)
  have hh := intervalIntegral.sum_integral_adjacent_intervals hi
  have h0 : a 0=0 := by norm_num [a]
  have h10 : a 1000=10 := by norm_num [a]
  rw [h0,h10,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤10)] at hh
  rw [←hh,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_of_le (ha j)]
  rfl

theorem normalized_integrated_certificate (ψ : PsiInput) {X XL XH : ℝ} (hX : 0<X) (α : ℝ) (i : Fin 3)
    (hb : ∀ j : Fin 1000, ∀ v ∈ Ioc (G31.vA j) (G31.vB j),
      ‖A18.S 1 eta2Local (X*v) α‖/(X*v)≤G31.branchBinBound XL XH j i) :
    ‖A18.S 1 A18.s X α/(Kourovka.Analytic.L1*X:ℝ)‖ ≤ G31.calcBranch XL XH i+1e-18 := by
  have hI := intFun_integrable ψ hX α
  have hbins : (∫ v in Ioc (0:ℝ) 10,intFun X α v) ≤ G31.calcBranch XL XH i := by
    rw [intFun_partition ψ hX α,G31.calcBranch]
    apply Finset.sum_le_sum
    intro j _
    have hmid : G31.vB j∈Ioc (G31.vA j) (G31.vB j) := by
      refine ⟨?_,le_rfl⟩
      unfold G31.vA G31.vB
      push_cast
      linarith
    have hvp : 0<G31.vB j := (vA_nonneg j).trans_lt hmid.1
    have hU : 0≤G31.branchBinBound XL XH j i :=
      (div_nonneg (norm_nonneg _) (mul_pos hX hvp).le).trans (hb j _ hmid)
    exact intFun_bin_le ψ hX α j hU (hb j)
  have htail := intFun_tail ψ hX α
  have hu : (∫ v in Ioi (0:ℝ),intFun X α v) =
    (∫ v in Ioc (0:ℝ) 10,intFun X α v)+(∫ v in Ioi (10:ℝ),intFun X α v) := by
    rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤10),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi (by norm_num)))]
  refine (normalized_mellin_le hX α).trans (hu.le.trans ?_)
  exact add_le_add hbins htail.le

#print axioms normalized_mellin_le
#print axioms intFun_partition
#print axioms normalized_integrated_certificate
end Kourovka.Analytic.Tool2
