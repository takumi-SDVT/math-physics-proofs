import Tool2FiniteBin
import Tool2BinIntegrate
import Tool1Slack
import FiniteMinorRatioJoin

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MeasureTheory ReducedDenominator
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem ordinary_finite_envelope (ψ : PsiInput) (pp : PointwiseInput) (pw : PointWindowInput)
    {θ XL X XH : ℝ} (hXL : 7e20≤XL) (hXXL : XL≤X) (hX : X≤XH) (hXH : XH≤2e34)
    (hout : outsideTool1 θ X) :
    ‖A18.S 1 A18.s X θ/(Kourovka.Analytic.L1*X:ℝ)‖ ≤ G31.calcEnv XL XH-1e-18 := by
  have hXLp : 0<XL := by linarith
  have hXp := hXLp.trans_le hXXL
  obtain ⟨i,hi⟩:=branch_choice hXp hout
  have hb (j : Fin 1000) (v : ℝ) (hv : v∈Ioc (G31.vA j) (G31.vB j)) :
      ‖A18.S 1 eta2Local (X*v) θ‖/(X*v)≤G31.branchBinBound XL XH j i := by
    apply actual_finite_bin ψ pp pw hXL hXXL hX hXH i j hv
    intro hx
    have hvp : 0<v := (vA_nonneg j).trans_lt hv.1
    obtain ⟨r,hr,ht⟩:=hi v hvp (hv.2.trans (vB_le_ten j)) hx
    exact ⟨r,hr,(branch_lower_bin hXLp hXXL hv.1.le i).trans ht⟩
  have h := normalized_integrated_certificate ψ hXp θ i hb
  have hmax : G31.calcBranch XL XH i ≤
      max (max (G31.calcBranch XL XH 0) (G31.calcBranch XL XH 1)) (G31.calcBranch XL XH 2) := by
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  have he : G31.calcBranch XL XH i+2e-18≤G31.calcEnv XL XH := by
    unfold G31.calcEnv
    apply le_trans _ (le_max_left _ _)
    have heq : (2e-18:ℝ)=2/10^18 := by norm_num
    rw [heq]
    exact add_le_add_left hmax _
  linarith

def sIndex (i : Fin 3) : Fin 5 := ![0,1,4] i

lemma sIndex_valid (i : Fin 3) : sIndex i=0 ∨ sIndex i=1 ∨ sIndex i=4 := by
  fin_cases i <;> decide

lemma sScale_eq (N : ℝ) (i : Fin 3) : r12X N (sIndex i)=N*G31.xScales i := by
  fin_cases i <;> norm_num [r12X,r12bCoeffs,r12Weights,sIndex,G31.xScales] <;> ring

lemma xScales_small (i : Fin 3) : 1/10000≤G31.xScales i ∧ G31.xScales i≤1/2000 := by
  fin_cases i <;> norm_num [G31.xScales]

lemma G31_endpoint_bounds (j : Fin 19) : 2*10^24≤G31.kEndpoints j ∧ G31.kEndpoints j≤3*10^35 := by
  revert j
  decide

lemma NOf_endpoint_bounds (j : Fin 19) : 2e25≤G31.NOf (G31.kEndpoints j) ∧
    G31.NOf (G31.kEndpoints j)≤4e36 := by
  obtain ⟨hl,hh⟩:=G31_endpoint_bounds j
  have ha := G31_N_mono hl
  have hb := G31_N_mono hh
  have h1 : (2e25:ℝ)≤G31.NOf (2*10^24) := by norm_num [G31.NOf,G31.NOfNat]
  have h2 : G31.NOf (3*10^35)≤(4e36:ℝ) := by norm_num [G31.NOf,G31.NOfNat]
  exact ⟨h1.trans ha,hb.trans h2⟩

def XLAt (idx : Fin 18) (i : Fin 3) : ℝ :=
  G31.NOf (G31.kEndpoints ⟨idx.val,by omega⟩)*G31.xScales i
def XHAt (idx : Fin 18) (i : Fin 3) : ℝ :=
  G31.NOf (G31.kEndpoints ⟨idx.val+1,by omega⟩)*G31.xScales i

lemma actual_slice_interval (idx : Fin 18) (i : Fin 3) {k : ℕ}
    (hlo : G31.kEndpoints ⟨idx.val,by omega⟩≤k)
    (hhi : k≤G31.kEndpoints ⟨idx.val+1,by omega⟩) :
    7e20≤XLAt idx i ∧ XLAt idx i≤r12X (r12N k) (sIndex i) ∧
      r12X (r12N k) (sIndex i)≤XHAt idx i ∧ XHAt idx i≤2e34 := by
  have hsc:=xScales_small i
  have hNlo := (NOf_endpoint_bounds ⟨idx.val,by omega⟩).1
  have hNhi := (NOf_endpoint_bounds ⟨idx.val+1,by omega⟩).2
  have hNh0 := (NOf_endpoint_bounds ⟨idx.val+1,by omega⟩).1
  have hsc0 : 0≤G31.xScales i := (by norm_num : (0:ℝ)≤1/10000).trans hsc.1
  rw [sScale_eq,r12N_G31]
  unfold XLAt XHAt
  refine ⟨?_,mul_le_mul_of_nonneg_right (G31_N_mono hlo) hsc0,
    mul_le_mul_of_nonneg_right (G31_N_mono hhi) hsc0,?_⟩
  · have h := mul_le_mul hNlo hsc.1 (by norm_num) (by linarith)
    norm_num at h
    linarith
  · have h := mul_le_mul hNhi hsc.2 hsc0 (by norm_num : (0:ℝ)≤4e36)
    norm_num at h
    linarith

/-- Exact finite envelope of the actual 3 AP rows. The 0.032 floor was
intended to cover the AP correction as well; we use the strict Tool1 slack. -/
theorem finite_actual_row (major : A17.R12Major) (ψ : PsiInput) (pp : PointwiseInput) (pw : PointWindowInput)
    {k : ℕ} (hk : 2*10^24≤k) (idx : Fin 18)
    (hlo : G31.kEndpoints ⟨idx.val,by omega⟩≤k)
    (hhi : k≤G31.kEndpoints ⟨idx.val+1,by omega⟩) (i : Fin 3) :
    ∀ᵐ α ∂volume.restrict (minor (r12N k)), ‖r12S (r12N k) (sIndex i) α‖≤finiteEnv idx i := by
  let N : ℝ := r12N k
  let j := sIndex i
  let X := r12X N j
  let E := finiteEnv idx i
  have hN := r12N_ge_min hk
  have hN0 : (10^14:ℝ)≤MajorRaw.Nmin := by norm_num [MajorRaw.Nmin]
  have hN' : (10^14:ℝ)≤N := hN0.trans hN
  obtain ⟨hXL,hXXL,hX,hXH⟩ := actual_slice_interval idx i hlo hhi
  have hxpos : 0<X := by linarith
  have hE : 0.032≤E := by unfold E finiteEnv G31.calcEnv; norm_num
  filter_upwards [minor_ae_outside_nonneg hN'] with α hα
  have hshift (b : Fin 3) :
      ‖A18.S 1 A18.s X ((r12bCoeffs j:ℝ)*α+r12Shift j b)/(L1*X:ℝ)‖≤E-1e-18 := by
    have hθ : 0≤(r12bCoeffs j:ℝ)*α+r12Shift j b := by
      rw [r12Shift_as_nat]
      have hα0 := hα.2
      positivity
    rcases tool1_candidate_or_outside hθ (by linarith : 1.2e6<X) with ⟨q,hq,hqmax,a,ha⟩|hout
    · rw [r12Shift_as_nat] at ha ⊢
      have hb := actual_s_tool1_slice_slack major hN j (sIndex_valid i) hq hqmax a (tool1ShiftNum j b) hα.1 ha
      have hp : 0<L1*X := mul_pos L1_pos hxpos
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      apply (div_le_iff₀ hp).mpr
      have h1 : 0.03135 ≤ E-1e-18 := by linarith
      exact hb.le.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 hp.le)
    · exact ordinary_finite_envelope ψ pp pw hXL hXXL hX hXH hout
  have h := actual_minor_three_row_bound hN j (sIndex_valid i) hshift
  linarith

/-- The real finite minor ratio with only the explicit upstream inputs and
the G40 scalar window estimate; G31's exact numerical proof is used. -/
theorem finite_actual_minor (major : A17.R12Major) (ψ : PsiInput) (pp : PointwiseInput) (pw : PointWindowInput)
    {k : ℕ} (hk : 2*10^24≤k) (hkhi : k≤3*10^35) :
    (r12N k:ℝ)*‖∫ α in minor (r12N k),r12Circle (r12N k) α‖/mainLower < 0.962411 := by
  obtain ⟨idx,hlo,hhi⟩:=G31.endpoints_cover hk hkhi
  exact finite_minor_of_env major hk idx hhi
    (finite_actual_row major ψ pp pw hk idx hlo hhi 0)
    (finite_actual_row major ψ pp pw hk idx hlo hhi 1)
    (finite_actual_row major ψ pp pw hk idx hlo hhi 2)

#print axioms ordinary_finite_envelope
#print axioms finite_actual_row
#print axioms finite_actual_minor
end Kourovka.Analytic.Tool2
