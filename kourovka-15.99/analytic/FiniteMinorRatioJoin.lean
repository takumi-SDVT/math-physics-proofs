import MinorRatio
import G31.Final
import FiniteMinorEndpoints
import Kourovka.Analytic.ActualWeightedCount

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set Real ReducedDenominator
set_option maxHeartbeats 1200000

lemma r12N_G31 (k : ℕ) : (r12N k:ℝ)=G31.NOf k := rfl

lemma G31_N_mono {k j : ℕ} (h : k≤j) : G31.NOf k≤G31.NOf j := by
  unfold G31.NOf G31.NOfNat
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Nat.sub_le_sub_right h 9410)) 1499

def finiteEnv (idx : Fin 18) (i : Fin 3) : ℝ :=
  G31.calcEnv (G31.NOf (G31.kEndpoints ⟨idx.val,by omega⟩)*G31.xScales i)
    (G31.NOf (G31.kEndpoints ⟨idx.val+1,by omega⟩)*G31.xScales i)

lemma finiteEnv_pos (idx : Fin 18) (i : Fin 3) : 0<finiteEnv idx i :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<32/1000) (le_max_right _ _)

theorem finite_minor_of_env (major : A17.R12Major) {k : ℕ}
    (hk : 2*10^24≤k) (idx : Fin 18)
    (hhi : k≤G31.kEndpoints ⟨idx.val+1,by omega⟩)
    (he0 : ∀ᵐ α ∂volume.restrict (minor (r12N k)), ‖r12S (r12N k) 0 α‖≤finiteEnv idx 0)
    (he1 : ∀ᵐ α ∂volume.restrict (minor (r12N k)), ‖r12S (r12N k) 1 α‖≤finiteEnv idx 1)
    (he4 : ∀ᵐ α ∂volume.restrict (minor (r12N k)), ‖r12S (r12N k) 4 α‖≤finiteEnv idx 2) :
    (r12N k:ℝ)*‖∫ α in minor (r12N k),r12Circle (r12N k) α‖/mainLower < 0.962411 := by
  have hN := r12N_ge_min hk
  have hNle : (r12N k:ℝ)≤G31.NOf (G31.kEndpoints ⟨idx.val+1,by omega⟩) := by
    rw [r12N_G31]; exact G31_N_mono hhi
  let NH := G31.NOf (G31.kEndpoints ⟨idx.val+1,by omega⟩)
  change (r12N k:ℝ)≤NH at hNle
  have hX2 : r12X (r12N k) 2≤NH*0.25/38 := by
    norm_num [r12X,r12Weights,r12bCoeffs]
    linarith
  have hX3 : r12X (r12N k) 3≤NH*0.25/136 := by
    norm_num [r12X,r12Weights,r12bCoeffs]
    linarith
  have hx2 : 0<r12X (r12N k) 2 := by linarith [r12X_lower hN 2]
  have hx3 : 0<r12X (r12N k) 3 := by linarith [r12X_lower hN 3]
  have hD2 : 0≤log (r12X (r12N k) 2)+0.4-6.6 := by simpa [minorDelta] using minorL2Factor_nonneg major hN 2 (Or.inl rfl)
  have hD3 : 0≤log (r12X (r12N k) 3)+0.4-6.2 := by simpa [minorDelta] using minorL2Factor_nonneg major hN 3 (Or.inr rfl)
  have hlog2 := log_le_log hx2 hX2
  have hlog3 := log_le_log hx3 hX3
  have hLf : ((log (r12X (r12N k) 2)+0.4-6.6)*(log (r12X (r12N k) 3)+0.4-6.2)) ≤ G31.l2Factor NH := by
    unfold G31.l2Factor
    apply mul_le_mul (by linarith) (by linarith) hD3 (by linarith)
  have hh := actual_minor_ratio major hN (finiteEnv_pos idx 0).le (finiteEnv_pos idx 1).le
    (finiteEnv_pos idx 2).le he0 he1 he4
  have hcert : G31.intervalRatio idx < 0.962411 := by
    convert G31.g31_finite_minor_envelope idx using 1 <;> norm_num
  have heq : G31.intervalRatio idx =
    213.221*finiteEnv idx 0*finiteEnv idx 1*finiteEnv idx 2*√(G31.l2Factor NH) := by
    unfold G31.intervalRatio finiteEnv NH
    norm_num
  refine lt_of_le_of_lt (hh.trans ?_) hcert
  rw [heq]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hLf) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (finiteEnv_pos idx 0).le) (finiteEnv_pos idx 1).le) (finiteEnv_pos idx 2).le)

#print axioms finite_minor_of_env
end Kourovka.Analytic
