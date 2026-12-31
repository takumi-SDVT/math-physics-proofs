import MinorCauchy

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set Real ReducedDenominator
set_option maxHeartbeats 1000000

def mainLower : ℝ := 0.09264*1.54
def minorK : ℝ := √(38*136)*A17.B2/L1^2/mainLower

lemma mainLower_pos : 0<mainLower := by norm_num [mainLower]

lemma minorK_lt : minorK < 213.221 := by
  unfold minorK mainLower A17.B2 L1
  rw [sq_sqrt (by positivity)]
  have hp : 0<Real.pi := Real.pi_pos
  have hsp : 0<√Real.pi := sqrt_pos_of_pos hp
  have hsq := sq_sqrt hp.le
  have hr : √(38*136:ℝ) < 213.221*(0.09264*1.54)*4/3*√Real.pi := by
    have hR : 0<213.221*(0.09264*1.54)*4/3*√Real.pi := by positivity
    rw [sqrt_lt' hR]
    nlinarith [Real.pi_gt_d6,hsq]
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<0.09264*1.54)).2
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<Real.pi/2)).2
  nlinarith [mul_lt_mul_of_pos_right hr hsp]

lemma minorL2Factor_nonneg (major : A17.R12Major) {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ))
    (i : Fin 5) (hi : i=2 ∨ i=3) : 0≤log (r12X N i)+0.4-minorDelta i := by
  have hn : (0:ℝ)<N := by linarith [show 0<MajorRaw.Nmin by norm_num [MajorRaw.Nmin]]
  have hc : (0:ℝ)<r12bCoeffs i := by fin_cases i <;> norm_num [r12bCoeffs]
  have hb : 0<A17.B2 := by linarith [B2_lower]
  have hs : 0<minorL2Scale N i := div_pos (mul_pos hc hb) (mul_pos (sq_pos_of_pos L1_pos) hn)
  have hm := actual_minor_l2 major hN i hi
  have hz : 0≤∫ α in minor N,‖r12S N i α‖^2 := integral_nonneg fun α=>sq_nonneg _
  exact nonneg_of_mul_nonneg_right (hz.trans hm) hs

theorem actual_minor_ratio (major : A17.R12Major) {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ))
    {E0 E1 E4 : ℝ} (h0 : 0≤E0) (h1 : 0≤E1) (h4 : 0≤E4)
    (he0 : ∀ᵐ α ∂volume.restrict (minor N), ‖r12S N 0 α‖≤E0)
    (he1 : ∀ᵐ α ∂volume.restrict (minor N), ‖r12S N 1 α‖≤E1)
    (he4 : ∀ᵐ α ∂volume.restrict (minor N), ‖r12S N 4 α‖≤E4) :
    (N:ℝ)*‖∫ α in minor N,r12Circle N α‖/mainLower ≤
      213.221*E0*E1*E4*√((log (r12X N 2)+0.4-6.6)*(log (r12X N 3)+0.4-6.2)) := by
  have hn : (0:ℝ)<N := by linarith [show 0<MajorRaw.Nmin by norm_num [MajorRaw.Nmin]]
  have hb : 0<A17.B2 := by linarith [B2_lower]
  have hL : 0<L1^2*(N:ℝ) := mul_pos (sq_pos_of_pos L1_pos) hn
  let D2 := log (r12X N 2)+0.4-minorDelta 2
  let D3 := log (r12X N 3)+0.4-minorDelta 3
  have hd2 : 0≤D2 := minorL2Factor_nonneg major hN 2 (Or.inl rfl)
  have hd3 : 0≤D3 := minorL2Factor_nonneg major hN 3 (Or.inr rfl)
  have hs2 : minorL2Scale N 2 = 38*(A17.B2/(L1^2*N)) := by norm_num [minorL2Scale,r12bCoeffs]; ring
  have hs3 : minorL2Scale N 3 = 136*(A17.B2/(L1^2*N)) := by norm_num [minorL2Scale,r12bCoeffs]; ring
  have hsc : 0≤A17.B2/(L1^2*(N:ℝ)) := div_nonneg hb.le hL.le
  have hprod : √(minorL2Scale N 2*D2)*√(minorL2Scale N 3*D3) =
      (√(38*136)*(A17.B2/(L1^2*N)))*√(D2*D3) := by
    rw [←sqrt_mul (by rw [hs2]; exact mul_nonneg (mul_nonneg (by norm_num) hsc) hd2),hs2,hs3]
    rw [show 38*(A17.B2/(L1^2*N))*D2*(136*(A17.B2/(L1^2*N))*D3)=
      ((38*136)*(A17.B2/(L1^2*N))^2)*(D2*D3) by ring]
    rw [sqrt_mul (by positivity),sqrt_mul (by norm_num),sqrt_sq hsc]
  have hh := actual_minor_cauchy major hN h0 h1 h4 he0 he1 he4
  change ‖∫ α in minor N,r12Circle N α‖≤E0*E1*E4*(√(minorL2Scale N 2*D2)*√(minorL2Scale N 3*D3)) at hh
  rw [hprod] at hh
  have hk : 0≤E0*E1*E4*√(D2*D3) := by positivity
  calc
    _ ≤ (N:ℝ)*(E0*E1*E4*(√(38*136)*(A17.B2/(L1^2*N))*√(D2*D3)))/mainLower :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hn.le) mainLower_pos.le
    _ = minorK*(E0*E1*E4*√(D2*D3)) := by
      unfold minorK
      field_simp [hn.ne',L1_pos.ne'] <;> ring
    _ ≤ 213.221*(E0*E1*E4*√(D2*D3)) := mul_le_mul_of_nonneg_right minorK_lt.le hk
    _ = _ := by unfold D2 D3; norm_num [minorDelta]; ring

#print axioms minorK_lt
#print axioms actual_minor_ratio
end Kourovka.Analytic
