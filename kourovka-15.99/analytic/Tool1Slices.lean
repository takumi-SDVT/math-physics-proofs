import Tool1Join
import Kourovka.Analytic.MajorPointwise

noncomputable section
namespace Kourovka.Analytic
open Real ReducedDenominator

/-- The AP projection uses s=3 for mod 6, s=4 for mod 4. -/
def tool1ShiftMod (i : Fin 5) : ℕ := if i=1 then 3 else 4

theorem r12X_phase_scale {N : ℝ} (hN : 0≤N) (i : Fin 5) :
    0.07*N≤(r12bCoeffs i:ℝ)*r12X N i := by
  fin_cases i <;> norm_num [r12X,r12Weights,r12bCoeffs] <;> nlinarith

theorem r12X_tool1_threshold {N : ℝ} (hN : MajorRaw.Nmin≤N) (i : Fin 5) :
    4*Tool1Raw.Xmin≤r12X N i := by
  have hmin : 4*Tool1Raw.Xmin≤r12X MajorRaw.Nmin i := by
    fin_cases i <;> norm_num [r12X,r12Weights,r12bCoeffs,MajorRaw.Nmin,Tool1Raw.Xmin]
  have hmon : r12X MajorRaw.Nmin i≤r12X N i := by
    unfold r12X
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hN (by fin_cases i <;> norm_num [r12Weights])
    · positivity
  exact hmin.trans hmon

theorem tool1_shift_valid (i : Fin 5) (hi : i=0 ∨ i=1 ∨ i=4) :
    r12bCoeffs i*tool1ShiftMod i∈MajorDenominators.shifts := by
  rcases hi with h|h|h <;> subst i <;> norm_num [r12bCoeffs,tool1ShiftMod,MajorDenominators.shifts]

/-- Downstream consumer using the actual R12b scales, with no artificial X≥.07N premise. -/
theorem actual_s_tool1_slice (major : A17.R12Major) {N α : ℝ}
    (hN : MajorRaw.Nmin≤N) (i : Fin 5) (hi : i=0 ∨ i=1 ∨ i=4)
    {q : ℕ} (hq : 0<q) (hqmax : q≤150000) (a b : ℕ) (hminor : OutsideMajor N α)
    (happrox : |2*((r12bCoeffs i:ℝ)*α+(b:ℝ)/tool1ShiftMod i)-(a:ℝ)/q|≤1.2e6/((q:ℝ)*r12X N i)) :
    ‖A18.S 1 A18.s (r12X N i) ((r12bCoeffs i:ℝ)*α+(b:ℝ)/tool1ShiftMod i)‖<0.032*L1*r12X N i := by
  have hp : 0<N := by
    have hh : 0<MajorRaw.Nmin := by norm_num [MajorRaw.Nmin]
    exact hh.trans_le hN
  exact actual_s_tool1_minor (X:=r12X N i) (c:=r12bCoeffs i) (s:=tool1ShiftMod i) (q:=q) major hp (r12X_phase_scale hp.le i) (r12X_tool1_threshold hN i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) hq hqmax (tool1_shift_valid i hi) a b hminor happrox

#print axioms r12X_phase_scale
#print axioms r12X_tool1_threshold
#print axioms actual_s_tool1_slice
end Kourovka.Analytic
