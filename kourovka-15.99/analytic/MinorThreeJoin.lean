import MinorOutsideJoin
import Tool1Slices
import Tool2RangeJoin
import Kourovka.Analytic.APMinorNormalized

noncomputable section
namespace Kourovka.Analytic
open Real MeasureTheory Set ReducedDenominator
set_option maxHeartbeats 1000000
open Tool2

/-- The three shifts used in the actual AP projection have the same rational
denominator as the Tool1 exclusion. -/
def tool1ShiftNum (i : Fin 5) (j : Fin 3) : ℕ :=
  if i=1 then j.val else (![0,1,3] : Fin 3→ℕ) j

lemma r12Shift_as_nat (i : Fin 5) (j : Fin 3) :
    r12Shift i j=(tool1ShiftNum i j:ℝ)/tool1ShiftMod i := by
  fin_cases i <;> fin_cases j <;> norm_num [r12Shift,shift4,shift6,tool1ShiftNum,tool1ShiftMod]

/-- The actual ordinary shifted sum is either handled by Tool1 or by the
outside-Tool1 estimate. The latter is the exact single remaining input of this
join; it must be supplied by finite/infinite Tool2 envelopes. -/
theorem actual_shift_tool12_bound (major : A17.R12Major) {N α E : ℝ}
    (hN : MajorRaw.Nmin≤N) (hE : 0.032≤E)
    (i : Fin 5) (hi : i=0 ∨ i=1 ∨ i=4) (j : Fin 3)
    (hminor : OutsideMajor N α) (hα : 0≤α)
    (hTool2 : outsideTool1 ((r12bCoeffs i:ℝ)*α+r12Shift i j) (r12X N i) →
      ‖A18.S 1 A18.s (r12X N i) ((r12bCoeffs i:ℝ)*α+r12Shift i j) /
          (L1*r12X N i:ℝ)‖≤E) :
    ‖A18.S 1 A18.s (r12X N i) ((r12bCoeffs i:ℝ)*α+r12Shift i j) /
          (L1*r12X N i:ℝ)‖≤E := by
  have hx := r12X_lower hN i
  have hxpos : 0<r12X N i := by linarith
  have hshift : 0≤(r12bCoeffs i:ℝ)*α+r12Shift i j := by
    rw [r12Shift_as_nat]
    positivity
  rcases tool1_candidate_or_outside hshift (by linarith : 1.2e6<r12X N i) with
    ⟨q,hq,hqmax,a,ha⟩ | hout
  · rw [r12Shift_as_nat] at ha ⊢
    have hb := actual_s_tool1_slice major hN i hi hq hqmax a (tool1ShiftNum i j) hminor ha
    have hp : 0<L1*r12X N i := mul_pos L1_pos hxpos
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ 0.032*(L1*r12X N i)  := by simpa only [mul_assoc] using hb.le
      _ ≤ E*(L1*r12X N i) := mul_le_mul_of_nonneg_right hE hp.le
  · exact hTool2 hout

theorem actual_minor_tool12_ae (major : A17.R12Major) {N E : ℝ}
    (hN : MajorRaw.Nmin≤N) (hE : 0.032≤E) (i : Fin 5) (hi : i=0 ∨ i=1 ∨ i=4)
    (hTool2 : ∀ α, OutsideMajor N α → 0≤α → ∀ j : Fin 3,
      outsideTool1 ((r12bCoeffs i:ℝ)*α+r12Shift i j) (r12X N i) →
      ‖A18.S 1 A18.s (r12X N i) ((r12bCoeffs i:ℝ)*α+r12Shift i j) /
          (L1*r12X N i:ℝ)‖≤E) :
    ∀ᵐ α ∂volume.restrict (minor N), ‖r12S N i α‖≤E+1e-18 := by
  have hN0 : (10^14:ℝ)≤MajorRaw.Nmin := by norm_num [MajorRaw.Nmin]
  have hN' : (10^14:ℝ)≤N := hN0.trans hN
  filter_upwards [minor_ae_outside_nonneg hN'] with α hα
  exact actual_minor_three_row_bound hN i hi (fun j =>
    actual_shift_tool12_bound major hN hE i hi j hα.1 hα.2 (hTool2 α hα.1 hα.2 j))

#print axioms r12Shift_as_nat
#print axioms actual_shift_tool12_bound
#print axioms actual_minor_tool12_ae
end Kourovka.Analytic
