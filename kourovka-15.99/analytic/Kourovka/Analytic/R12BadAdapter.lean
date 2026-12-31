import Kourovka.Analytic.ActualWeightedCount
import BadRowComplete

noncomputable section
namespace Kourovka.Analytic
open scoped ArithmeticFunction.vonMangoldt BigOperators
open ReducedDenominator

theorem r12_row_formula (N : ℕ) : A22.RowFormula N (r12Weight N) := by
  intro i n
  have he : r12X N i=A22.X N i := by fin_cases i <;> rfl
  have hm : r12bModuli i=A22.m i := by fin_cases i <;> rfl
  have hf : r12Eta i=A22.rowEta i := by
    funext t
    unfold r12Eta A22.rowEta
    split <;> rename_i h <;> simp [h]
  rw [r12Weight,he,hm,hf]
  rfl

theorem r12_good_A22 (p : Fin 5→ℕ) : r12Good p ↔ A22.r12Good p := by
  have hm (i : Fin 5) : r12bModuli i=A22.m i := by fin_cases i <;> rfl
  simp only [r12Good,A22.r12Good,A22.good,hm,Kourovka1599.primeOK,A22.primeOK,
    Kourovka1599.actorOK,A22.actorOK]

theorem r12_bad_count_A22 (N : ℕ) : r12BadCount N=A22.r12BadCount N (r12Weight N) := by
  classical
  have hc : r12bCoeffs=A22.c := rfl
  unfold r12BadCount A22.r12BadCount
  change (∑ n∈A22.weightedBox N,if weightedValue r12bCoeffs n=N ∧ ¬r12Good n
    then ∏ i,r12Weight N i (n i) else 0)=_
  rw [hc]
  apply Finset.sum_congr rfl
  intro n hn
  have he : weightedValue A22.c n=A22.weightedValue A22.c n := rfl
  rw [he,r12_good_A22 n]

theorem actual_bad_count_upper {N : ℕ} (hn : A22.Nmin≤N)
    (major : A17.R12Major) (hnp : A22.NonprimeCumulative) :
    (N:ℝ)/A22.M*r12BadCount N<0.00004 := by
  rw [r12_bad_count_A22]
  exact A22.bad_count_of_row_formula hn (r12_row_formula N) major hnp

#print axioms r12_row_formula
#print axioms r12_bad_count_A22
#print axioms actual_bad_count_upper
end Kourovka.Analytic
