import Kourovka.R23OrbitPolynomial
import Kourovka.A8.LowFactorSupport

/-! Exact low (4,3,3) row hypotheses. The literal 5 is a blank standing
for degree above four; it is never substituted into an actual lcm. -/
namespace Kourovka1599.R23RowTable
open R23OrbitPolynomial
open Kourovka.A8.LowFactorSupport

def dim (r : Fin 3) : ℕ := if r=0 then 4 else 3

def entry (m : Mode) (r i : Fin 3) : ℕ :=
  (match m with
   | .odd => ![![3,4,5],![2,5,3],![5,2,3]]
   | .even => ![![3,4,5],![5,2,3],![3,5,2]]) r i

def RowHyp (m : Mode) (r : Fin 3) (R : ℕ) (p : Fin 3→ℕ) : Prop :=
  ∀ i, if entry m r i ≤ 4 then orderOf (R : ZMod (p i))=entry m r i
    else 4<orderOf (R : ZMod (p i))

theorem dim_pos (r : Fin 3) : 0<dim r := by fin_cases r <;> decide
theorem dim_le_four (r : Fin 3) : dim r≤4 := by fin_cases r <;> decide

theorem entry_gt_half (m : Mode) (r i : Fin 3) : dim r<2*entry m r i := by
  cases m <;> fin_cases r <;> fin_cases i <;> decide

theorem exact_lcm (m : Mode) (r i j : Fin 3) (hne : i≠j)
    (hi : entry m r i≤4) (hj : entry m r j≤4) :
    dim r<Nat.lcm (entry m r i) (entry m r j) := by
  cases m <;> fin_cases r <;> fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | decide | simp [entry] at hi hj

theorem actual_gt_half {m : Mode} {r : Fin 3} {R : ℕ} {p : Fin 3→ℕ}
    (h : RowHyp m r R p) (i : Fin 3) : dim r<2*orderOf (R : ZMod (p i)) := by
  have hi := h i
  split at hi
  · rw [hi]; exact entry_gt_half m r i
  · have := dim_le_four r; omega

theorem actual_lcm {m : Mode} {r : Fin 3} {R : ℕ} {p : Fin 3→ℕ}
    (h : RowHyp m r R p) (i j : Fin 3) (hne : i≠j) :
    dim r<Nat.lcm (orderOf (R : ZMod (p i))) (orderOf (R : ZMod (p j))) := by
  have hi := h i
  have hj := h j
  have hpi : 0<orderOf (R : ZMod (p i)) := by have := actual_gt_half h i; omega
  have hpj : 0<orderOf (R : ZMod (p j)) := by have := actual_gt_half h j; omega
  have hpos := Nat.lcm_pos hpi hpj
  split at hi <;> split at hj
  · rw [hi,hj]
    exact exact_lcm m r i j hne ‹_› ‹_›
  · exact (lt_of_le_of_lt (dim_le_four r) hj).trans_le (Nat.le_of_dvd hpos (Nat.dvd_lcm_right _ _))
  · exact (lt_of_le_of_lt (dim_le_four r) hi).trans_le (Nat.le_of_dvd hpos (Nat.dvd_lcm_left _ _))
  · exact (lt_of_le_of_lt (dim_le_four r) hi).trans_le (Nat.le_of_dvd hpos (Nat.dvd_lcm_left _ _))

theorem active_iff {m : Mode} {r : Fin 3} {R : ℕ} {p : Fin 3→ℕ}
    (h : RowHyp m r R p) (i : Fin 3) :
    orderOf (R : ZMod (p i))≤dim r ↔ entry m r i≤dim r := by
  have hi := h i
  split at hi
  · rw [hi]
  · have := dim_le_four r
    omega

theorem admissible_iff {m : Mode} {r : Fin 3} {R : ℕ} {p : Fin 3→ℕ}
    (h : RowHyp m r R p) (S : Finset (Fin 3)) :
    Admissible (R:=R) (p:=p) (dim r) S ↔ S=∅ ∨ ∃ i,S={i} ∧ entry m r i≤dim r := by
  unfold Admissible
  apply or_congr_right
  apply exists_congr
  intro i
  exact and_congr_right fun _=>active_iff h i

#print axioms actual_gt_half
#print axioms actual_lcm
#print axioms admissible_iff
end Kourovka1599.R23RowTable
