import Kourovka.R23ChoiceSupport
import Kourovka.R23ActorRestriction
import Kourovka.A8.LowHeisenbergSector

namespace Kourovka1599.R23HeisTable
open R23OrbitPolynomial R23RowTable R23ChoiceSupport R23ActorRestriction
open Kourovka.A8.LowFactorSupport
variable {R : ℕ} [Fact R.Prime] [Fact (3<R)] {p : Fin 3→ℕ}

theorem heis_gt_half {m : Mode} {r : Fin 3} (h : RowHyp m r R p) (i : Fin 3) :
    2<2*orderOf (R : ZMod (p i)) := by
  have hd : 2≤dim r := by fin_cases r <;> decide
  exact hd.trans_lt (actual_gt_half h i)

theorem heis_lcm {m : Mode} {r : Fin 3} (h : RowHyp m r R p) (i j : Fin 3) (hne : i≠j) :
    2<Nat.lcm (orderOf (R : ZMod (p i))) (orderOf (R : ZMod (p j))) := by
  have hd : 2≤dim r := by fin_cases r <;> decide
  exact hd.trans_lt (actual_lcm h i j hne)

theorem heis_admissible_iff {m : Mode} {r : Fin 3} (hr : r≠0)
    (h : RowHyp m r R p) (S : Finset (Fin 3)) :
    Admissible (R:=R) (p:=p) 2 S ↔ S=∅ ∨ S={heisIndex m r} := by
  unfold Admissible
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,hd⟩
    have e : i=heisIndex m r := by
      by_contra hn
      have hh := heis_other_high m r hr h i hn
      omega
    rw [hi,e]
  · intro hS
    exact ⟨heisIndex m r,hS,(heis_exact_degree m r hr h).le⟩

theorem choice_admissible {m : Mode} {r : Fin 3} (h : RowHyp m r R p) (j : Fin 3) :
    Admissible (R:=R) (p:=p) (dim r) (choiceSupport (choice m r j)) :=
  (actual_choices h _).mpr ⟨j,rfl⟩

theorem choice_heis_iff {m : Mode} {r : Fin 3} (hr : r≠0)
    (h : RowHyp m r R p) (j : Fin 3) :
    Admissible (R:=R) (p:=p) 2 (choiceSupport (choice m r j)) ↔
       (choice m r j).actor=none ∨ (choice m r j).deg=2 := by
  rw [heis_admissible_iff hr h]
  cases m <;> fin_cases r <;> fin_cases j <;> first | exact (hr rfl).elim | decide

theorem choice_empty_iff (c : RowChoice) : choiceSupport c=∅ ↔ c.actor=none := by
  unfold choiceSupport
  cases c.actor <;> simp

#print axioms heis_admissible_iff
#print axioms choice_heis_iff
#print axioms choice_empty_iff
end Kourovka1599.R23HeisTable
