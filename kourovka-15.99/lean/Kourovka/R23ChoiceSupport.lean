import Kourovka.R23RowTable
import Kourovka.R23TagWeights

/-! Identify the actual empty/singleton support sector with the finite
three-way choice per row in R23OrbitPolynomial. -/
namespace Kourovka1599.R23ChoiceSupport
open R23OrbitPolynomial R23RowTable
open Kourovka.A8.LowFactorSupport

def actorIndex : Actor → Fin 3
  | .p=>0
  | .q=>1
  | .t=>2

def choiceSupport (c : RowChoice) : Finset (Fin 3) :=
  match c.actor with
  | none => ∅
  | some a => {actorIndex a}

def rowChoices (m : Mode) (r : Fin 3) : List RowChoice :=
  (![row1,row2 m,row3 m] : Fin 3→List RowChoice) r

def choice (m : Mode) (r j : Fin 3) : RowChoice :=
  (rowChoices m r)[j.val]?.getD ⟨none,1,0⟩

theorem choice_mem (m : Mode) (r j : Fin 3) :
    choice m r j ∈ rowChoices m r := by
  cases m <;> fin_cases r <;> fin_cases j <;> decide

theorem choice_injective (m : Mode) (r : Fin 3) :
    Function.Injective (fun j : Fin 3 => choiceSupport (choice m r j)) := by
  intro i j h
  cases m <;> fin_cases r <;> fin_cases i <;> fin_cases j <;>
    first | rfl | exact False.elim (by simpa [choiceSupport,choice,rowChoices,row1,row2,row3,actorIndex] using h)

theorem choice_degree (m : Mode) (r j : Fin 3) (a : Actor)
    (h : (choice m r j).actor=some a) :
    (choice m r j).deg=entry m r (actorIndex a) := by
  cases m <;> fin_cases r <;> fin_cases j <;> cases a <;>
    first | rfl | contradiction

theorem exact_choices (m : Mode) (r : Fin 3) (S : Finset (Fin 3)) :
    (S=∅ ∨ ∃ i,S={i} ∧ entry m r i≤dim r) ↔
      ∃ j : Fin 3, choiceSupport (choice m r j)=S := by
  cases m <;> fin_cases r <;> revert S <;> decide +kernel

theorem actual_choices {m : Mode} {r : Fin 3} {R : ℕ} {p : Fin 3→ℕ}
    (h : RowHyp m r R p) (S : Finset (Fin 3)) :
    Admissible (R:=R) (p:=p) (dim r) S ↔
      ∃ j : Fin 3, choiceSupport (choice m r j)=S :=
  (admissible_iff h S).trans (exact_choices m r S)

#print axioms choice_injective
#print axioms choice_degree
#print axioms exact_choices
#print axioms actual_choices
end Kourovka1599.R23ChoiceSupport
