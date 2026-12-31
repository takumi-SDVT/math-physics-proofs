import Kourovka.A8.ActualRowSupport

/-! Finite exact multiplicities of allowable p^4 kernel tags. -/
noncomputable section
namespace Kourovka.A8.SupportTagWeights
open Kourovka1599.A5.P4Count Kourovka1599.A5.LocalDegreeTwo
open RowShapes ActualRowSupport
def activeTagEquiv : {i : Tag // active i} ≃ Fin 4 where
  toFun i := if i.1=.inl 1 then 0 else if i.1=.inl 2 then 1 else if i.1=.inr (.inl .C0) then 2 else 3
  invFun
    | ⟨0,_⟩ => ⟨.inl 1,by simp [active]⟩
    | ⟨1,_⟩ => ⟨.inl 2,by simp [active]⟩
    | ⟨2,_⟩ => ⟨.inr (.inl .C0),by simp [active]⟩
    | ⟨3,_⟩ => ⟨.inr (.inl .E0),by simp [active]⟩
  left_inv i := by
    obtain ⟨i,hi⟩ := i
    rcases hi with h|h|h|h <;> subst i <;> apply Subtype.ext <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem active_card : Nat.card {i : Tag // active i} = 4 := by
  rw [Nat.card_congr activeTagEquiv,Nat.card_fin]

theorem tag_card : Nat.card Tag = 15 := by
  rw [Nat.card_congr tagEquiv,Nat.card_fin]

def allowedEmptyEquiv (r : F5Row) : {i : Tag // allowed r ∅ i} ≃ Tag where
  toFun i := i.1
  invFun i := ⟨i,Or.inl rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem allowed_empty_card (r : F5Row) : Nat.card {i : Tag // allowed r ∅ i} = 15 :=
  (Nat.card_congr (allowedEmptyEquiv r)).trans tag_card

theorem allowed_regular_iff (r : F5Row) (S : Finset (Fin 6))
    (hS : S≠∅) (he : ¬ (r=.row1 ∧ S={0})) (i : Tag) :
    allowed r S i ↔ i=.inl 0 := by
  constructor
  · rintro (h|h|⟨h1,h2,_⟩)
    · exact (hS h).elim
    · exact h
    · exact (he ⟨h1,h2⟩).elim
  · intro h
    exact Or.inr (Or.inl h)

theorem allowed_regular_card (r : F5Row) (S : Finset (Fin 6))
    (hS : S≠∅) (he : ¬ (r=.row1 ∧ S={0})) :
    Nat.card {i : Tag // allowed r S i} = 1 := by
  letI : Unique {i : Tag // allowed r S i} :=
    ⟨⟨⟨.inl 0,Or.inr (Or.inl rfl)⟩⟩,fun i => Subtype.ext ((allowed_regular_iff r S hS he i.1).mp i.2)⟩
  exact Nat.card_unique

theorem allowed_exceptional_iff (i : Tag) :
    allowed .row1 {0} i ↔ i=.inl 0 ∨ active i := by simp [allowed]

theorem active_not_elem (i : Tag) (hi : active i) : i≠.inl 0 := by
  rcases hi with h|h|h|h <;> subst i <;> decide

def allowedExceptionEquiv : {i : Tag // allowed .row1 {0} i} ≃ (Unit ⊕ {i : Tag // active i}) where
  toFun i := if h : i.1=.inl 0 then .inl () else
    .inr ⟨i.1,((allowed_exceptional_iff i.1).mp i.2).resolve_left h⟩
  invFun
    | .inl _ => ⟨.inl 0,Or.inr (Or.inl rfl)⟩
    | .inr i => ⟨i.1,Or.inr (Or.inr ⟨rfl,rfl,i.2⟩)⟩
  left_inv i := by
    by_cases h : i.1=.inl 0
    · simp [h]
      exact Subtype.ext h.symm
    · simp [h]
  right_inv i := by
    rcases i with ⟨⟩|i
    · rfl
    · simp [active_not_elem i.1 i.2]

#print axioms active_card
#print axioms allowed_empty_card
#print axioms allowed_regular_card
#print axioms allowedExceptionEquiv
end Kourovka.A8.SupportTagWeights
