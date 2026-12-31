import Kourovka.A5.P4Count
import Kourovka.R23OrbitPolynomial

/-! Exact lower-row kernel label multiplicities. These finite facts are
used only after the actual support/action compatibility equivalences. -/
noncomputable section
namespace Kourovka1599.R23TagWeights
open A5.P4Count
open R23OrbitPolynomial

def allowed4 (c : RowChoice) (i : Tag) : Prop := c.actor=none ∨ i=.inl 0

def allowed3 (c : RowChoice) (i : Fin 5) : Prop :=
  c.actor=none ∨ i=2 ∨ (c.deg=2 ∧ i=3)

def empty4Equiv (c : RowChoice) (h : c.actor=none) : {i : Tag // allowed4 c i} ≃ Tag where
  toFun i := i.1
  invFun i := ⟨i,Or.inl h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card4_empty (c : RowChoice) (h : c.actor=none) :
    Nat.card {i : Tag // allowed4 c i} = 15 := by
  rw [Nat.card_congr (empty4Equiv c h),Nat.card_congr tagEquiv,Nat.card_fin]

theorem card4_active (c : RowChoice) (h : c.actor≠none) :
    Nat.card {i : Tag // allowed4 c i} = 1 := by
  letI : Unique {i : Tag // allowed4 c i} :=
    ⟨⟨⟨.inl 0,Or.inr rfl⟩⟩,fun i => Subtype.ext (i.2.resolve_left h)⟩
  exact Nat.card_unique

def empty3Equiv (c : RowChoice) (h : c.actor=none) : {i : Fin 5 // allowed3 c i} ≃ Fin 5 where
  toFun i := i.1
  invFun i := ⟨i,Or.inl h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card3_empty (c : RowChoice) (h : c.actor=none) :
    Nat.card {i : Fin 5 // allowed3 c i} = 5 := by
  rw [Nat.card_congr (empty3Equiv c h),Nat.card_fin]

theorem card3_active_high (c : RowChoice) (h : c.actor≠none) (hd : c.deg≠2) :
    Nat.card {i : Fin 5 // allowed3 c i} = 1 := by
  letI : Unique {i : Fin 5 // allowed3 c i} :=
    ⟨⟨⟨2,Or.inr (Or.inl rfl)⟩⟩,fun i => Subtype.ext ((i.2.resolve_left h).resolve_right (fun e=>hd e.1))⟩
  exact Nat.card_unique

def degree2TagEquiv (c : RowChoice) (h : c.actor≠none) (hd : c.deg=2) :
    {i : Fin 5 // allowed3 c i} ≃ Fin 2 where
  toFun i := if i.1=2 then 0 else 1
  invFun i := if i=0 then ⟨2,Or.inr (Or.inl rfl)⟩ else ⟨3,Or.inr (Or.inr ⟨hd,rfl⟩)⟩
  left_inv i := by
    rcases i with ⟨i,hi⟩
    rcases hi.resolve_left h with hi|hi
    · subst i; rfl
    · rcases hi with ⟨_,rfl⟩; rfl
  right_inv i := by fin_cases i <;> rfl

theorem card3_active_two (c : RowChoice) (h : c.actor≠none) (hd : c.deg=2) :
    Nat.card {i : Fin 5 // allowed3 c i} = 2 := by
  rw [Nat.card_congr (degree2TagEquiv c h hd),Nat.card_fin]

theorem card_row1 (c : RowChoice) (hc : c∈row1) :
    Nat.card {i : Tag // allowed4 c i} = c.tags := by
  simp only [row1,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · exact card4_empty _ rfl
  · exact card4_active _ (by decide)
  · exact card4_active _ (by decide)

theorem card_row2 (m : Mode) (c : RowChoice) (hc : c∈row2 m) :
    Nat.card {i : Fin 5 // allowed3 c i} = c.tags := by
  cases m <;> simp only [row2,List.mem_cons,List.not_mem_nil,or_false] at hc <;>
    rcases hc with rfl|rfl|rfl <;>
    first | exact card3_empty _ rfl | exact card3_active_two _ (by decide) rfl |
      exact card3_active_high _ (by decide) (by decide)

theorem card_row3 (m : Mode) (c : RowChoice) (hc : c∈row3 m) :
    Nat.card {i : Fin 5 // allowed3 c i} = c.tags := by
  cases m <;> simp only [row3,List.mem_cons,List.not_mem_nil,or_false] at hc <;>
    rcases hc with rfl|rfl|rfl <;>
    first | exact card3_empty _ rfl | exact card3_active_two _ (by decide) rfl |
      exact card3_active_high _ (by decide) (by decide)

#print axioms card_row1
#print axioms card_row2
#print axioms card_row3
end Kourovka1599.R23TagWeights
