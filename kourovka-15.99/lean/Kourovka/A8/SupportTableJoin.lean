import Kourovka.A8.F5SectorIncidence

/-! Bridge the concrete 165 A2 support records to the exact hypotheses of
the actual common-actor orbit cardinality theorems. -/
namespace Kourovka.A8.SupportTableJoin
open RowShapes F5SectorIncidence F5OrbitPolynomial
def rowAt : Fin 3 → F5Row := ![.row1,.row2,.row3]
def rowIndex : F5Row → Fin 3
  | .row1 => 0
  | .row2 => 1
  | .row3 => 2
@[simp] theorem rowAt_index (r : F5Row) : rowAt (rowIndex r)=r := by cases r <;> rfl
@[simp] theorem rowIndex_at (r : Fin 3) : rowIndex (rowAt r)=r := by fin_cases r <;> rfl
def supportsOf (s : Sector) (r : F5Row) := rowSupport s (rowIndex r)
def codeAt (s : Sector) (r : F5Row) : Support :=
  match r with
  | .row1 => s.x
  | .row2 => s.y
  | .row3 => s.z

def sectorCodesOK (s : Sector) : Prop :=
  s.x ∈ F5Row.row1.supports ∧ s.y ∈ F5Row.row2.supports ∧ s.z ∈ F5Row.row3.supports
instance (s : Sector) : Decidable (sectorCodesOK s) := by unfold sectorCodesOK; infer_instance

set_option maxHeartbeats 4000000 in
theorem all_codes : sectors.all (fun s => decide (sectorCodesOK s)) = true := by decide +kernel

theorem code_mem (s : Sector) (hs : s∈sectors) (r : F5Row) : codeAt s r ∈ r.supports := by
  have h : sectorCodesOK s := of_decide_eq_true ((List.all_eq_true.mp all_codes) s hs)
  cases r
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem supportsOf_code (s : Sector) (hs : s∈sectors) (r : F5Row) :
    supportCode (supportsOf s r) = codeAt s r := by
  have h := supportCode_supportOfCode_of_mem_supports r (code_mem s hs r)
  cases r <;> exact h

theorem support_mem (s : Sector) (hs : s∈sectors) (r : F5Row) :
    supportCode (supportsOf s r)∈r.supports := by
  rw [supportsOf_code s hs r]
  exact code_mem s hs r

def pairOK (s : Sector) (i : Fin 6) (r r' : Fin 3) : Prop :=
    r≠r' ∧ (∀ z : Fin 3, i∈rowSupport s z ↔ z=r ∨ z=r') ∧
    (∀ j : Fin 6, j≠i → ∀ a b : Fin 3, j∈rowSupport s a → j∈rowSupport s b → a=b) ∧
    period s i.val = Nat.lcm ((rowAt r).entry i) ((rowAt r').entry i) ∧
    (rowAt r).entry i ≤ 4 ∧ (rowAt r').entry i ≤ 4

def privateOK (s : Sector) : Prop :=
  ∀ j : Fin 6, ∀ a b : Fin 3, j∈rowSupport s a → j∈rowSupport s b → a=b

def classOK (s : Sector) : Prop :=
  (s.x=[0] → privateOK s) ∧
  (s.x≠[0] → (shared s=[] ∧ privateOK s) ∨
    ∃ i : Fin 6, ∃ r r' : Fin 3, shared s=[i.val] ∧ pairOK s i r r')

instance (s : Sector) (i : Fin 6) (r r' : Fin 3) : Decidable (pairOK s i r r') := by
  unfold pairOK
  infer_instance
instance (s : Sector) : Decidable (privateOK s) := by unfold privateOK; infer_instance
instance (s : Sector) : Decidable (classOK s) := by unfold classOK; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem all_classes : sectors.all (fun s => decide (classOK s)) = true := by decide +kernel

theorem classification (s : Sector) (hs : s∈sectors) : classOK s :=
  of_decide_eq_true ((List.all_eq_true.mp all_classes) s hs)

theorem no_shared (s : Sector) (h : privateOK s) :
    ∀ i r r', i∈supportsOf s r → i∈supportsOf s r' → r=r' := by
  intro i r r' hr hr'
  have eq := h i (rowIndex r) (rowIndex r') hr hr'
  simpa using congrArg rowAt eq

theorem shared_pair (s : Sector) (i : Fin 6) (r r' : Fin 3) (h : pairOK s i r r') :
    rowAt r≠rowAt r' ∧
    (∀ z, i∈supportsOf s z ↔ z=rowAt r ∨ z=rowAt r') ∧
    (∀ j, j≠i → ∀ a b, j∈supportsOf s a → j∈supportsOf s b → a=b) := by
  refine ⟨fun e => h.1 (by simpa using congrArg rowIndex e),?_,?_⟩
  · intro z
    change i ∈ rowSupport s (rowIndex z) ↔ _
    rw [h.2.1]
    constructor
    · rintro (e|e)
      · exact Or.inl (by simpa using congrArg rowAt e)
      · exact Or.inr (by simpa using congrArg rowAt e)
    · rintro (rfl|rfl)
      · simp
      · simp
  · intro j hj a b ha hb
    have eq := h.2.2.1 j hj (rowIndex a) (rowIndex b) ha hb
    simpa using congrArg rowAt eq

#print axioms classification
#print axioms shared_pair
end Kourovka.A8.SupportTableJoin
