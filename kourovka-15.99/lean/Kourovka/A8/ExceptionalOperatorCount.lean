import Kourovka.A8.ExceptionalRowCount
import Kourovka.A8.OperatorSector

/-! Exact exceptional-sector orbit cardinal on GL conjugacy classes, rather
than just on polynomial data. -/
noncomputable section
namespace Kourovka.A8.ExceptionalOperatorCount

open ExceptionalRow ExceptionalRowCount OperatorSector RowShapes
open Kourovka1599.RootCoordinates SimpleSplit BlockInvariant RootBlockLink GLPower
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ i, (p i).Prime)
variable (hinj : Function.Injective p) (hA : A = ∏ i, p i) (hc : Nat.Coprime R A)
variable (hr : RowOrderHyp .row1 R p)

abbrev ExcOp := OpSector hp hA hc ({0} : Finset (Fin 6))

def opSetoid : Setoid (ExcOp hp hA hc) :=
  Setoid.comap (sectorEquiv hp hA hc {0}) (actualSetoid hp hinj hA hc hr)

theorem opSetoid_iff (x y : ExcOp hp hA hc) :
    (opSetoid hp hinj hA hc hr).r x y ↔
      ∃ u : (ZMod A)ˣ, (opMSet hc y.1).1.map (unitBlockEquiv hc u) =
        (opMSet hc x.1).1 := by
  change (actualSetoid hp hinj hA hc hr).r (sectorEquiv hp hA hc {0} x)
    (sectorEquiv hp hA hc {0} y) ↔ _
  rw [actualSetoid_iff]
  rfl

def opOrbitEquiv : Quotient (opSetoid hp hinj hA hc hr) ≃
    Quotient (actualSetoid hp hinj hA hc hr) := by
  let e := sectorEquiv hp hA hc ({0} : Finset (Fin 6))
  refine ⟨Quotient.map e (fun _ _ h => h), Quotient.map e.symm ?_, ?_, ?_⟩
  · intro x y h
    change (actualSetoid hp hinj hA hc hr).r (e (e.symm x)) (e (e.symm y))
    simpa only [Equiv.apply_symm_apply] using h
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk (opSetoid hp hinj hA hc hr)) (e.symm_apply_apply x)
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk (actualSetoid hp hinj hA hc hr)) (e.apply_symm_apply x)

theorem op_card (a : ℕ) (ha : 0 < a) (hpa : p 0 = 4*a+1) :
    Nat.card (Quotient (opSetoid hp hinj hA hc hr)) = a+2 :=
  (Nat.card_congr (opOrbitEquiv hp hinj hA hc hr)).trans
    (actual_card hp hinj hA hc hr a ha hpa)

#print axioms opSetoid_iff
#print axioms opOrbitEquiv
#print axioms op_card
end Kourovka.A8.ExceptionalOperatorCount
