import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-! A label invariant of an equivalence relation partitions its quotient.
This is used for the simultaneous actor orbit quotient, with supports
and kernel tags as the labels. -/
noncomputable section
namespace Kourovka.A8.QuotientFiberCount
variable {X L : Type*} (s : Setoid X) (label : X → L)
variable (inv : ∀ x y, s.r x y → label x=label y)

abbrev Fiber (l : L) := {x : X // label x=l}
def fiberSetoid (l : L) : Setoid (Fiber label l) := Setoid.comap Subtype.val s
def labelQ : Quotient s → L := Quotient.lift label inv

def fiberMap (l : L) : Quotient (fiberSetoid s label l) →
    {q : Quotient s // labelQ s label inv q=l} :=
  Quotient.lift (fun x => ⟨Quotient.mk s x.1,x.2⟩) fun x y h =>
    Subtype.ext (Quotient.sound h)

theorem fiberMap_bijective (l : L) : Function.Bijective (fiberMap s label inv l) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        intro h
        apply Quotient.sound
        exact @Quotient.exact _ s x.1 y.1 (congrArg Subtype.val h)
  · rintro ⟨q,hq⟩
    induction q using Quotient.inductionOn with
    | h x =>
      exact ⟨Quotient.mk _ ⟨x,hq⟩,rfl⟩

def fiberEquiv (l : L) : Quotient (fiberSetoid s label l) ≃
    {q : Quotient s // labelQ s label inv q=l} :=
  Equiv.ofBijective _ (fiberMap_bijective s label inv l)

def sigmaEquiv : (Σ l : L, Quotient (fiberSetoid s label l)) ≃ Quotient s :=
  (Equiv.sigmaCongrRight (fiberEquiv s label inv)).trans
    ⟨fun z => z.2.1,fun q => ⟨labelQ s label inv q,⟨q,rfl⟩⟩,
      fun ⟨_,q,hq⟩ => by subst_vars; rfl,fun _ => rfl⟩

include inv in
theorem card_sum [Fintype L] [Finite X] :
    Nat.card (Quotient s) = ∑ l : L, Nat.card (Quotient (fiberSetoid s label l)) := by
  rw [← Nat.card_congr (sigmaEquiv s label inv), Nat.card_sigma]

#print axioms sigmaEquiv
#print axioms card_sum
end Kourovka.A8.QuotientFiberCount
