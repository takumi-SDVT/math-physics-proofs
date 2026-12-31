import Kourovka.A8.RegularActionSector
import Kourovka.A8.CommonOperatorOrbit

/-! Actual labelled actions in regular support sectors, with the same
actor automorphism in all three rows. -/
noncomputable section
namespace Kourovka.A8.ActualTupleSector
open Kourovka1599.A5.P4Count
open ActorCoordinates RowShapes OperatorSector ActualRowSupport RegularActionSector
open CommonOperatorOrbit
open scoped BigOperators
variable {p : Fin 6 → ℕ} {A : ℕ} [NeZero A]
variable (hp : ∀ j,(p j).Prime) (hinj : Function.Injective p) (hA : A=∏ j,p j)
variable (R : F5Row → ℕ) [∀ r, Fact (R r).Prime] [∀ r, Fact (3<R r)]
variable (hc : ∀ r, Nat.Coprime (R r) A) (hr : ∀ r, RowOrderHyp r (R r) p)
variable (S : F5Row → Finset (Fin 6)) (t : F5Row → Tag)
variable (hreg : ∀ r, t r=.inl 0 ∨ S r=∅)
variable (hm : ∀ r, supportCode (S r) ∈ r.supports) (he : ¬ S .row1={0})

abbrev ActualTuple := ∀ r, Fiber hp hA (hc r) (S r) (t r)

def toOps (x : ActualTuple hp hA R hc S t) : OpTuple hp hA R hc S :=
  fun r => regularClass hp hA (hc r) (S r) (t r) (hreg r) (x r)

include hinj hr in
theorem toOps_surj : Function.Surjective (toOps hp hA R hc S t hreg) := by
  intro y
  choose x hx using fun r => regularClass_surj hp hinj hA (hc r) r (hr r) (S r) (t r) (hreg r) (y r)
  exact ⟨x,funext hx⟩

def actualRel (x y : ActualTuple hp hA R hc S t) : Prop :=
  ∃ u : (ZMod A)ˣ, ∀ r, ∃ α : MulAut (model (R r) (t r)),
    A3.Compatible (x r).1 (y r).1 α ((actorUnits A).symm u)

include hinj hr in
theorem rel_iff (x y : ActualTuple hp hA R hc S t) :
    actualRel hp hA R hc S t x y ↔
    opRel hp hA R hc S (toOps hp hA R hc S t hreg x) (toOps hp hA R hc S t hreg y) := by
  unfold actualRel opRel
  apply exists_congr
  intro u
  apply forall_congr'
  intro r
  exact regularClass_rel_iff hp hinj hA (hc r) r (hr r) (S r) (t r) (hreg r) (x r) (y r) u

def actualSetoid : Setoid (ActualTuple hp hA R hc S t) :=
  Setoid.comap (toOps hp hA R hc S t hreg) (opSetoid hp hinj hA R hc S hr hm he)

include hinj hr in
theorem actualSetoid_iff (x y : ActualTuple hp hA R hc S t) :
    (actualSetoid hp hinj hA R hc hr S t hreg hm he).r x y ↔ actualRel hp hA R hc S t x y := by
  exact (opSetoid_iff hp hinj hA R hc S hr hm he _ _).trans (rel_iff hp hinj hA R hc hr S t hreg x y).symm

def actualQuotEquiv : Quotient (actualSetoid hp hinj hA R hc hr S t hreg hm he) ≃
    Quotient (opSetoid hp hinj hA R hc S hr hm he) := by
  let f : Quotient (actualSetoid hp hinj hA R hc hr S t hreg hm he) →
      Quotient (opSetoid hp hinj hA R hc S hr hm he) :=
    Quotient.map (toOps hp hA R hc S t hreg) (fun {_ _} h => h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        intro h
        change Quotient.mk (opSetoid hp hinj hA R hc S hr hm he) (toOps hp hA R hc S t hreg x) =
          Quotient.mk (opSetoid hp hinj hA R hc S hr hm he) (toOps hp hA R hc S t hreg y) at h
        apply Quotient.sound
        exact @Quotient.exact _ (opSetoid hp hinj hA R hc S hr hm he) _ _ h
  · intro q
    induction q using Quotient.inductionOn with
    | h y =>
      obtain ⟨x,hx⟩ := toOps_surj hp hinj hA R hc hr S t hreg y
      exact ⟨Quotient.mk _ x,congrArg (Quotient.mk _) hx⟩

theorem regular_no_shared_card (hprivate : ∀ i r r', i∈S r → i∈S r' → r=r') :
    Nat.card (Quotient (actualSetoid hp hinj hA R hc hr S t hreg hm he)) = 1 := by
  rw [Nat.card_congr (actualQuotEquiv hp hinj hA R hc hr S t hreg hm he)]
  exact no_shared_card hp hinj hA R hc S hr hm he hprivate

theorem regular_shared_prime_card (i0 : Fin 6) (r0 r1 : F5Row) (rn : r0 ≠ r1)
    (hshared : ∀ r, i0∈S r ↔ r=r0 ∨ r=r1)
    (hprivate : ∀ i, i ≠ i0 → ∀ r r', i∈S r → i∈S r' → r=r') :
    Nat.card (Quotient (actualSetoid hp hinj hA R hc hr S t hreg hm he)) =
      (p i0-1) / Nat.lcm (orderOf (R r0 : ZMod (p i0))) (orderOf (R r1 : ZMod (p i0))) := by
  rw [Nat.card_congr (actualQuotEquiv hp hinj hA R hc hr S t hreg hm he)]
  exact shared_prime_card hp hinj hA R hc S hr hm he i0 r0 r1 rn hshared hprivate

#print axioms toOps_surj
#print axioms rel_iff
#print axioms actualQuotEquiv
#print axioms regular_no_shared_card
#print axioms regular_shared_prime_card
end Kourovka.A8.ActualTupleSector
