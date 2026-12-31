import Kourovka.A8.OperatorSector

/-! Count common-actor orbits of actual elementary four-space operator
classes in nonexceptional F5 support sectors, with no independent actor
reparameterization between rows. -/
noncomputable section
namespace Kourovka.A8.CommonOperatorOrbit
open Kourovka1599.RootCoordinates RowShapes RootBlockLink
open OperatorSector CommonFactorOrbit BlockInvariant SimpleSplit
open scoped BigOperators
variable {p : Fin 6 → ℕ} {A : ℕ} [NeZero A]
variable (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
variable (R : F5Row → ℕ) [∀ r, Fact (R r).Prime]
variable (hc : ∀ r, Nat.Coprime (R r) A) (S : F5Row → Finset (Fin 6))
variable (hr : ∀ r, RowOrderHyp r (R r) p)
variable (hm : ∀ r, supportCode (S r) ∈ r.supports)
variable (he : ¬ S .row1 = {0})

abbrev OpTuple := ∀ r, OpSector hp hA (hc r) (S r)

def tupleEquiv : Sector hp hA R hc S ≃ OpTuple hp hA R hc S :=
  Equiv.piCongrRight fun r =>
    singleOpEquiv hp hinj hA (hc r) r (S r) (hr r) (hm r)
      (fun h => he (h.1 ▸ h.2))

def opRel (x y : OpTuple hp hA R hc S) : Prop :=
  ∃ u : (ZMod A)ˣ, ∀ r,
    ((opMSet (hc r) (y r).1).1.map (unitBlockEquiv (hc r) u)) =
      (opMSet (hc r) (x r).1).1

theorem opRel_tuple_iff (f g : Sector hp hA R hc S) :
    opRel hp hA R hc S (tupleEquiv hp hinj hA R hc S hr hm he f)
      (tupleEquiv hp hinj hA R hc S hr hm he g) ↔
      factorRel hp hA R hc S f g := by
  unfold opRel factorRel
  apply exists_congr
  intro u
  apply forall_congr'
  intro r
  exact singleOp_power_iff hp hinj hA (hc r) r (S r) (hr r) (hm r)
      (fun h => he (h.1 ▸ h.2)) u (f r) (g r)

def opSetoid : Setoid (OpTuple hp hA R hc S) :=
  Setoid.comap (tupleEquiv hp hinj hA R hc S hr hm he).symm (factorSetoid hp hA R hc S)

theorem opSetoid_iff (x y : OpTuple hp hA R hc S) :
    (opSetoid hp hinj hA R hc S hr hm he).r x y ↔ opRel hp hA R hc S x y := by
  obtain ⟨f,rfl⟩ := (tupleEquiv hp hinj hA R hc S hr hm he).surjective x
  obtain ⟨g,rfl⟩ := (tupleEquiv hp hinj hA R hc S hr hm he).surjective y
  change factorRel hp hA R hc S
    ((tupleEquiv hp hinj hA R hc S hr hm he).symm (tupleEquiv hp hinj hA R hc S hr hm he f))
    ((tupleEquiv hp hinj hA R hc S hr hm he).symm (tupleEquiv hp hinj hA R hc S hr hm he g)) ↔ _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact (opRel_tuple_iff hp hinj hA R hc S hr hm he f g).symm

/-- Restricting to any representatives gives exactly the common actor
parameter u and independent linear conjugacies in each row. -/
theorem opRel_intertwines_iff (T W : ∀ r, FiniteOrderOp (ZMod (R r)) (V4 (R r)) A)
    (x y : OpTuple hp hA R hc S)
    (hx : ∀ r, (x r).1 = Quotient.mk (opConjSetoid (ZMod (R r)) (V4 (R r)) A) (T r))
    (hy : ∀ r, (y r).1 = Quotient.mk (opConjSetoid (ZMod (R r)) (V4 (R r)) A) (W r)) :
    opRel hp hA R hc S x y ↔
      ∃ u : (ZMod A)ˣ, ∀ r, ∃ e : V4 (R r) ≃ₗ[ZMod (R r)] V4 (R r),
        Intertwines e ((W r).1^(u : ZMod A).val) (T r).1 := by
  unfold opRel
  apply exists_congr
  intro u
  apply forall_congr'
  intro r
  rw [hx r,hy r]
  exact opMSet_power_iff_intertwines (hc r) u (W r) (T r)

def quotientEquiv : Quotient (factorSetoid hp hA R hc S) ≃
    Quotient (opSetoid hp hinj hA R hc S hr hm he) := by
  let e := tupleEquiv hp hinj hA R hc S hr hm he
  refine ⟨Quotient.map e ?_,Quotient.map e.symm ?_,?_,?_⟩
  · intro f g h
    change factorRel hp hA R hc S (e.symm (e f)) (e.symm (e g))
    change factorRel hp hA R hc S f g at h
    simpa only [Equiv.symm_apply_apply] using h
  · intro x y h
    exact h
  · intro q
    induction q using Quotient.inductionOn with
    | h f => exact congrArg (Quotient.mk (factorSetoid hp hA R hc S)) (e.symm_apply_apply f)
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk (opSetoid hp hinj hA R hc S hr hm he)) (e.apply_symm_apply x)

theorem no_shared_card (hprivate : ∀ i r r', i∈S r → i∈S r' → r=r') :
    Nat.card (Quotient (opSetoid hp hinj hA R hc S hr hm he)) = 1 := by
  rw [← Nat.card_congr (quotientEquiv hp hinj hA R hc S hr hm he)]
  exact CommonFactorOrbit.no_shared_card hp hinj hA R hc S hprivate

theorem shared_prime_card (i0 : Fin 6) (r0 r1 : F5Row) (rn : r0 ≠ r1)
    (hshared : ∀ r, i0∈S r ↔ r=r0 ∨ r=r1)
    (hprivate : ∀ i, i ≠ i0 → ∀ r r', i∈S r → i∈S r' → r=r') :
    Nat.card (Quotient (opSetoid hp hinj hA R hc S hr hm he)) =
      (p i0-1) / Nat.lcm (orderOf (R r0 : ZMod (p i0))) (orderOf (R r1 : ZMod (p i0))) := by
  rw [← Nat.card_congr (quotientEquiv hp hinj hA R hc S hr hm he)]
  exact CommonFactorOrbit.shared_prime_card hp hinj hA R hc S i0 r0 r1 rn hshared hprivate

#print axioms opRel_tuple_iff
#print axioms opSetoid_iff
#print axioms opRel_intertwines_iff
#print axioms quotientEquiv
#print axioms no_shared_card
#print axioms shared_prime_card
end Kourovka.A8.CommonOperatorOrbit
