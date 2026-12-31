import Kourovka.A8.ExceptionalOperatorCount
import Kourovka.A8.CommonOperatorOrbit

/-! For the exceptional first row the actor coordinate 0 occurs nowhere
else. A single actor unit extends any exceptional-row transport and both
other row transports, so the tuple has exactly the exceptional orbit count. -/
noncomputable section
namespace Kourovka.A8.ExceptionalTupleCount
open ExceptionalRow ExceptionalOperatorCount OperatorSector RowShapes
open Kourovka1599.RootCoordinates FactorLabelTransport FactorSupport
open SimpleSplit BlockInvariant RootBlockLink GLPower
open scoped BigOperators
variable {p : Fin 6 → ℕ} {A R1 R2 R3 : ℕ} [NeZero A]
variable [Fact R1.Prime] [Fact R2.Prime] [Fact R3.Prime]
variable (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
variable (c1 : Nat.Coprime R1 A) (c2 : Nat.Coprime R2 A) (c3 : Nat.Coprime R3 A)
variable (h1 : RowOrderHyp .row1 R1 p) (h2 : RowOrderHyp .row2 R2 p)
variable (h3 : RowOrderHyp .row3 R3 p)
variable (S2 S3 : Finset (Fin 6))
variable (m2 : supportCode S2 ∈ F5Row.row2.supports)
variable (m3 : supportCode S3 ∈ F5Row.row3.supports)

theorem unitLabels_actorUnit (b : Labels (p:=p)) (i : Fin 6) :
    unitLabels hA (actorUnit hp hinj hA b) i = b i := by
  apply Units.ext
  rw [unitLabels_apply,actorUnit_apply]

/-- For an actual single-block operator sector, any pair admits a specified
coordinatewise multiplier on its support, irrespective of inactive coordinates. -/
theorem single_transport {R : ℕ} [Fact R.Prime] (hc : Nat.Coprime R A)
    (r : F5Row) (S : Finset (Fin 6)) (hr : RowOrderHyp r R p)
    (hm : supportCode S ∈ r.supports) (he : ¬ (r=.row1 ∧ S={0}))
    (x y : OpSector hp hA hc S) :
    ∃ b : Labels (p:=p), ∀ d : Labels (p:=p), (∀ i∈S, d i = b i) →
      (opMSet hc y.1).1.map (unitBlockEquiv hc (actorUnit hp hinj hA d)) = (opMSet hc x.1).1 := by
  let e := singleOpEquiv hp hinj hA hc r S hr hm he
  obtain ⟨f,rfl⟩ := e.surjective x
  obtain ⟨g,rfl⟩ := e.surjective y
  let hζ := isPrimitiveRoot_primitiveRoot (R:=R) (A:=A) hc
  obtain ⟨w,hw⟩ := factor_surj_support hp hinj hA hc hζ S f.1 f.2
  obtain ⟨v,hv⟩ := factor_surj_support hp hinj hA hc hζ S g.1 g.2
  refine ⟨fun i => w i * (v i)⁻¹, fun d hd => ?_⟩
  apply (singleOp_power_iff hp hinj hA hc r S hr hm he (actorUnit hp hinj hA d) f g).2
  rw [← hw, ← hv]
  apply (factor_power_iff hp hinj hA hc hζ S d v w).2
  refine ⟨0,fun i hi => ?_⟩
  rw [hd i hi,pow_zero,mul_one, mul_assoc,inv_mul_cancel,mul_one]

include hinj h1 in
theorem exceptional_power_same (u v : (ZMod A)ˣ)
    (h : unitLabels hA u 0 = unitLabels hA v 0)
    (x : ExcOp hp hA c1) :
    (opMSet c1 x.1).1.map (unitBlockEquiv c1 u) =
    (opMSet c1 x.1).1.map (unitBlockEquiv c1 v) := by
  let z := sectorEquiv hp hA c1 {0} x
  obtain ⟨l,hl⟩ := (excMap_bijective hp hinj hA c1 h1).2 z
  have hv : (excMap hp hinj hA c1 h1 l).1.1 = (opMSet c1 x.1).1 :=
    congrArg (fun t => t.1.1) hl
  rw [← hv, excMap_power,excMap_power]
  have hh : actorLabel hA c1 u = actorLabel hA c1 v := by
    unfold actorLabel
    rw [h]
  rw [hh]

abbrev Tuple := ExcOp hp hA c1 × OpSector hp hA c2 S2 × OpSector hp hA c3 S3

def rel (x y : Tuple hp hA c1 c2 c3 S2 S3) : Prop :=
  ∃ u : (ZMod A)ˣ,
    (opMSet c1 y.1.1).1.map (unitBlockEquiv c1 u) = (opMSet c1 x.1.1).1 ∧
    (opMSet c2 y.2.1.1).1.map (unitBlockEquiv c2 u) = (opMSet c2 x.2.1.1).1 ∧
    (opMSet c3 y.2.2.1).1.map (unitBlockEquiv c3 u) = (opMSet c3 x.2.2.1).1

include h2 h3 m2 m3 in
theorem rel_iff_first (h02 : (0 : Fin 6) ∉ S2) (h03 : (0 : Fin 6) ∉ S3)
    (hd : Disjoint S2 S3) (x y : Tuple hp hA c1 c2 c3 S2 S3) :
    rel hp hA c1 c2 c3 S2 S3 x y ↔
      (ExceptionalOperatorCount.opSetoid hp hinj hA c1 h1).r x.1 y.1 := by
  rw [ExceptionalOperatorCount.opSetoid_iff]
  constructor
  · rintro ⟨u,hx,_,_⟩
    exact ⟨u,hx⟩
  · rintro ⟨u,hu⟩
    obtain ⟨b2,hb2⟩ := single_transport hp hinj hA c2 .row2 S2 h2 m2 (by simp) x.2.1 y.2.1
    obtain ⟨b3,hb3⟩ := single_transport hp hinj hA c3 .row3 S3 h3 m3 (by simp) x.2.2 y.2.2
    let d : Labels (p:=p) := fun i => if i=0 then unitLabels hA u i else if i∈S2 then b2 i else b3 i
    let v := actorUnit hp hinj hA d
    have h0 : unitLabels hA v 0 = unitLabels hA u 0 := by
      rw [unitLabels_actorUnit]
      simp [d]
    refine ⟨v,?_, hb2 d ?_, hb3 d ?_⟩
    · rw [exceptional_power_same hp hinj hA c1 h1 v u h0 y.1]
      exact hu
    · intro i hi
      have hn : i ≠ 0 := fun he => h02 (he ▸ hi)
      simp [d,hn,hi]
    · intro i hi
      have hn : i ≠ 0 := fun he => h03 (he ▸ hi)
      have hn2 : i ∉ S2 := fun hi2 => Finset.disjoint_left.mp hd hi2 hi
      simp [d,hn,hn2]

def tupleSetoid : Setoid (Tuple hp hA c1 c2 c3 S2 S3) :=
  Setoid.comap Prod.fst (ExceptionalOperatorCount.opSetoid hp hinj hA c1 h1)

include hinj in
theorem nonemptyOpSector {R : ℕ} [Fact R.Prime] (hc : Nat.Coprime R A)
    (r : F5Row) (S : Finset (Fin 6)) (hr : RowOrderHyp r R p)
    (hm : supportCode S ∈ r.supports) (he : ¬ (r=.row1 ∧ S={0})) :
    Nonempty (OpSector hp hA hc S) := by
  let hζ := isPrimitiveRoot_primitiveRoot (R:=R) (A:=A) hc
  let v : Labels (p:=p) := fun _ => 1
  exact ⟨singleOpEquiv hp hinj hA hc r S hr hm he
    ⟨factorOfCoord hζ (coord hp hinj hA S v),factor_support hp hinj hA hc hζ S v⟩⟩

def orbitEquiv :
    Quotient (tupleSetoid hp hinj hA c1 c2 c3 h1 S2 S3) ≃
    Quotient (ExceptionalOperatorCount.opSetoid hp hinj hA c1 h1) := by
  let x2 := Classical.choice (nonemptyOpSector hp hinj hA c2 .row2 S2 h2 m2 (by simp))
  let x3 := Classical.choice (nonemptyOpSector hp hinj hA c3 .row3 S3 h3 m3 (by simp))
  refine ⟨Quotient.map Prod.fst (fun _ _ h => h), Quotient.map (fun x => (x,x2,x3)) (fun _ _ h => h), ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h x => apply Quotient.sound; exact (ExceptionalOperatorCount.opSetoid hp hinj hA c1 h1).iseqv.refl x.1
  · intro q
    induction q using Quotient.inductionOn with
    | h x => rfl

include h2 h3 m2 m3 in
theorem tuple_card (a : ℕ) (ha : 0<a) (hpa : p 0=4*a+1) :
    Nat.card (Quotient (tupleSetoid hp hinj hA c1 c2 c3 h1 S2 S3)) = a+2 :=
  (Nat.card_congr (orbitEquiv hp hinj hA c1 c2 c3 h1 h2 h3 S2 S3 m2 m3)).trans
    (op_card hp hinj hA c1 h1 a ha hpa)

#print axioms rel_iff_first
#print axioms orbitEquiv
#print axioms tuple_card
end Kourovka.A8.ExceptionalTupleCount
