import Kourovka.R23ActualSupport
import Kourovka.A8.QuotientFiberCount

/-! Exact partition of actual low group action orbits over the 27 support
choices. Each allowed fiber is equivalent to the common factor quotient;
disallowed tag fibers are empty. -/
noncomputable section
namespace Kourovka1599.R23SupportPartition
open R23OrbitPolynomial R23GroupOrbit R23ActionTuple R23ActualSupport ActorCoordinates
open Kourovka.A8 Kourovka.A8.QuotientFiberCount
open scoped BigOperators
variable {A R1 R2 R3 : ℕ} [NeZero A]
variable [Fact R1.Prime] [Fact (3<R1)] [Fact R2.Prime] [Fact (3<R2)] [Fact R3.Prime] [Fact (3<R3)]
variable {p : Fin 3→ℕ} (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ i,p i) (hc : ∀ r,Nat.Coprime (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) A)
variable (m : Mode) (h : ∀ r,R23RowTable.RowHyp m r (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) p)
variable (t : R23TagTriple) (h12 : R1<R2) (h23 : R2<R3) (s : ChoiceIdx)

abbrev IndexFiber := Fiber (labelIndex hp hinj hA hc m h t) s
abbrev IFSetoid := fiberSetoid (tupleOrbitSetoid h12 h23 t) (labelIndex hp hinj hA hc m h t) s
abbrev IFQuot := Quotient (IFSetoid hp hinj hA hc m h t h12 h23 s)
abbrev RFSetoid := LowTupleSector.actualSetoid hp hA Rvec hc (supportsOf m s) (rowGroup t)
  (P hp hinj hA hc m h t s) (factorMap hp hinj hA hc m h t s)

def indexFiberEquiv : IndexFiber hp hinj hA hc m h t s ≃
    (∀ r,RowFiber hp hinj hA hc m h t s r) where
  toFun x r := ⟨x.1 r,congrFun ((labelIndex_iff hp hinj hA hc m h t x.1 s).mp x.2) r⟩
  invFun x := ⟨fun r=>(x r).1,(labelIndex_iff hp hinj hA hc m h t (fun r=>(x r).1) s).mpr
    (funext fun r=>(x r).2)⟩
  left_inv x := Subtype.ext rfl
  right_inv x := by funext r; rfl

theorem indexFiber_rel_iff (x y : IndexFiber hp hinj hA hc m h t s) :
    (IFSetoid hp hinj hA hc m h t h12 h23 s).r x y ↔
    (RFSetoid hp hinj hA hc m h t s).r
      (indexFiberEquiv hp hinj hA hc m h t s x) (indexFiberEquiv hp hinj hA hc m h t s y) := by
  change (tupleOrbitSetoid h12 h23 t).r x.1 y.1 ↔ _
  rw [tupleOrbit_iff]
  rw [LowTupleSector.actualSetoid_iff hp hA Rvec hc (supportsOf m s) (rowGroup t) (P hp hinj hA hc m h t s)
    (factorMap hp hinj hA hc m h t s) (factorMap_fixed_iff hp hinj hA hc m h t s)]
  constructor
  · rintro ⟨β,hβ⟩
    refine ⟨actorUnits A β,?_⟩
    intro r
    obtain ⟨α,ha⟩ := hβ r
    refine ⟨α,?_⟩
    change A3.Compatible (x.1 r) (y.1 r) α ((actorUnits A).symm (actorUnits A β))
    rw [MulEquiv.symm_apply_apply]
    exact ha
  · rintro ⟨u,hu⟩
    exact ⟨(actorUnits A).symm u,hu⟩

def indexFiberQuotEquiv : IFQuot hp hinj hA hc m h t h12 h23 s ≃
    Quotient (RFSetoid hp hinj hA hc m h t s) :=
  ActualActionOrbit.quotientCongr _ _ (indexFiberEquiv hp hinj hA hc m h t s)
    (indexFiber_rel_iff hp hinj hA hc m h t h12 h23 s)

def allowedEquiv (ha : tagAllowed m t s) : IFQuot hp hinj hA hc m h t h12 h23 s ≃
    Quotient (CommonFactorOrbit.factorSetoid hp hA Rvec hc (supportsOf m s)) :=
  (indexFiberQuotEquiv hp hinj hA hc m h t h12 h23 s).trans
    (LowTupleSector.actualQuotEquiv hp hA Rvec hc (supportsOf m s) (rowGroup t) (P hp hinj hA hc m h t s)
      (factorMap hp hinj hA hc m h t s) (factorMap_surj hp hinj hA hc m h t s ha))

theorem card_zero (ha : ¬tagAllowed m t s) : Nat.card (IFQuot hp hinj hA hc m h t h12 h23 s)=0 := by
  letI : IsEmpty (IndexFiber hp hinj hA hc m h t s) :=
    ⟨fun x=>ha (allowed_of_fiber hp hinj hA hc m h t s (indexFiberEquiv hp hinj hA hc m h t s x))⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem acts_finite : Finite (Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t) := by
  letI : ∀ r : Fin 3,Finite (rowGroup (R1:=R1) (R2:=R2) (R3:=R3) t r) := fun r=>by
    fin_cases r
    · exact finite4 t
    · exact finite3 R2 t.2.1
    · exact finite3 R3 t.2.2
  letI : ∀ r : Fin 3,Finite (MulAut (rowGroup (R1:=R1) (R2:=R2) (R3:=R3) t r)) := fun r=>
    Finite.of_injective (fun a : MulAut (rowGroup (R1:=R1) (R2:=R2) (R3:=R3) t r)=> (a : _→_)) DFunLike.coe_injective
  letI : ∀ r : Fin 3,Finite (RowAct (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t r) := fun r=>
    Finite.of_injective (fun a : RowAct (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t r => (a : C A→_)) DFunLike.coe_injective
  infer_instance

theorem orbit_card_sum : Nat.card (Quotient (tupleOrbitSetoid (A:=A) h12 h23 t)) =
    ∑ s : ChoiceIdx, Nat.card (IFQuot hp hinj hA hc m h t h12 h23 s) := by
  letI := acts_finite (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t
  exact QuotientFiberCount.card_sum (tupleOrbitSetoid h12 h23 t) (labelIndex hp hinj hA hc m h t)
    (labelIndex_inv hp hinj hA hc m h t h12 h23)

#print axioms indexFiberQuotEquiv
#print axioms allowedEquiv
#print axioms card_zero
#print axioms orbit_card_sum
end Kourovka1599.R23SupportPartition
