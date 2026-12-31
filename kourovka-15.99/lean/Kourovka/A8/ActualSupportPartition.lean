import Kourovka.A8.ActualActionOrbit

/-! Partition the actual simultaneous action orbit count into exactly the
165 valid support choices for each fixed triple of kernel tags. -/
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
namespace Kourovka.A8.ActualSupportPartition
open Kourovka1599.A5.P4Count
open ActorCoordinates RowShapes ActualRowSupport RegularActionSector
open ActualActionOrbit SupportTableJoin F5OrbitPolynomial QuotientFiberCount
open scoped BigOperators

def rowEquiv : F5Row ≃ Fin 3 :=
  ⟨rowIndex,rowAt,rowAt_index,rowIndex_at⟩
local instance : Fintype F5Row := Fintype.ofEquiv (Fin 3) rowEquiv.symm
local instance : Fintype Tag := Fintype.ofEquiv (Fin 15) tagEquiv.symm

variable {p : Fin 6 → ℕ} {A : ℕ} [NeZero A]
variable (hp : ∀ j,(p j).Prime) (hinj : Function.Injective p) (hA : A=∏ j,p j)
variable (R : F5Row → ℕ) [∀ r, Fact (R r).Prime] [∀ r, Fact (3<R r)]
variable (hc : ∀ r, Nat.Coprime (R r) A) (hr : ∀ r, RowOrderHyp r (R r) p)
variable (t : F5Row → Tag)

abbrev SectorIndex := {s : Sector // s∈sectors}
local instance : Finite SectorIndex := by
  classical
  let f : SectorIndex → sectors.toFinset := fun s => ⟨s.1,List.mem_toFinset.mpr s.2⟩
  exact Finite.of_injective f (fun x y h => Subtype.ext (congrArg (fun z : ↥sectors.toFinset => (z : Sector)) h))
local instance : Fintype SectorIndex := Fintype.ofFinite _

def mkSector (S : F5Row → Finset (Fin 6)) : Sector :=
  ⟨supportCode (S .row1),supportCode (S .row2),supportCode (S .row3)⟩

theorem mkSector_mem (S : F5Row → Finset (Fin 6)) (hm : ∀ r, supportCode (S r) ∈ r.supports) :
    mkSector S ∈ sectors := by
  unfold sectors mkSector
  apply List.mem_flatMap.mpr
  refine ⟨supportCode (S .row1), hm .row1,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨supportCode (S .row2),hm .row2,?_⟩
  exact List.mem_map.mpr ⟨supportCode (S .row3),hm .row3,rfl⟩

theorem supportsOf_mkSector (S : F5Row → Finset (Fin 6)) : supportsOf (mkSector S)=S := by
  funext r
  cases r <;> apply supportOfCode_supportCode

theorem mkSector_supportsOf (s : SectorIndex) : mkSector (supportsOf s.1)=s.1 := by
  have h1 := supportsOf_code s.1 s.2 .row1
  have h2 := supportsOf_code s.1 s.2 .row2
  have h3 := supportsOf_code s.1 s.2 .row3
  change {x:=_,y:=_,z:=_}=s.1
  rw [h1,h2,h3]
  cases s.1
  rfl

def labelIndex (x : Acts (A:=A) R t) : SectorIndex :=
  ⟨mkSector (supportLabel hp hA R hc t x),
    mkSector_mem _ (fun r => support_valid hp hinj hA (hc r) r (hr r) (t r) (x r))⟩

theorem labelIndex_inv (x y : Acts (A:=A) R t) (h : (orbitSetoid (A:=A) R t).r x y) :
    labelIndex hp hinj hA R hc hr t x=labelIndex hp hinj hA R hc hr t y :=
  Subtype.ext (congrArg mkSector (support_inv hp hA R hc t x y h))

theorem labelIndex_iff (x : Acts (A:=A) R t) (s : SectorIndex) :
    labelIndex hp hinj hA R hc hr t x=s ↔ supportLabel hp hA R hc t x=supportsOf s.1 := by
  constructor
  · intro h
    have h' := congrArg (fun z : SectorIndex => supportsOf z.1) h
    exact (supportsOf_mkSector _).symm.trans h'
  · intro h
    apply Subtype.ext
    change mkSector (supportLabel hp hA R hc t x)=s.1
    rw [h,mkSector_supportsOf]

def indexFiberEquiv (s : SectorIndex) :
    Fiber (labelIndex hp hinj hA R hc hr t) s ≃
    Fiber (supportLabel hp hA R hc t) (supportsOf s.1) where
  toFun x := ⟨x.1,(labelIndex_iff hp hinj hA R hc hr t x.1 s).mp x.2⟩
  invFun x := ⟨x.1,(labelIndex_iff hp hinj hA R hc hr t x.1 s).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def indexFiberQuotEquiv (s : SectorIndex) :
    Quotient (fiberSetoid (orbitSetoid (A:=A) R t) (labelIndex hp hinj hA R hc hr t) s) ≃
    SFQuot hp hA R hc t (supportsOf s.1) :=
  ActualActionOrbit.quotientCongr _ _ (indexFiberEquiv hp hinj hA R hc hr t s) (fun _ _ => Iff.rfl)

theorem acts_finite : Finite (Acts (A:=A) R t) := by
  letI : ∀ r, Finite (model (R r) (t r)) := fun r => Nat.finite_of_card_ne_zero (by
    rw [model_card]
    exact pow_ne_zero _ (Fact.out : (R r).Prime).ne_zero)
  letI : ∀ r, Finite (MulAut (model (R r) (t r))) := fun r =>
    Finite.of_injective (fun e : MulAut (model (R r) (t r)) => (e : model (R r) (t r) → _)) DFunLike.coe_injective
  letI : ∀ r, Finite (Act (R:=R r) (A:=A) (t r)) := fun r =>
    Finite.of_injective (fun f : Act (R:=R r) (A:=A) (t r) => (f : C A → _)) DFunLike.coe_injective
  infer_instance

include hinj hr in
theorem orbit_card_sum :
    Nat.card (Quotient (orbitSetoid (A:=A) R t)) =
      ∑ s : SectorIndex, Nat.card (SFQuot hp hA R hc t (supportsOf s.1)) := by
  letI := acts_finite (A:=A) R t
  rw [QuotientFiberCount.card_sum (orbitSetoid (A:=A) R t) (labelIndex hp hinj hA R hc hr t)
    (labelIndex_inv hp hinj hA R hc hr t)]
  apply Finset.sum_congr rfl
  intro s _
  exact Nat.card_congr (indexFiberQuotEquiv hp hinj hA R hc hr t s)

#print axioms orbit_card_sum
end Kourovka.A8.ActualSupportPartition
