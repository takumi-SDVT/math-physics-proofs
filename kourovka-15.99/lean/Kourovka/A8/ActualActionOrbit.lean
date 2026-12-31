import Kourovka.A8.ActualTupleSector
import Kourovka.A8.ActualExceptionalSector
import Kourovka.A8.QuotientFiberCount
import Kourovka.A8.SupportTableJoin
import Kourovka.A8.SupportTagWeights

/-! The actual simultaneous-action quotient for a fixed kernel tag triple.
Its support invariant gives the sector partition needed for summation. -/
noncomputable section
namespace Kourovka.A8.ActualActionOrbit
open Kourovka1599.A5.P4Count
open ActorCoordinates RowShapes ActualRowSupport RegularActionSector
open scoped BigOperators

theorem compatible_iff_action {K B : Type*} [Group K] [Group B]
    (ρ σ : B →* MulAut K) (α : MulAut K) (β : MulAut B) :
    A3.Compatible ρ σ α β ↔ ∀ a k, σ (β a) (α k)=α (ρ a k) := by
  constructor
  · intro h a k
    have e := DFunLike.congr_fun (h a) (α k)
    simpa using e
  · intro h a
    ext k
    simpa using h a (α.symm k)

variable {p : Fin 6 → ℕ} {A : ℕ} [NeZero A]
variable (hp : ∀ j,(p j).Prime) (hinj : Function.Injective p) (hA : A=∏ j,p j)
variable (R : F5Row → ℕ) [∀ r, Fact (R r).Prime] [∀ r, Fact (3<R r)]
variable (hc : ∀ r, Nat.Coprime (R r) A) (hr : ∀ r, RowOrderHyp r (R r) p)
variable (t : F5Row → Tag)
abbrev Acts := ∀ r, Act (R:=R r) (A:=A) (t r)

def orbitRel (x y : Acts (A:=A) R t) : Prop :=
  ∃ β : MulAut (C A), ∀ r, ∃ α : MulAut (model (R r) (t r)),
    A3.Compatible (x r) (y r) α β

def orbitSetoid : Setoid (Acts (A:=A) R t) where
  r := orbitRel R t
  iseqv := by
    constructor
    · intro x
      refine ⟨MulEquiv.refl _,fun r => ⟨MulEquiv.refl _,?_⟩⟩
      exact (compatible_iff_action _ _ _ _).mpr (fun _ _ => rfl)
    · intro x y h
      obtain ⟨β,hβ⟩ := h
      refine ⟨β.symm,fun r => ?_⟩
      obtain ⟨α,hα⟩ := hβ r
      refine ⟨α.symm,(compatible_iff_action _ _ _ _).mpr ?_⟩
      intro a k
      have e := (compatible_iff_action _ _ _ _).mp hα (β.symm a) (α.symm k)
      have e' := congrArg α.symm e
      simpa using e'.symm
    · intro x y z hxy hyz
      obtain ⟨β,hβ⟩ := hxy
      obtain ⟨γ,hγ⟩ := hyz
      refine ⟨β.trans γ,fun r => ?_⟩
      obtain ⟨α,hα⟩ := hβ r
      obtain ⟨δ,hδ⟩ := hγ r
      refine ⟨α.trans δ,(compatible_iff_action _ _ _ _).mpr ?_⟩
      intro a k
      change z r (γ (β a)) (δ (α k))=δ (α (x r a k))
      rw [(compatible_iff_action _ _ _ _).mp hδ, (compatible_iff_action _ _ _ _).mp hα]

theorem rel_iff_unit (x y : Acts (A:=A) R t) :
    orbitRel R t x y ↔ ∃ u : (ZMod A)ˣ, ∀ r, ∃ α : MulAut (model (R r) (t r)),
    A3.Compatible (x r) (y r) α ((actorUnits A).symm u) := by
  constructor
  · rintro ⟨β,hβ⟩
    exact ⟨actorUnits A β,by simpa using hβ⟩
  · rintro ⟨u,hu⟩
    exact ⟨(actorUnits A).symm u,hu⟩

def supportLabel (x : Acts (A:=A) R t) : F5Row → Finset (Fin 6) :=
  fun r => actionSupport hp hA (hc r) (t r) (x r)

theorem support_inv (x y : Acts (A:=A) R t) (h : (orbitSetoid (A:=A) R t).r x y) :
    supportLabel hp hA R hc t x = supportLabel hp hA R hc t y := by
  obtain ⟨β,hβ⟩ := h
  funext r
  obtain ⟨α,hα⟩ := hβ r
  exact support_compat hp hA (hc r) (t r) (x r) (y r) α β hα

variable (S : F5Row → Finset (Fin 6))
def supportFiberEquiv :
    QuotientFiberCount.Fiber (supportLabel hp hA R hc t) S ≃
      ActualTupleSector.ActualTuple hp hA R hc S t where
  toFun x r := ⟨x.1 r,congrFun x.2 r⟩
  invFun x := ⟨fun r => (x r).1,funext (fun r => (x r).2)⟩
  left_inv x := rfl
  right_inv x := rfl

theorem fiberRel_iff (x y : QuotientFiberCount.Fiber (supportLabel hp hA R hc t) S) :
    (QuotientFiberCount.fiberSetoid (orbitSetoid (A:=A) R t) (supportLabel hp hA R hc t) S).r x y ↔
    ActualTupleSector.actualRel hp hA R hc S t (supportFiberEquiv hp hA R hc t S x)
      (supportFiberEquiv hp hA R hc t S y) :=
  rel_iff_unit R t x.1 y.1

include hinj hr in
theorem no_disallowed_fiber (hs : Squarefree A) (r : F5Row)
    (hn : ¬allowed r (S r) (t r)) :
    IsEmpty (QuotientFiberCount.Fiber (supportLabel hp hA R hc t) S) := by
  refine ⟨fun x => hn ?_⟩
  rw [← congrFun x.2 r]
  exact allowed_of_action hp hinj hA (hc r) hs r (hr r) (t r) (x.1 r)

/-- Congruence of setoid quotients under an equivalence preserving the relation. -/
def quotientCongr {X Y : Type*} (sx : Setoid X) (sy : Setoid Y) (e : X ≃ Y)
    (h : ∀ x y, sx.r x y ↔ sy.r (e x) (e y)) : Quotient sx ≃ Quotient sy := by
  refine ⟨Quotient.map e (fun {_ _} hr => (h _ _).mp hr),Quotient.map e.symm ?_,?_,?_⟩
  · intro x y hxy
    apply (h _ _).mpr
    simpa using hxy
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk sx) (e.symm_apply_apply x)
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk sy) (e.apply_symm_apply x)

variable (reg : ∀ r, t r=.inl 0 ∨ S r=∅)
variable (hm : ∀ r, supportCode (S r)∈r.supports) (he : ¬ S .row1={0})

abbrev SFQuot := Quotient (QuotientFiberCount.fiberSetoid
  (orbitSetoid (A:=A) R t) (supportLabel hp hA R hc t) S)

def regularFiberQuotEquiv : SFQuot hp hA R hc t S ≃
    Quotient (ActualTupleSector.actualSetoid hp hinj hA R hc hr S t reg hm he) :=
  quotientCongr _ _ (supportFiberEquiv hp hA R hc t S) (fun x y =>
    (fiberRel_iff hp hA R hc t S x y).trans
      (ActualTupleSector.actualSetoid_iff hp hinj hA R hc hr S t reg hm he _ _).symm)

include hinj hr reg hm he in
theorem regular_private_card (hprivate : ∀ i r r', i∈S r → i∈S r' → r=r') :
    Nat.card (SFQuot hp hA R hc t S) = 1 :=
  (Nat.card_congr (regularFiberQuotEquiv hp hinj hA R hc hr t S reg hm he)).trans
    (ActualTupleSector.regular_no_shared_card hp hinj hA R hc hr S t reg hm he hprivate)

include hinj hr reg hm he in
theorem regular_pair_card (i0 : Fin 6) (r0 r1 : F5Row) (rn : r0 ≠ r1)
    (hshared : ∀ r, i0∈S r ↔ r=r0 ∨ r=r1)
    (hprivate : ∀ i, i ≠ i0 → ∀ r r', i∈S r → i∈S r' → r=r') :
    Nat.card (SFQuot hp hA R hc t S) =
      (p i0-1) / Nat.lcm (orderOf (R r0 : ZMod (p i0))) (orderOf (R r1 : ZMod (p i0))) :=
  (Nat.card_congr (regularFiberQuotEquiv hp hinj hA R hc hr t S reg hm he)).trans
    (ActualTupleSector.regular_shared_prime_card hp hinj hA R hc hr S t reg hm he i0 r0 r1 rn hshared hprivate)

def exceptionalFiberEquiv (hS : S .row1={0}) :
    QuotientFiberCount.Fiber (supportLabel hp hA R hc t) S ≃
      ActualExceptionalSector.Actual hp hA (hc .row1) (hc .row2) (hc .row3)
        (S .row2) (S .row3) (t .row1) (t .row2) (t .row3) where
  toFun x := (⟨x.1 .row1,(congrFun x.2 .row1).trans hS⟩,
    ⟨x.1 .row2,congrFun x.2 .row2⟩,⟨x.1 .row3,congrFun x.2 .row3⟩)
  invFun x := ⟨fun r => match r with
    | .row1 => x.1.1
    | .row2 => x.2.1.1
    | .row3 => x.2.2.1, funext (fun r => by
      cases r
      · exact x.1.2.trans hS.symm
      · exact x.2.1.2
      · exact x.2.2.2)⟩
  left_inv x := by
    apply Subtype.ext
    funext r
    cases r <;> rfl
  right_inv x := rfl

theorem exceptional_rel_iff (hS : S .row1={0})
    (x y : QuotientFiberCount.Fiber (supportLabel hp hA R hc t) S) :
    (QuotientFiberCount.fiberSetoid (orbitSetoid (A:=A) R t) (supportLabel hp hA R hc t) S).r x y ↔
      ActualExceptionalSector.actualRel hp hA (hc .row1) (hc .row2) (hc .row3)
        (S .row2) (S .row3) (t .row1) (t .row2) (t .row3)
        (exceptionalFiberEquiv hp hA R hc t S hS x) (exceptionalFiberEquiv hp hA R hc t S hS y) := by
  rw [show (QuotientFiberCount.fiberSetoid (orbitSetoid (A:=A) R t) (supportLabel hp hA R hc t) S).r x y =
      orbitRel R t x.1 y.1 from rfl]
  rw [rel_iff_unit]
  unfold ActualExceptionalSector.actualRel
  apply exists_congr
  intro u
  constructor
  · intro h
    exact ⟨h .row1,h .row2,h .row3⟩
  · rintro ⟨h1,h2,h3⟩ r
    cases r
    · exact h1
    · exact h2
    · exact h3

variable (regs2 : t .row2=.inl 0 ∨ S .row2=∅) (regs3 : t .row3=.inl 0 ∨ S .row3=∅)
variable (m2 : supportCode (S .row2)∈F5Row.row2.supports)
variable (m3 : supportCode (S .row3)∈F5Row.row3.supports)
variable (h02 : (0 : Fin 6)∉S .row2) (h03 : (0 : Fin 6)∉S .row3)
variable (hd : Disjoint (S .row2) (S .row3))

include hinj hr regs2 regs3 m2 m3 h02 h03 hd in
theorem exceptional_nonelt_card (hS : S .row1={0}) (hs : Squarefree A)
    (ha : Kourovka1599.A5.LocalDegreeTwo.active (t .row1)) :
    Nat.card (SFQuot hp hA R hc t S)=1 := by
  have hne := SupportTagWeights.active_not_elem (t .row1) ha
  let sx := QuotientFiberCount.fiberSetoid (orbitSetoid (A:=A) R t) (supportLabel hp hA R hc t) S
  let sy := ActualExceptionalSector.noneltSetoid hp hA (hc .row1) (hc .row2) (hc .row3)
    (S .row2) (S .row3) (t .row1) (t .row2) (t .row3)
  let e := exceptionalFiberEquiv hp hA R hc t S hS
  have hrel : ∀ x y, sx.r x y ↔ sy.r (e x) (e y) := fun x y =>
    (exceptional_rel_iff hp hA R hc t S hS x y).trans
      (ActualExceptionalSector.noneltSetoid_iff hp hinj hA (hc .row1) (hc .row2) (hc .row3)
        (hr .row1) (hr .row2) (hr .row3) (S .row2) (S .row3) (t .row1) (t .row2) (t .row3)
        m2 m3 regs2 regs3 h02 h03 hd hs hne _ _).symm
  rw [Nat.card_congr (quotientCongr sx sy e hrel)]
  exact ActualExceptionalSector.nonelt_card hp hinj hA (hc .row1) (hc .row2) (hc .row3)
    (hr .row1) (hr .row2) (hr .row3) (S .row2) (S .row3) (t .row1) (t .row2) (t .row3)
    m2 m3 regs2 regs3 hs ha

def elemTags (i2 i3 : Tag) : F5Row → Tag
  | .row1 => .inl 0
  | .row2 => i2
  | .row3 => i3

include hinj hr m2 m3 h02 h03 hd in
theorem exceptional_elem_card_aux (i2 i3 : Tag)
    (r2 : i2=.inl 0 ∨ S .row2=∅) (r3 : i3=.inl 0 ∨ S .row3=∅)
    (hS : S .row1={0}) (a : ℕ) (ha : 0<a) (hpa : p 0=4*a+1) :
    Nat.card (SFQuot hp hA R hc (elemTags i2 i3) S)=a+2 := by
  let sx := QuotientFiberCount.fiberSetoid (orbitSetoid (A:=A) R (elemTags i2 i3))
    (supportLabel hp hA R hc (elemTags i2 i3)) S
  let sy := ActualExceptionalSector.elemSetoid hp hinj hA (hc .row1) (hc .row2) (hc .row3)
    (hr .row1) (S .row2) (S .row3) i2 i3 r2 r3
  let e := exceptionalFiberEquiv hp hA R hc (elemTags i2 i3) S hS
  have hrel : ∀ x y, sx.r x y ↔ sy.r (e x) (e y) := fun x y =>
    (exceptional_rel_iff hp hA R hc (elemTags i2 i3) S hS x y).trans
      (ActualExceptionalSector.elemSetoid_iff hp hinj hA (hc .row1) (hc .row2) (hc .row3)
        (hr .row1) (hr .row2) (hr .row3) (S .row2) (S .row3) i2 i3
        m2 m3 r2 r3 h02 h03 hd _ _).symm
  rw [Nat.card_congr (quotientCongr sx sy e hrel)]
  exact ActualExceptionalSector.elem_card hp hinj hA (hc .row1) (hc .row2) (hc .row3)
    (hr .row1) (hr .row2) (hr .row3) (S .row2) (S .row3) i2 i3 m2 m3 r2 r3 a ha hpa

include hinj hr regs2 regs3 m2 m3 h02 h03 hd in
theorem exceptional_elem_card (hS : S .row1={0}) (ht : t .row1=.inl 0)
    (a : ℕ) (ha : 0<a) (hpa : p 0=4*a+1) :
    Nat.card (SFQuot hp hA R hc t S)=a+2 := by
  have ht' : t=elemTags (t .row2) (t .row3) := by
    funext r
    cases r
    · exact ht
    · rfl
    · rfl
  conv_lhs => rw [ht']
  exact exceptional_elem_card_aux hp hinj hA R hc hr S m2 m3 h02 h03 hd (t .row2) (t .row3)
    regs2 regs3 hS a ha hpa

#print axioms exceptional_elem_card
#print axioms exceptional_nonelt_card
#print axioms regular_private_card
#print axioms regular_pair_card
#print axioms orbitSetoid
#print axioms support_inv
#print axioms supportFiberEquiv
#print axioms fiberRel_iff
#print axioms no_disallowed_fiber
end Kourovka.A8.ActualActionOrbit
