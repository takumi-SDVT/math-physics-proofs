import Kourovka.A8.RegularActionSector

/-! Actual labelled F5 actions for the exceptional first-row support {0}.
The first-row actor is private, so one global CRT unit implements its
transport and the other two transports simultaneously. -/
noncomputable section
namespace Kourovka.A8.ActualExceptionalSector
open Kourovka1599.A5.P4Count Kourovka1599.A5.LocalDegreeTwo
open Kourovka1599.A5.F5NonElementaryOrbit
open ActorCoordinates RowShapes OperatorSector ActualRowSupport RegularActionSector
open ExceptionalTupleCount FactorLabelTransport
open scoped BigOperators
variable {p : Fin 6 → ℕ} {A R1 R2 R3 : ℕ} [NeZero A]
variable [Fact R1.Prime] [Fact R2.Prime] [Fact R3.Prime]
variable [Fact (3<R1)] [Fact (3<R2)] [Fact (3<R3)]
variable (hp : ∀ j,(p j).Prime) (hinj : Function.Injective p) (hA : A=∏ j,p j)
variable (c1 : Nat.Coprime R1 A) (c2 : Nat.Coprime R2 A) (c3 : Nat.Coprime R3 A)
variable (h1 : RowOrderHyp .row1 R1 p) (h2 : RowOrderHyp .row2 R2 p)
variable (h3 : RowOrderHyp .row3 R3 p)
variable (S2 S3 : Finset (Fin 6)) (i1 i2 i3 : Tag)
variable (m2 : supportCode S2 ∈ F5Row.row2.supports)
variable (m3 : supportCode S3 ∈ F5Row.row3.supports)
variable (reg2 : i2=.inl 0 ∨ S2=∅) (reg3 : i3=.inl 0 ∨ S3=∅)
variable (h02 : (0 : Fin 6)∉S2) (h03 : (0 : Fin 6)∉S3) (hd : Disjoint S2 S3)

abbrev Actual := Fiber hp hA c1 {0} i1 × Fiber hp hA c2 S2 i2 × Fiber hp hA c3 S3 i3

def actualRel (x y : Actual hp hA c1 c2 c3 S2 S3 i1 i2 i3) : Prop :=
  ∃ u : (ZMod A)ˣ,
    (∃ α : MulAut (model R1 i1), A3.Compatible x.1.1 y.1.1 α ((actorUnits A).symm u)) ∧
    (∃ α : MulAut (model R2 i2), A3.Compatible x.2.1.1 y.2.1.1 α ((actorUnits A).symm u)) ∧
    (∃ α : MulAut (model R3 i3), A3.Compatible x.2.2.1 y.2.2.1 α ((actorUnits A).symm u))

def toOps (x : Actual hp hA c1 c2 c3 S2 S3 (.inl 0) i2 i3) :
    ExceptionalTupleCount.Tuple hp hA c1 c2 c3 S2 S3 :=
  (regularClass hp hA c1 {0} (.inl 0) (Or.inl rfl) x.1,
   regularClass hp hA c2 S2 i2 reg2 x.2.1,
   regularClass hp hA c3 S3 i3 reg3 x.2.2)

include hinj h1 h2 h3 in
theorem toOps_surj : Function.Surjective (toOps hp hA c1 c2 c3 S2 S3 i2 i3 reg2 reg3) := by
  rintro ⟨y1,y2,y3⟩
  obtain ⟨x1,e1⟩ := regularClass_surj hp hinj hA c1 .row1 h1 {0} (.inl 0) (Or.inl rfl) y1
  obtain ⟨x2,e2⟩ := regularClass_surj hp hinj hA c2 .row2 h2 S2 i2 reg2 y2
  obtain ⟨x3,e3⟩ := regularClass_surj hp hinj hA c3 .row3 h3 S3 i3 reg3 y3
  exact ⟨(x1,x2,x3),by simp [toOps,e1,e2,e3]⟩

include hinj h1 h2 h3 in
theorem rel_iff_toOps (x y : Actual hp hA c1 c2 c3 S2 S3 (.inl 0) i2 i3) :
    actualRel hp hA c1 c2 c3 S2 S3 (.inl 0) i2 i3 x y ↔
    ExceptionalTupleCount.rel hp hA c1 c2 c3 S2 S3
      (toOps hp hA c1 c2 c3 S2 S3 i2 i3 reg2 reg3 x)
      (toOps hp hA c1 c2 c3 S2 S3 i2 i3 reg2 reg3 y) := by
  unfold actualRel ExceptionalTupleCount.rel
  apply exists_congr
  intro u
  change _ ↔ (_ ∧ _ ∧ _)
  exact and_congr
    (regularClass_rel_iff hp hinj hA c1 .row1 h1 {0} (.inl 0) (Or.inl rfl) x.1 y.1 u)
    (and_congr
      (regularClass_rel_iff hp hinj hA c2 .row2 h2 S2 i2 reg2 x.2.1 y.2.1 u)
      (regularClass_rel_iff hp hinj hA c3 .row3 h3 S3 i3 reg3 x.2.2 y.2.2 u))

def elemSetoid : Setoid (Actual hp hA c1 c2 c3 S2 S3 (.inl 0) i2 i3) :=
  Setoid.comap (toOps hp hA c1 c2 c3 S2 S3 i2 i3 reg2 reg3)
    (ExceptionalTupleCount.tupleSetoid hp hinj hA c1 c2 c3 h1 S2 S3)

include hinj h1 h2 h3 m2 m3 h02 h03 hd in
theorem elemSetoid_iff (x y : Actual hp hA c1 c2 c3 S2 S3 (.inl 0) i2 i3) :
    (elemSetoid hp hinj hA c1 c2 c3 h1 S2 S3 i2 i3 reg2 reg3).r x y ↔
    actualRel hp hA c1 c2 c3 S2 S3 (.inl 0) i2 i3 x y := by
  exact (rel_iff_first hp hinj hA c1 c2 c3 h1 h2 h3 S2 S3 m2 m3 h02 h03 hd _ _).symm.trans
    (rel_iff_toOps hp hinj hA c1 c2 c3 h1 h2 h3 S2 S3 i2 i3 reg2 reg3 x y).symm

def elemEquiv : Quotient (elemSetoid hp hinj hA c1 c2 c3 h1 S2 S3 i2 i3 reg2 reg3) ≃
    Quotient (ExceptionalTupleCount.tupleSetoid hp hinj hA c1 c2 c3 h1 S2 S3) := by
  let f : Quotient (elemSetoid hp hinj hA c1 c2 c3 h1 S2 S3 i2 i3 reg2 reg3) →
      Quotient (ExceptionalTupleCount.tupleSetoid hp hinj hA c1 c2 c3 h1 S2 S3) :=
    Quotient.map (toOps hp hA c1 c2 c3 S2 S3 i2 i3 reg2 reg3) (fun {_ _} h => h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        intro h
        apply Quotient.sound
        exact @Quotient.exact _ (ExceptionalTupleCount.tupleSetoid hp hinj hA c1 c2 c3 h1 S2 S3) _ _ h
  · intro q
    induction q using Quotient.inductionOn with
    | h y =>
      obtain ⟨x,hx⟩ := toOps_surj hp hinj hA c1 c2 c3 h1 h2 h3 S2 S3 i2 i3 reg2 reg3 y
      exact ⟨Quotient.mk _ x,congrArg (Quotient.mk _) hx⟩

include h2 h3 m2 m3 in
theorem elem_card (a : ℕ) (ha : 0<a) (hpa : p 0=4*a+1) :
    Nat.card (Quotient (elemSetoid hp hinj hA c1 c2 c3 h1 S2 S3 i2 i3 reg2 reg3)) = a+2 := by
  rw [Nat.card_congr (elemEquiv hp hinj hA c1 c2 c3 h1 h2 h3 S2 S3 i2 i3 reg2 reg3)]
  exact tuple_card hp hinj hA c1 c2 c3 h1 h2 h3 S2 S3 m2 m3 a ha hpa

include hinj h1 h2 h3 m2 m3 reg2 reg3 h02 h03 hd in
theorem nonelt_rel (hs : Squarefree A) (hne : i1≠.inl 0)
    (x y : Actual hp hA c1 c2 c3 S2 S3 i1 i2 i3) :
    actualRel hp hA c1 c2 c3 S2 S3 i1 i2 i3 x y := by
  have nx : x.1.1≠1 := by
    intro h
    have hh := (support_empty hp hinj hA c1 .row1 h1 i1 x.1.1).mpr h
    rw [x.1.2] at hh
    simp at hh
  have ny : y.1.1≠1 := by
    intro h
    have hh := (support_empty hp hinj hA c1 .row1 h1 i1 y.1.1).mpr h
    rw [y.1.2] at hh
    simp at hh
  obtain ⟨α,b,hb⟩ := row1_compatible_on_coordinate hp hA c1 hs h1 i1 hne x.1.1 y.1.1 nx ny
  obtain ⟨b2,hb2⟩ := single_transport hp hinj hA c2 .row2 S2 h2 m2 (by simp)
    (regularClass hp hA c2 S2 i2 reg2 x.2.1) (regularClass hp hA c2 S2 i2 reg2 y.2.1)
  obtain ⟨b3,hb3⟩ := single_transport hp hinj hA c3 .row3 S3 h3 m3 (by simp)
    (regularClass hp hA c3 S3 i3 reg3 x.2.2) (regularClass hp hA c3 S3 i3 reg3 y.2.2)
  let d : Labels (p:=p) := fun j => if h : j=0 then h.symm ▸ b else if j∈S2 then b2 j else b3 j
  let u := actorUnit hp hinj hA d
  have h0 : unitLabels hA u 0=b := by
    rw [unitLabels_actorUnit]
    simp [d]
  have h2' : ∀ j∈S2, d j=b2 j := by
    intro j hj
    have hn : j≠0 := fun e => h02 (e ▸ hj)
    simp [d,hn,hj]
  have h3' : ∀ j∈S3, d j=b3 j := by
    intro j hj
    have hn : j≠0 := fun e => h03 (e ▸ hj)
    have hn2 : j∉S2 := fun hj2 => Finset.disjoint_left.mp hd hj2 hj
    simp [d,hn,hn2]
  refine ⟨u,⟨α,hb u h0⟩,?_,?_⟩
  · exact (regularClass_rel_iff hp hinj hA c2 .row2 h2 S2 i2 reg2 x.2.1 y.2.1 u).mpr (hb2 d h2')
  · exact (regularClass_rel_iff hp hinj hA c3 .row3 h3 S3 i3 reg3 x.2.2 y.2.2 u).mpr (hb3 d h3')

def noneltSetoid : Setoid (Actual hp hA c1 c2 c3 S2 S3 i1 i2 i3) :=
  ⟨fun _ _ => True,fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩

include hinj h1 h2 h3 m2 m3 reg2 reg3 h02 h03 hd in
theorem noneltSetoid_iff (hs : Squarefree A) (hne : i1≠.inl 0)
    (x y : Actual hp hA c1 c2 c3 S2 S3 i1 i2 i3) :
    (noneltSetoid hp hA c1 c2 c3 S2 S3 i1 i2 i3).r x y ↔
      actualRel hp hA c1 c2 c3 S2 S3 i1 i2 i3 x y :=
  iff_of_true trivial (nonelt_rel hp hinj hA c1 c2 c3 h1 h2 h3 S2 S3 i1 i2 i3 m2 m3 reg2 reg3 h02 h03 hd hs hne x y)

include hinj h1 h2 h3 m2 m3 reg2 reg3 in
theorem nonelt_card (hs : Squarefree A) (ha : active i1) :
    Nat.card (Quotient (noneltSetoid hp hA c1 c2 c3 S2 S3 i1 i2 i3)) = 1 := by
  obtain ⟨r1,hr1⟩ := support_realize hp hinj hA c1 hs .row1 h1 {0}
    (by rw [supportCode_singleton_zero]; exact singleton_zero_mem_row1_supports) i1 (Or.inr (Or.inr ⟨rfl,rfl,ha⟩))
  obtain ⟨r2,hr2⟩ := support_realize hp hinj hA c2 hs .row2 h2 S2 m2 i2
    (reg2.elim (fun h => Or.inr (Or.inl h)) Or.inl)
  obtain ⟨r3,hr3⟩ := support_realize hp hinj hA c3 hs .row3 h3 S3 m3 i3
    (reg3.elim (fun h => Or.inr (Or.inl h)) Or.inl)
  let x : Actual hp hA c1 c2 c3 S2 S3 i1 i2 i3 := (⟨r1,hr1⟩,⟨r2,hr2⟩,⟨r3,hr3⟩)
  letI : Unique (Quotient (noneltSetoid hp hA c1 c2 c3 S2 S3 i1 i2 i3)) :=
    ⟨⟨Quotient.mk _ x⟩,fun q => Quotient.inductionOn q (fun y => Quotient.sound trivial)⟩
  exact Nat.card_unique

#print axioms elemSetoid_iff
#print axioms elem_card
#print axioms noneltSetoid_iff
#print axioms nonelt_card
end Kourovka.A8.ActualExceptionalSector
