import Kourovka.A8.DiagonalRatio

/-! Raw coordinate labels on a support table. Private actor coordinates can
be solved independently even after the shifts for the shared coordinate are chosen. -/
noncomputable section
namespace Kourovka.A8.DiagonalIncidence
open DiagonalRatio
variable {Row I : Type*} [DecidableEq Row] [DecidableEq I]
variable (U : I → Type*) [∀ i, CommGroup (U i)]
variable (active : Row → I → Prop) (step : ∀ r : Row, ∀ i : I, U i)

abbrev Labels := ∀ r : Row, ∀ i : I, U i

def Rel (t s : Labels U (Row:=Row)) : Prop :=
  ∃ (b : ∀ i, U i) (k : Row → ℤ), ∀ r i, active r i →
    t r i = b i * (step r i)^k r * s r i

theorem no_shared (t s : Labels U (Row:=Row))
    (hu : ∀ i r r', active r i → active r' i → r=r') :
    Rel U active step t s := by
  classical
  let b : ∀ i, U i := fun i =>
    if h : ∃ r, active r i then t h.choose i / s h.choose i else 1
  refine ⟨b,fun _ => 0,?_⟩
  intro r i hr
  have h : ∃ r, active r i := ⟨r,hr⟩
  have hrow : h.choose = r := hu i _ _ h.choose_spec hr
  simp [b,dif_pos h,hrow,div_eq_mul_inv,mul_assoc]

theorem single_shared_iff (t s : Labels U (Row:=Row))
    (i0 : I) (r0 r1 : Row) (rn : r0 ≠ r1)
    (hshared : ∀ r, active r i0 ↔ r=r0 ∨ r=r1)
    (hprivate : ∀ i, i ≠ i0 → ∀ r r', active r i → active r' i → r=r') :
    Rel U active step t s ↔
      ratio (step r0 i0) (step r1 i0) (t r0 i0,t r1 i0) =
        ratio (step r0 i0) (step r1 i0) (s r0 i0,s r1 i0) := by
  classical
  rw [←rawRel_iff_ratio]
  constructor
  · rintro ⟨b,k,h⟩
    exact ⟨b i0,k r0,k r1,h r0 i0 ((hshared r0).mpr (Or.inl rfl)),
      h r1 i0 ((hshared r1).mpr (Or.inr rfl))⟩
  · rintro ⟨u,k0,k1,h0,h1⟩
    let k : Row → ℤ := fun r => if r=r0 then k0 else if r=r1 then k1 else 0
    let b : ∀ i, U i := fun i =>
      if hi : i=i0 then hi.symm ▸ u
      else if h : ∃ r, active r i then
        t h.choose i / ((step h.choose i)^(k h.choose) * s h.choose i) else 1
    refine ⟨b,k,?_⟩
    intro r i hr
    by_cases hi : i=i0
    · subst i
      rcases (hshared r).mp hr with rfl|rfl
      · simpa [b,k] using h0
      · simpa [b,k,Ne.symm rn] using h1
    · have h : ∃ r, active r i := ⟨r,hr⟩
      have hrow : h.choose = r := hprivate i hi _ _ h.choose_spec hr
      simp [b,hi,dif_pos h,hrow,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

def noSharedSetoid (hu : ∀ i r r', active r i → active r' i → r=r') :
    Setoid (Labels U (Row:=Row)) where
  r := Rel U active step
  iseqv := ⟨fun t => no_shared U active step t t hu,
    fun {_ _} _ => no_shared U active step _ _ hu,
    fun {_ _ _} _ _ => no_shared U active step _ _ hu⟩

def noSharedEquiv (hu : ∀ i r r', active r i → active r' i → r=r') :
    Quotient (noSharedSetoid U active step hu) ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := Quotient.mk _ (fun _ _ => 1)
  left_inv q := by
    induction q using Quotient.inductionOn
    exact Quotient.sound (no_shared U active step _ _ hu)
  right_inv _ := rfl

def sharedLabel (i0 : I) (r0 r1 : Row) (t : Labels U (Row:=Row)) :
    U i0 ⧸ J (step r0 i0) (step r1 i0) :=
  ratio (step r0 i0) (step r1 i0) (t r0 i0,t r1 i0)

def sharedSetoid (i0 : I) (r0 r1 : Row) : Setoid (Labels U (Row:=Row)) :=
  Setoid.ker (sharedLabel U step i0 r0 r1)

theorem sharedSetoid_iff (t s : Labels U (Row:=Row))
    (i0 : I) (r0 r1 : Row) (rn : r0 ≠ r1)
    (hshared : ∀ r, active r i0 ↔ r=r0 ∨ r=r1)
    (hprivate : ∀ i, i ≠ i0 → ∀ r r', active r i → active r' i → r=r') :
    (sharedSetoid U step i0 r0 r1).r t s ↔ Rel U active step t s :=
  (single_shared_iff U active step t s i0 r0 r1 rn hshared hprivate).symm

def sharedEquiv (i0 : I) (r0 r1 : Row) (rn : r0 ≠ r1) :
    Quotient (sharedSetoid U step i0 r0 r1) ≃ U i0 ⧸ J (step r0 i0) (step r1 i0) := by
  classical
  let f : Quotient (sharedSetoid U step i0 r0 r1) → U i0 ⧸ J (step r0 i0) (step r1 i0) :=
    Quotient.lift (sharedLabel U step i0 r0 r1) fun _ _ h => h
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro t s h
    refine Quotient.inductionOn₂ t s (fun _ _ h => Quotient.sound h) h
  · intro v
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective v
    let t : Labels U (Row:=Row) := fun r i =>
      if hi : i=i0 then hi.symm ▸ (if r=r1 then u else 1) else 1
    refine ⟨Quotient.mk _ t,?_⟩
    change (QuotientGroup.mk (t r1 i0 / t r0 i0) : U i0 ⧸ J (step r0 i0) (step r1 i0)) =
      QuotientGroup.mk u
    simp [t,rn]

theorem shared_card (i0 : I) (r0 r1 : Row) (rn : r0 ≠ r1)
    [Finite (U i0)] [IsCyclic (U i0)] :
    Nat.card (Quotient (sharedSetoid U step i0 r0 r1)) =
      Nat.card (U i0) / Nat.lcm (orderOf (step r0 i0)) (orderOf (step r1 i0)) := by
  rw [Nat.card_congr (sharedEquiv U step i0 r0 r1 rn),←join_card,
    Subgroup.card_eq_card_quotient_mul_card_subgroup (J (step r0 i0) (step r1 i0)),
    Nat.mul_div_cancel _ Nat.card_pos]

#print axioms noSharedEquiv
#print axioms sharedSetoid_iff
#print axioms sharedEquiv
#print axioms shared_card
#print axioms no_shared
#print axioms single_shared_iff
end Kourovka.A8.DiagonalIncidence
