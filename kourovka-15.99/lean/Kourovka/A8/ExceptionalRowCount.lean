import Kourovka.A8.ExceptionalRow

/-! Cardinality of the actual row1 singleton-zero elementary sector
under actor units: a+2, including one moving and repeated moving blocks. -/
noncomputable section
namespace Kourovka.A8.ExceptionalRowCount

open ExceptionalRow DoublePairOrbits F5DegreeTwoOrbit SingletonFactorLabel
open RowShapes
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ i, (p i).Prime)
variable (hinj : Function.Injective p) (hA : A = ∏ i, p i) (hc : Nat.Coprime R A)
variable (hr : RowOrderHyp .row1 R p)

theorem translate_zero (z : ExcLabels hA hc) :
    translate hA hc 0 z = z := by
  cases z with
  | inl v =>
    change Sum.inl (0+v) = Sum.inl v
    exact congrArg Sum.inl (zero_add v)
  | inr v =>
    change Sum.inr ((0 : H hA hc) +ᵥ v) = Sum.inr v
    apply congrArg Sum.inr
    apply Subtype.ext
    change v.1.map (fun z => (0 : H hA hc)+z) = v.1
    have hh : (fun z : H hA hc => (0 : H hA hc)+z) = id := funext (fun z => zero_add z)
    rw [hh,Multiset.map_id]

theorem translate_add (a b : H hA hc) (z : ExcLabels hA hc) :
    translate hA hc (a+b) z = translate hA hc a (translate hA hc b z) := by
  cases z with
  | inl v =>
    change Sum.inl ((a+b)+v) = Sum.inl (a+(b+v))
    exact congrArg Sum.inl (add_assoc a b v)
  | inr v =>
    change Sum.inr ((a+b) +ᵥ v) = Sum.inr (a +ᵥ (b +ᵥ v))
    apply congrArg Sum.inr
    apply Subtype.ext
    change v.1.map (fun z => (a+b)+z) = (v.1.map (fun z => b+z)).map (fun z => a+z)
    rw [Multiset.map_map]
    congr 1
    funext z
    exact add_assoc a b z

def labelSetoid : Setoid (ExcLabels hA hc) where
  r x y := ∃ a : H hA hc, translate hA hc a y = x
  iseqv := by
    refine ⟨fun z => ⟨0,translate_zero hA hc z⟩,?_,?_⟩
    · rintro x y ⟨a,ha⟩
      refine ⟨-a,?_⟩
      rw [← ha,← translate_add]
      have hn : (-a + a : H hA hc)=0 := neg_add_cancel a
      rw [hn,translate_zero]
    · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by rw [translate_add,hb,ha]⟩

def actualSetoid : Setoid (Exc hp hA hc) :=
  Setoid.comap (excEquiv hp hinj hA hc hr).symm (labelSetoid hA hc)

theorem actualSetoid_iff (x y : Exc hp hA hc) :
    (actualSetoid hp hinj hA hc hr).r x y ↔ actualRel hp hA hc x y := by
  obtain ⟨v,rfl⟩ := (excEquiv hp hinj hA hc hr).surjective x
  obtain ⟨w,rfl⟩ := (excEquiv hp hinj hA hc hr).surjective y
  change (labelSetoid hA hc).r ((excEquiv hp hinj hA hc hr).symm ((excEquiv hp hinj hA hc hr) v))
    ((excEquiv hp hinj hA hc hr).symm ((excEquiv hp hinj hA hc hr) w)) ↔ _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact (actualRel_excMap_iff hp hinj hA hc hr v w).symm

def actualQuotEquiv : Quotient (labelSetoid hA hc) ≃
    Quotient (actualSetoid hp hinj hA hc hr) := by
  let e := excEquiv hp hinj hA hc hr
  refine ⟨Quotient.map e ?_,Quotient.map e.symm ?_,?_,?_⟩
  · intro x y h
    change (labelSetoid hA hc).r (e.symm (e x)) (e.symm (e y))
    simpa only [Equiv.symm_apply_apply] using h
  · intro x y h
    exact h
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk (labelSetoid hA hc)) (e.symm_apply_apply x)
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk (actualSetoid hp hinj hA hc hr)) (e.apply_symm_apply x)

def labelOrbitMap :
    RegularOrbits (H hA hc) ⊕ DoubleOrbits (H hA hc) → Quotient (labelSetoid hA hc) :=
  Sum.elim
    (Quotient.map Sum.inl (fun _ _ ⟨a,h⟩ => ⟨a,congrArg Sum.inl h⟩))
    (Quotient.map Sum.inr (fun _ _ ⟨a,h⟩ => ⟨a,congrArg Sum.inr h⟩))

def labelOrbitEquiv :
    RegularOrbits (H hA hc) ⊕ DoubleOrbits (H hA hc) ≃ Quotient (labelSetoid hA hc) := by
  refine Equiv.ofBijective (labelOrbitMap hA hc) ⟨?_,?_⟩
  · rintro (s|s) (t|t) h
    · congr 1
      refine Quotient.inductionOn₂ s t ?_ h
      intro x y h'
      obtain ⟨a,ha⟩ := Quotient.exact h'
      exact Quotient.sound ⟨a,Sum.inl.inj ha⟩
    · exfalso
      refine Quotient.inductionOn₂ s t ?_ h
      intro x y h'
      obtain ⟨a,ha⟩ := Quotient.exact h'
      cases ha
    · exfalso
      refine Quotient.inductionOn₂ s t ?_ h
      intro x y h'
      obtain ⟨a,ha⟩ := Quotient.exact h'
      cases ha
    · congr 1
      refine Quotient.inductionOn₂ s t ?_ h
      intro x y h'
      obtain ⟨a,ha⟩ := Quotient.exact h'
      exact Quotient.sound ⟨a,Sum.inr.inj ha⟩
  · intro q
    refine Quotient.inductionOn q ?_
    rintro (a|m)
    · exact ⟨Sum.inl (Quotient.mk _ a),rfl⟩
    · exact ⟨Sum.inr (Quotient.mk _ m),rfl⟩

theorem actual_card (a : ℕ) (ha : 0<a) (hpa : p 0=4*a+1) :
    Nat.card (Quotient (actualSetoid hp hinj hA hc hr)) = a+2 := by
  letI : Fact (p 0).Prime := ⟨hp 0⟩
  letI : NeZero (p 0) := ⟨(hp 0).ne_zero⟩
  have horder : orderOf (R : ZMod (p 0)) = 2 :=
    (rowOrderHyp_row1_iff R p).1 hr |>.1
  obtain ⟨hcyc,hcard⟩ := label_cyclic_card hp hA hc 0 a horder hpa
  letI : IsAddCyclic (H hA hc) := hcyc
  have hcard' : Nat.card (H hA hc) = 2*a := hcard
  letI : Finite (H hA hc) := Nat.finite_of_card_ne_zero (by rw [hcard']; omega)
  have hd := card_double_orbits ha hcard'
  letI : Finite (DoubleOrbits (H hA hc)) := Nat.finite_of_card_ne_zero (by rw [hd]; omega)
  rw [← Nat.card_congr (actualQuotEquiv hp hinj hA hc hr),
    ← Nat.card_congr (labelOrbitEquiv hA hc),Nat.card_sum,
    card_regular_orbits,card_double_orbits ha hcard']
  omega

#print axioms actualSetoid_iff
#print axioms actualQuotEquiv
#print axioms labelOrbitEquiv
#print axioms actual_card
end Kourovka.A8.ExceptionalRowCount
