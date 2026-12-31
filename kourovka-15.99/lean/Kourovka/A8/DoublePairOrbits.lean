import Kourovka.F5DegreeTwoOrbit

/-! Translation orbits of actual two-element multisets (with
multiplicities) are the disjoint union of orbits of distinct pairs
and repeated labels. This closes the repeated vs. distinct split. -/
noncomputable section
namespace Kourovka.A8.DoublePairOrbits
open F5DegreeTwoOrbit
open scoped Pointwise
variable {H : Type*} [AddCommGroup H] [DecidableEq H]

abbrev Double (H : Type*) := {m : Multiset H // m.card = 2}

def distinctMap (s : TwoSubsets H) : Double H :=
  ⟨s.1.val,s.2⟩

def repeatedMap (a : H) : Double H :=
  ⟨{a,a},rfl⟩

theorem distinctMap_inj : Function.Injective (distinctMap (H:=H)) := by
  intro s t h
  exact Subtype.ext (Finset.val_injective (congrArg Subtype.val h))

theorem repeatedMap_inj : Function.Injective (repeatedMap (H:=H)) := by
  intro a b h
  have hh : (a : H) ∈ (repeatedMap b).1 := by rw [← h]; simp [repeatedMap]
  simpa [repeatedMap] using hh

theorem distinctMap_ne_repeatedMap (s : TwoSubsets H) (a : H) :
    distinctMap s ≠ repeatedMap a := by
  intro h
  have hn : (distinctMap s).1.Nodup := s.1.nodup
  rw [h] at hn
  simp [repeatedMap] at hn

theorem double_cases (m : Double H) :
    (∃ s, distinctMap s = m) ∨ ∃ a, repeatedMap a = m := by
  obtain ⟨a,b,hab⟩ := Multiset.card_eq_two.mp m.2
  by_cases h : a=b
  · right
    subst b
    exact ⟨a,Subtype.ext hab.symm⟩
  · left
    have hn : m.1.Nodup := by rw [hab]; simp [h]
    exact ⟨⟨⟨m.1,hn⟩,m.2⟩,rfl⟩

instance : AddAction H (Double H) where
  vadd g m := ⟨m.1.map (fun a => g+a),by rw [Multiset.card_map,m.2]⟩
  zero_vadd m := by
    apply Subtype.ext
    change m.1.map (fun a => 0+a) = m.1
    simp
  add_vadd g h m := by
    apply Subtype.ext
    change m.1.map (fun a => (g+h)+a) = (m.1.map (fun a => h+a)).map (fun a => g+a)
    simp [Multiset.map_map,Function.comp_def,add_assoc]

theorem repeatedMap_vadd (g a : H) :
    repeatedMap (g +ᵥ a) = g +ᵥ repeatedMap a := by
  apply Subtype.ext
  change ({g+a,g+a} : Multiset H) = ({a,a} : Multiset H).map (fun b => g+b)
  simp

theorem distinctMap_vadd (g : H) (s : TwoSubsets H) :
    distinctMap (g +ᵥ s) = g +ᵥ distinctMap s := by
  apply Subtype.ext
  change (g +ᵥ s.1 : Finset H).val = s.1.val.map (fun a => g+a)
  apply (Multiset.Nodup.ext (g +ᵥ s.1 : Finset H).nodup
    (s.1.nodup.map (fun _ _ h => add_left_cancel h))).mpr
  intro x
  simp [Finset.mem_vadd_finset]

abbrev DoubleOrbits (H : Type*) [AddCommGroup H] [DecidableEq H] :=
  Quotient (AddAction.orbitRel H (Double H))

def doubleOrbitMap : PairOrbits H ⊕ RegularOrbits H → DoubleOrbits H :=
  Sum.elim
    (Quotient.map distinctMap (fun s t ⟨a,h⟩ => ⟨a,(distinctMap_vadd a t).symm.trans (congrArg distinctMap h)⟩))
    (Quotient.map repeatedMap (fun s t ⟨a,h⟩ => ⟨a,(repeatedMap_vadd a t).symm.trans (congrArg repeatedMap h)⟩))

def doubleOrbitEquiv : PairOrbits H ⊕ RegularOrbits H ≃ DoubleOrbits H := by
  refine Equiv.ofBijective doubleOrbitMap ⟨?_,?_⟩
  · rintro (s|s) (t|t) h
    · congr 1
      refine Quotient.inductionOn₂ s t ?_ h
      intro a b h'
      obtain ⟨g,hg⟩ := Quotient.exact h'
      apply Quotient.sound
      exact ⟨g,distinctMap_inj ((distinctMap_vadd g b).trans hg)⟩
    · exfalso
      refine Quotient.inductionOn₂ s t ?_ h
      intro a b h'
      obtain ⟨g,hg⟩ := Quotient.exact h'
      exact distinctMap_ne_repeatedMap a (g +ᵥ b) (hg.symm.trans (repeatedMap_vadd g b).symm)
    · exfalso
      refine Quotient.inductionOn₂ s t ?_ h
      intro a b h'
      obtain ⟨g,hg⟩ := Quotient.exact h'
      exact distinctMap_ne_repeatedMap (g +ᵥ b) a ((distinctMap_vadd g b).trans hg)
    · congr 1
      refine Quotient.inductionOn₂ s t ?_ h
      intro a b h'
      obtain ⟨g,hg⟩ := Quotient.exact h'
      apply Quotient.sound
      exact ⟨g,repeatedMap_inj ((repeatedMap_vadd g b).trans hg)⟩
  · intro q
    refine Quotient.inductionOn q ?_
    intro m
    rcases double_cases m with ⟨s,rfl⟩|⟨a,rfl⟩
    · exact ⟨Sum.inl (Quotient.mk _ s),rfl⟩
    · exact ⟨Sum.inr (Quotient.mk _ a),rfl⟩

theorem card_double_orbits [Finite H] [IsAddCyclic H] {a : ℕ}
    (ha : 0 < a) (hcard : Nat.card H = 2*a) :
    Nat.card (DoubleOrbits H) = a+1 := by
  rw [← Nat.card_congr doubleOrbitEquiv,Nat.card_sum,card_pair_orbits ha hcard,card_regular_orbits]

#print axioms doubleOrbitEquiv
#print axioms card_double_orbits
end Kourovka.A8.DoublePairOrbits
