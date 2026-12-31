import Kourovka.A8.SingletonFactorLabel
import Kourovka.A8.DoublePairOrbits

/-! Actual row1 support {0} sector as a disjoint union of one moving
factor and a genuine two-element multiset of labels. This identification
is equivariant under the actual actor unit. -/
noncomputable section
namespace Kourovka.A8.ExceptionalRow
open Kourovka1599.RootCoordinates FactorSupport FactorLabelTransport RowShapes
open SimpleSplit BlockInvariant PaddedFactor PaddedSector RootBlockLink
open SingletonFactorLabel DoublePairOrbits F5DegreeTwoOrbit
open scoped BigOperators Pointwise
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ i, (p i).Prime)
variable (hinj : Function.Injective p) (hA : A = ∏ i, p i) (hc : Nat.Coprime R A)
variable (hr : RowOrderHyp .row1 R p)

abbrev H := Additive (LabelQuot hA hc 0)
abbrev Exc := PaddedSector.Multi hp hA hc ({0} : Finset (Fin 6))
abbrev ExcLabels := H hA hc ⊕ Double (H hA hc)

def mapFactor (v : H hA hc) : Divisor (ZMod R) A :=
  (labelEquiv hp hinj hA hc 0 v.toMul).1

theorem mapFactor_injective : Function.Injective (mapFactor hp hinj hA hc) := by
  intro u v h
  exact (labelEquiv hp hinj hA hc 0).injective (Subtype.ext h)

theorem mapFactor_support (v : H hA hc) :
    factorSupport hc hp hA (mapFactor hp hinj hA hc v) = {0} :=
  (labelEquiv hp hinj hA hc 0 v.toMul).2

include hr in
theorem mapFactor_degree (v : H hA hc) :
    (mapFactor hp hinj hA hc v).1.natDegree = 2 :=
  (natDegree_eq_two_iff hc hp hinj hA hr _).mpr ⟨rfl,mapFactor_support hp hinj hA hc v⟩

theorem mapFactor_surj (f : Divisor (ZMod R) A)
    (hs : factorSupport hc hp hA f = {0}) :
    ∃ v : H hA hc, mapFactor hp hinj hA hc v = f := by
  let x : SingletonFactorLabel.Single hp hA hc 0 := ⟨f,hs⟩
  refine ⟨Additive.ofMul ((labelEquiv hp hinj hA hc 0).symm x),?_⟩
  exact congrArg Subtype.val ((labelEquiv hp hinj hA hc 0).apply_symm_apply x)

def singleMap (v : H hA hc) : Exc hp hA hc :=
  padMap hp hinj hA hc .row1 {0} hr
    (by rw [supportCode_singleton_zero]; exact singleton_zero_mem_row1_supports)
    ⟨mapFactor hp hinj hA hc v,mapFactor_support hp hinj hA hc v⟩

def doubleMap (m : Double (H hA hc)) : Exc hp hA hc := by
  refine ⟨⟨m.1.map (mapFactor hp hinj hA hc),?_⟩,?_⟩
  · obtain ⟨v,w,hm⟩ := Multiset.card_eq_two.mp m.2
    rw [hm]
    simp [multisetDim,mapFactor_degree hp hinj hA hc hr]
  · change multiSupport hp hA hc (m.1.map (mapFactor hp hinj hA hc)) = {0}
    obtain ⟨v,w,hm⟩ := Multiset.card_eq_two.mp m.2
    rw [hm]
    change multiSupport hp hA hc ([mapFactor hp hinj hA hc v,mapFactor hp hinj hA hc w] : Multiset (Divisor (ZMod R) A)) = {0}
    simp only [multiSupport_coe,totalSupport_cons,totalSupport_nil,mapFactor_support,
      Finset.union_empty,Finset.union_idempotent]

theorem singleMap_card (v : H hA hc) :
    (singleMap hp hinj hA hc hr v).1.1.card = 3 := by
  change (pad (mapFactor hp hinj hA hc v) : Multiset (Divisor (ZMod R) A)).card = 3
  rw [Multiset.coe_card,pad,List.length_cons,List.length_replicate,mapFactor_degree hp hinj hA hc hr]

theorem doubleMap_card (m : Double (H hA hc)) :
    (doubleMap hp hinj hA hc hr m).1.1.card = 2 := by
  change (m.1.map (mapFactor hp hinj hA hc)).card = 2
  rw [Multiset.card_map,m.2]

theorem singleMap_inj : Function.Injective (singleMap hp hinj hA hc hr) := by
  intro v w h
  apply mapFactor_injective hp hinj hA hc
  have h' := padMap_injective hp hinj hA hc .row1 {0} hr
    (by rw [supportCode_singleton_zero]; exact singleton_zero_mem_row1_supports) h
  exact congrArg Subtype.val h'

theorem doubleMap_inj : Function.Injective (doubleMap hp hinj hA hc hr) := by
  intro v w h
  apply Subtype.ext
  apply Multiset.map_injective (mapFactor_injective hp hinj hA hc)
  exact congrArg (fun a : Exc hp hA hc => a.1.1) h

def excMap (s : ExcLabels hA hc) : Exc hp hA hc :=
  Sum.elim (singleMap hp hinj hA hc hr) (doubleMap hp hinj hA hc hr) s

theorem excMap_bijective : Function.Bijective (excMap hp hinj hA hc hr) := by
  constructor
  · rintro (v|v) (w|w) h
    · exact congrArg Sum.inl (singleMap_inj hp hinj hA hc hr h)
    · have hv := congrArg (fun m : Exc hp hA hc => m.1.1.card) h
      rw [show excMap hp hinj hA hc hr (Sum.inl v) = singleMap hp hinj hA hc hr v from rfl,
          show excMap hp hinj hA hc hr (Sum.inr w) = doubleMap hp hinj hA hc hr w from rfl,
          singleMap_card,doubleMap_card] at hv
      omega
    · have hv := congrArg (fun m : Exc hp hA hc => m.1.1.card) h
      rw [show excMap hp hinj hA hc hr (Sum.inr v) = doubleMap hp hinj hA hc hr v from rfl,
          show excMap hp hinj hA hc hr (Sum.inl w) = singleMap hp hinj hA hc hr w from rfl,
          doubleMap_card,singleMap_card] at hv
      omega
    · exact congrArg Sum.inr (doubleMap_inj hp hinj hA hc hr h)
  · rintro ⟨⟨m,hd⟩,hs⟩
    obtain ⟨L,rfl⟩ := Quotient.exists_rep m
    change multisetDim (L : Multiset (Divisor (ZMod R) A)) = 4 at hd
    change multiSupport hp hA hc (L : Multiset (Divisor (ZMod R) A)) = {0} at hs
    rw [multisetDim_coe] at hd
    rw [multiSupport_coe] at hs
    rcases rowShape_of_blockDim_eq_four hc hp hinj hA hr hd with h0 | ⟨f,_,_,hf⟩ | ⟨_,f,g,hsf,hsg,_,_,hfg⟩
    · have hy := hs
      rw [totalSupport_perm hc hp hA h0] at hy
      have h4 : [trivialDivisor R A,trivialDivisor R A,trivialDivisor R A,trivialDivisor R A] =
        List.replicate 4 (trivialDivisor R A) := rfl
      rw [h4,totalSupport_replicate_trivialDivisor] at hy
      simp at hy
    · change L.Perm (pad f) at hf
      have hfs : factorSupport hc hp hA f = {0} := by
        rw [← pad_support hp hA hc,← totalSupport_perm hc hp hA hf,hs]
      obtain ⟨v,hv⟩ := mapFactor_surj hp hinj hA hc f hfs
      refine ⟨Sum.inl v,Subtype.ext (Subtype.ext ?_)⟩
      change (pad (mapFactor hp hinj hA hc v) : Multiset (Divisor (ZMod R) A)) = (L : Multiset (Divisor (ZMod R) A))
      rw [hv]
      exact Multiset.coe_eq_coe.mpr hf.symm
    · obtain ⟨v,hv⟩ := mapFactor_surj hp hinj hA hc f hsf
      obtain ⟨w,hw⟩ := mapFactor_surj hp hinj hA hc g hsg
      refine ⟨Sum.inr ⟨{v,w},rfl⟩,Subtype.ext (Subtype.ext ?_)⟩
      change ({v,w} : Multiset (H hA hc)).map (mapFactor hp hinj hA hc) = (L : Multiset (Divisor (ZMod R) A))
      change ((v ::ₘ ({w} : Multiset (H hA hc))).map (mapFactor hp hinj hA hc)) =
        (L : Multiset (Divisor (ZMod R) A))
      rw [Multiset.map_cons,Multiset.map_singleton,hv,hw]
      exact Multiset.coe_eq_coe.mpr hfg.symm

def excEquiv : ExcLabels hA hc ≃ Exc hp hA hc :=
  Equiv.ofBijective (excMap hp hinj hA hc hr) (excMap_bijective hp hinj hA hc hr)

def actorLabel (u : (ZMod A)ˣ) : H hA hc :=
  Additive.ofMul (QuotientGroup.mk (unitLabels hA u 0))

include hp hinj in
theorem actorLabel_surj : Function.Surjective (actorLabel hA hc) := by
  intro a
  obtain ⟨v,hv⟩ := QuotientGroup.mk_surjective a.toMul
  refine ⟨actorUnit hp hinj hA (sparse 0 v),?_⟩
  have hh : unitLabels hA (actorUnit hp hinj hA (sparse 0 v)) 0 = v := by
    apply Units.ext
    rw [unitLabels_apply,actorUnit_apply,sparse_self]
  change Additive.ofMul (QuotientGroup.mk (unitLabels hA (actorUnit hp hinj hA (sparse 0 v)) 0)) = a
  rw [hh,hv]
  rfl

theorem mapFactor_power (u : (ZMod A)ˣ) (v : H hA hc) :
    unitBlockEquiv hc u (mapFactor hp hinj hA hc v) =
      mapFactor hp hinj hA hc (actorLabel hA hc u + v) :=
  labelEquiv_power hp hinj hA hc 0 u v.toMul

def translate (a : H hA hc) : ExcLabels hA hc → ExcLabels hA hc :=
  Sum.map (a+·) (a+ᵥ·)

theorem excMap_power (u : (ZMod A)ˣ) (z : ExcLabels hA hc) :
    (excMap hp hinj hA hc hr z).1.1.map (unitBlockEquiv hc u) =
      (excMap hp hinj hA hc hr (translate hA hc (actorLabel hA hc u) z)).1.1 := by
  cases z with
  | inl v =>
    change (Multiset.map (unitBlockEquiv hc u) (pad (mapFactor hp hinj hA hc v) : Multiset (Divisor (ZMod R) A))) =
      (pad (mapFactor hp hinj hA hc (actorLabel hA hc u+v)) : Multiset (Divisor (ZMod R) A))
    rw [Multiset.map_coe]
    apply congrArg (fun L : List (Divisor (ZMod R) A) => (L : Multiset (Divisor (ZMod R) A)))
    change (pad (mapFactor hp hinj hA hc v)).map (powerDivisor u) =
      pad (mapFactor hp hinj hA hc (actorLabel hA hc u+v))
    rw [pad_power hp hinj hA hc]
    exact congrArg pad (mapFactor_power hp hinj hA hc u v)
  | inr m =>
    change (m.1.map (mapFactor hp hinj hA hc)).map (unitBlockEquiv hc u) =
      (m.1.map (fun v => actorLabel hA hc u + v)).map (mapFactor hp hinj hA hc)
    rw [Multiset.map_map,Multiset.map_map]
    congr 1
    funext v
    exact mapFactor_power hp hinj hA hc u v

def actualRel (x y : Exc hp hA hc) : Prop :=
  ∃ u : (ZMod A)ˣ, y.1.1.map (unitBlockEquiv hc u) = x.1.1

theorem actualRel_excMap_iff (x y : ExcLabels hA hc) :
    actualRel hp hA hc (excMap hp hinj hA hc hr x) (excMap hp hinj hA hc hr y) ↔
      ∃ a : H hA hc, translate hA hc a y = x := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨actorLabel hA hc u, (excMap_bijective hp hinj hA hc hr).1 ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (excMap_power hp hinj hA hc hr u y).symm.trans hu
  · rintro ⟨a,ha⟩
    obtain ⟨u,hu⟩ := actorLabel_surj hp hinj hA hc a
    refine ⟨u,?_⟩
    rw [excMap_power hp hinj hA hc hr,hu,ha]

#print axioms excEquiv
#print axioms actorLabel_surj
#print axioms excMap_power
#print axioms actualRel_excMap_iff
end Kourovka.A8.ExceptionalRow
