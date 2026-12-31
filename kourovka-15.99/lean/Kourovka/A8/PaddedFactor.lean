import Kourovka.A8.RowShapes

/-! Exact padded representation of a one-moving-factor (or all-trivial)
row. This module supplies the equivariant identification of padded lists
with the simple factors themselves; the exceptional two-moving case is
not identified with a single factor. -/
noncomputable section
namespace Kourovka.A8.PaddedFactor
open Kourovka1599.RootCoordinates FactorSupport RowShapes SimpleSplit
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [NeZero A]

def pad (f : Divisor (ZMod R) A) : List (Divisor (ZMod R) A) :=
  f :: List.replicate (4-f.1.natDegree) (trivialDivisor R A)

theorem pad_perm_iff (f g : Divisor (ZMod R) A) :
    (pad f).Perm (pad g) ↔ f = g := by
  constructor
  · intro h
    by_cases hf : f=trivialDivisor R A
    · subst f
      have hg : g ∈ pad (trivialDivisor R A) := h.symm.mem_iff.mp (by simp [pad])
      simp only [pad,List.mem_cons,List.mem_replicate] at hg
      rcases hg with hg | ⟨_,hg⟩ <;> exact hg.symm
    · have hfg : f ∈ pad g := h.mem_iff.mp (by simp [pad])
      simp only [pad,List.mem_cons,List.mem_replicate] at hfg
      rcases hfg with hfg|⟨_,hfg⟩
      · exact hfg
      · exact (hf hfg).elim
  · rintro rfl
    exact List.Perm.refl _

variable {p : Fin 6 → ℕ} (hp : ∀ i, (p i).Prime)
  (hinj : Function.Injective p) (hA : A = ∏ i, p i) (hc : Nat.Coprime R A)

include hp hinj hA hc in
theorem factorPow_trivial (u : (ZMod A)ˣ) :
    factorPow (u : ZMod A) (trivialDivisor R A) = trivialDivisor R A := by
  apply (factorSupport_eq_empty_iff hc hp hinj hA _).mp
  rw [factorSupport_factorPow_unit,factorSupport_trivialFactor]

abbrev powerDivisor (u : (ZMod A)ˣ) (f : Divisor (ZMod R) A) : Divisor (ZMod R) A :=
  factorPow (u : ZMod A) f

include hp hinj hA hc in
theorem pad_power (u : (ZMod A)ˣ) (f : Divisor (ZMod R) A) :
    (pad f).map (powerDivisor u) = pad (powerDivisor u f) := by
  simp only [pad,List.map_cons,List.map_replicate]
  have ht : powerDivisor u (trivialDivisor R A) = trivialDivisor R A :=
    factorPow_trivial hp hinj hA hc u
  have hd : (powerDivisor u f).1.natDegree = f.1.natDegree := factorPow_unit_natDegree hc u f
  rw [ht,hd]

include hp hinj hA hc in
theorem pad_power_perm_iff (u : (ZMod A)ˣ) (f g : Divisor (ZMod R) A) :
    ((pad g).map (powerDivisor u)).Perm (pad f) ↔
      powerDivisor u g = f := by
  rw [pad_power hp hinj hA hc]
  exact pad_perm_iff (powerDivisor u g) f

include hinj in
theorem pad_dim {r : F5Row} (hrow : RowOrderHyp r R p)
    (f : Divisor (ZMod R) A)
    (hmem : supportCode (factorSupport hc hp hA f) ∈ r.supports) :
    blockDim (pad f) = 4 :=
  blockDim_eq_four_of_one_moving hc hp hinj hA hrow hmem (List.Perm.refl _)

theorem pad_support (f : Divisor (ZMod R) A) :
    totalSupport hc hp hA (pad f) = factorSupport hc hp hA f := by
  rw [pad,totalSupport_cons,totalSupport_replicate_trivialDivisor,Finset.union_empty]

-- Away from the unique exceptional row1 singleton-0 sector, all actual
-- dimension-four lists are padded forms.
include hinj in
theorem exists_pad_of_nonexceptional {r : F5Row} (hrow : RowOrderHyp r R p)
    (L : List (Divisor (ZMod R) A)) (hd : blockDim L = 4)
    (hne : ¬ (r = .row1 ∧ totalSupport hc hp hA L = {0})) :
    ∃ f, L.Perm (pad f) := by
  rcases rowShape_of_blockDim_eq_four hc hp hinj hA hrow hd with h0 | ⟨f,_,_,hf⟩ | ⟨hr,f,g,hsf,hsg,_,_,hl⟩
  · refine ⟨trivialDivisor R A,?_⟩
    unfold pad
    have hd0 : (trivialDivisor R A).1.natDegree = 1 := trivialFactor_natDegree
    rw [hd0]
    exact h0
  · exact ⟨f,hf⟩
  · exfalso
    apply hne
    refine ⟨hr,?_⟩
    rw [totalSupport_perm hc hp hA hl]
    simp [totalSupport_cons,hsf,hsg,totalSupport_nil]

#print axioms pad_perm_iff
#print axioms pad_power_perm_iff
#print axioms pad_dim
#print axioms pad_support
#print axioms exists_pad_of_nonexceptional
end Kourovka.A8.PaddedFactor
