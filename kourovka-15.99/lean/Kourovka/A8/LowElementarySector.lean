import Kourovka.A8.LowElementaryAction
import Kourovka.A8.LowFactorSupport
import Kourovka.A8.ElementarySupport

/-! Exact support fibers of the actual elementary group actions in the
lower-range group-count construction; empty iff trivial and every
admissible fiber surjects onto its factors with fixed actor compatibility. -/
noncomputable section
namespace Kourovka.A8.LowElementarySector
open Kourovka1599.RootCoordinates FactorSupport RowShapes SimpleSplit BlockInvariant
open LowPaddedSector LowPaddedFactor LowElementaryAction LowFactorSupport ActorCoordinates
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I→ℕ}
variable (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) (hA : A=∏ i,p i)
variable (hc : Nat.Coprime R A) (n : ℕ)
variable (hdeg : ∀ i,n<2*orderOf (R : ZMod (p i))) (hn : 0<n)
variable (hlcm : ∀ i j,i≠j → n<Nat.lcm (orderOf (R : ZMod (p i))) (orderOf (R : ZMod (p j))))
variable {G : Type*} [Group G] (e : G ≃* Multiplicative (V (R:=R) n))

def support (ρ : C A →* MulAut G) : Finset I :=
  factorSupport hc hp hA (factorOfAction hp hinj hA hc n hdeg hn e ρ).1

include hlcm in
theorem support_admissible (ρ : C A →* MulAut G) :
    Admissible (R:=R) (p:=p) n (support hp hinj hA hc n hdeg hn e ρ) :=
  (degree_iff hp hinj hA hc n hlcm hn _).mp (factorOfAction hp hinj hA hc n hdeg hn e ρ).2

theorem support_compatible (ρ σ : C A →* MulAut G) (α : MulAut G) (β : MulAut (C A))
    (h : A3.Compatible ρ σ α β) :
    support hp hinj hA hc n hdeg hn e ρ = support hp hinj hA hc n hdeg hn e σ := by
  have h' : A3.Compatible ρ σ α ((actorUnits A).symm (actorUnits A β)) := by simpa using h
  have he := (compatible_factor_iff hp hinj hA hc n hdeg hn e ρ σ (actorUnits A β)).mp ⟨α,h'⟩
  unfold support
  rw [← he]
  exact factorSupport_factorPow_unit hc hp hA (actorUnits A β) (factorOfAction hp hinj hA hc n hdeg hn e σ).1

theorem one_op : opEquiv (A:=A) n e (1 : C A →* MulAut G) =
    (⟨1,by simp⟩ : FiniteOrderOp (ZMod R) (V (R:=R) n) A) := by
  apply Subtype.ext
  change ElementaryActionBridge.endHom R (V (R:=R) n) ((MulAut.congr e) ((1 : C A →* MulAut G) (g A))) = 1
  rw [show (1 : C A →* MulAut G) (g A)=1 from rfl,map_one,map_one]

theorem identity_factor :
    (factorOfAction hp hinj hA hc n hdeg hn e (1 : C A →* MulAut G)).1 = trivialDivisor R A := by
  let L : List (Divisor (ZMod R) A) := List.replicate n (trivialDivisor R A)
  have hdim : Module.finrank (ZMod R) (V (R:=R) n)=blockDim L := by
    rw [dimV]; exact (blockDim_replicate_trivialDivisor n).symm
  obtain ⟨T,l,hT,hint⟩ := decomp_realize (V:=V (R:=R) n) L hdim
  have hT1 : T=1 := by
    apply LinearMap.ext
    intro z
    apply l.injective
    rw [hint.apply]
    change (blockProdOp (ZMod R) (List.replicate n (show Divisor (ZMod R) A from trivialFactor R A))) (l z) =
      l ((1 : Module.End (ZMod R) (V (R:=R) n)) z)
    rw [ElementarySupport.trivialBlocks]
    rfl
  subst T
  let f : FactorN (R:=R) (A:=A) n := ⟨trivialDivisor R A,by rw [trivialFactor_natDegree]; omega⟩
  have hpad : padMap n f = multisetEquiv hc n (Quotient.mk _ (opEquiv (A:=A) n e (1 : C A →* MulAut G))) := by
    apply Subtype.ext
    rw [one_op]
    change (padN n f.1 : Multiset (Divisor (ZMod R) A)) =
      (glEquiv (V (R:=R) n) (OperatorSector.cast_ne_zero hc) (Quotient.mk _ (⟨1,by simp⟩ : FiniteOrderOp (ZMod R) (V (R:=R) n) A))).1
    rw [glEquiv_mk_val_eq (OperatorSector.cast_ne_zero hc) ⟨1,by simp⟩ hint]
    change (padN n (trivialDivisor R A) : Multiset (Divisor (ZMod R) A)) = (L : Multiset (Divisor (ZMod R) A))
    rw [padN,trivialFactor_natDegree,← List.replicate_succ,Nat.sub_add_cancel (by omega : 1≤n)]
  have hf : factorOfAction hp hinj hA hc n hdeg hn e (1 : C A →* MulAut G) = f := by
    unfold factorOfAction
    apply (padEquiv hp hinj hA hc n hdeg hn).injective
    rw [Equiv.apply_symm_apply]
    exact hpad.symm
  exact congrArg Subtype.val hf

theorem support_empty_iff (ρ : C A →* MulAut G) :
    support hp hinj hA hc n hdeg hn e ρ=∅ ↔ ρ=1 := by
  constructor
  · intro h
    have heq := (factorSupport_eq_empty_iff hc hp hinj hA _).mp h
    have hfix : factorPow ((1 : (ZMod A)ˣ) : ZMod A)
      (factorOfAction hp hinj hA hc n hdeg hn e (1 : C A →* MulAut G)).1 =
      (factorOfAction hp hinj hA hc n hdeg hn e ρ).1 := by
      rw [Units.val_one]
      have h1 := factorPow_one (show FactorDivisor R A from (factorOfAction hp hinj hA hc n hdeg hn e (1 : C A →* MulAut G)).1)
      exact h1.trans ((identity_factor hp hinj hA hc n hdeg hn e).trans heq.symm)
    obtain ⟨α,hα⟩ := (compatible_factor_iff hp hinj hA hc n hdeg hn e ρ 1 1).mpr hfix
    rw [compatible_iff_comm] at hα
    apply (atGen_eq_one_iff ρ).mp
    apply mul_left_cancel (a:=α)
    simpa using hα
  · rintro rfl
    unfold support
    rw [identity_factor,factorSupport_trivialFactor]

variable (S : Finset I) (hs : Admissible (R:=R) (p:=p) n S)
abbrev Fiber := {ρ : C A →* MulAut G // support hp hinj hA hc n hdeg hn e ρ=S}
def fiberMap (ρ : Fiber hp hinj hA hc n hdeg hn e S) :
    {f : FactorDivisor R A // factorSupport hc hp hA f=S} :=
  ⟨(factorOfAction hp hinj hA hc n hdeg hn e ρ.1).1,ρ.2⟩

include hlcm hs in
theorem fiberMap_surj : Function.Surjective (fiberMap hp hinj hA hc n hdeg hn e S) := by
  intro f
  let t : FactorN (R:=R) (A:=A) n := ⟨f.1,(degree_iff hp hinj hA hc n hlcm hn f.1).mpr (by rwa [f.2])⟩
  obtain ⟨ρ,hρ⟩ := factorOfAction_surj hp hinj hA hc n hdeg hn e t
  have hs' : support hp hinj hA hc n hdeg hn e ρ=S := by
    unfold support
    rw [hρ]
    exact f.2
  refine ⟨⟨ρ,hs'⟩,Subtype.ext ?_⟩
  exact congrArg (fun x : FactorN (R:=R) (A:=A) n => x.1) hρ

theorem fiberMap_fixed_iff (ρ σ : Fiber hp hinj hA hc n hdeg hn e S) (u : (ZMod A)ˣ) :
    (∃ α : MulAut G, A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u)) ↔
      factorPow (u : ZMod A) (fiberMap hp hinj hA hc n hdeg hn e S σ).1 =
        (fiberMap hp hinj hA hc n hdeg hn e S ρ).1 :=
  compatible_factor_iff hp hinj hA hc n hdeg hn e ρ.1 σ.1 u

#print axioms support_admissible
#print axioms support_compatible
#print axioms support_empty_iff
#print axioms fiberMap_surj
#print axioms fiberMap_fixed_iff
end Kourovka.A8.LowElementarySector
