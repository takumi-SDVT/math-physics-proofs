import Kourovka.A8.FactorSupport
import Kourovka.ActorCoordinates

/-! Trivial actor fibers of an arbitrary kernel, including every
non-elementary model; a single trivial factor class represents them
with all actor units allowed. -/
noncomputable section
namespace Kourovka.A8.LowTrivialSector
open Kourovka1599.RootCoordinates FactorSupport ActorCoordinates
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I→ℕ}
variable (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) (hA : A=∏ i,p i)
variable (hc : Nat.Coprime R A)
variable {G : Type*} [Group G]

abbrev Fiber (G : Type*) [Group G] := {ρ : C A →* MulAut G // ρ=1}

def toFactor (_ρ : Fiber (A:=A) G) :
    {f : FactorDivisor R A // factorSupport hc hp hA f=(∅ : Finset I)} :=
  ⟨trivialFactor R A,factorSupport_trivialFactor hc hp hA⟩

include hinj in
theorem toFactor_surj : Function.Surjective (toFactor (G:=G) hp hA hc) := by
  intro f
  refine ⟨⟨1,rfl⟩,Subtype.ext ?_⟩
  exact ((factorSupport_eq_empty_iff hc hp hinj hA f.1).mp f.2).symm

include hinj in
theorem fixed_iff (ρ σ : Fiber (A:=A) G) (u : (ZMod A)ˣ) :
    (∃ α : MulAut G,A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u)) ↔
      factorPow (u : ZMod A) (toFactor hp hA hc σ).1 = (toFactor hp hA hc ρ).1 := by
  have h₁ : ∃ α : MulAut G,A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u) := by
    rw [ρ.2,σ.2]
    exact ⟨1,fun _=>rfl⟩
  have h₂ : factorPow (u : ZMod A) (toFactor hp hA hc σ).1 = (toFactor hp hA hc ρ).1 := by
    apply (factorSupport_eq_empty_iff hc hp hinj hA _).mp
    rw [factorSupport_factorPow_unit]
    exact (toFactor hp hA hc σ).2
  exact iff_of_true h₁ h₂

#print axioms toFactor_surj
#print axioms fixed_iff
end Kourovka.A8.LowTrivialSector
