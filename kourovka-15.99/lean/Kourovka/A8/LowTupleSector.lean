import Kourovka.A8.CommonFactorOrbit
import Kourovka.ActorCoordinates

/-! Generic lower-row assembly: any collection of concrete group-action
fibers equipped with a surjective fixed-unit factor classification has
the exact global quotient, using one actor unit for all rows. -/
noncomputable section
namespace Kourovka.A8.LowTupleSector
open Kourovka1599.RootCoordinates FactorSupport CommonFactorOrbit ActorCoordinates
open scoped BigOperators
variable {I Row : Type*} [Fintype I] [DecidableEq I]
variable {p : I→ℕ} {A : ℕ} [NeZero A]
variable (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) (hA : A=∏ i,p i)
variable (R : Row→ℕ) [∀ r,Fact (R r).Prime] (hc : ∀ r,Nat.Coprime (R r) A)
variable (S : Row→Finset I)
variable (G : Row→Type*) [∀ r,Group (G r)]
variable (P : ∀ r,(C A →* MulAut (G r))→Prop)
abbrev Fiber (r : Row) := {ρ : C A →* MulAut (G r) // P r ρ}
abbrev Tuple := ∀ r, Fiber G P r
variable (f : ∀ r,Fiber G P r → {q : FactorDivisor (R r) A // factorSupport (hc r) hp hA q = S r})
variable (hsurj : ∀ r,Function.Surjective (f r))
variable (hfixed : ∀ r (ρ σ : Fiber G P r) (u : (ZMod A)ˣ),
    (∃ α : MulAut (G r), A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u)) ↔
      factorPow (u : ZMod A) (f r σ).1 = (f r ρ).1)

def toFactors (x : Tuple G P) : Sector hp hA R hc S := fun r=>f r (x r)

include hsurj in
theorem toFactors_surj : Function.Surjective (toFactors hp hA R hc S G P f) := by
  intro y
  choose x hx using fun r=>hsurj r (y r)
  exact ⟨x,funext hx⟩

def actualRel (x y : Tuple G P) : Prop :=
  ∃ u : (ZMod A)ˣ, ∀ r, ∃ α : MulAut (G r),
    A3.Compatible (x r).1 (y r).1 α ((actorUnits A).symm u)

def actualSetoid : Setoid (Tuple G P) :=
  Setoid.comap (toFactors hp hA R hc S G P f) (factorSetoid hp hA R hc S)

include hfixed in
theorem actualSetoid_iff (x y : Tuple G P) :
    (actualSetoid hp hA R hc S G P f).r x y ↔ actualRel G P x y := by
  change factorRel hp hA R hc S (toFactors hp hA R hc S G P f x)
    (toFactors hp hA R hc S G P f y) ↔ _
  unfold factorRel actualRel
  apply exists_congr
  intro u
  apply forall_congr'
  intro r
  exact (hfixed r (x r) (y r) u).symm

def actualQuotEquiv : Quotient (actualSetoid hp hA R hc S G P f) ≃
    Quotient (factorSetoid hp hA R hc S) := by
  let m : Quotient (actualSetoid hp hA R hc S G P f) →
      Quotient (factorSetoid hp hA R hc S) :=
    Quotient.map (toFactors hp hA R hc S G P f) (fun {_ _} h=>h)
  refine Equiv.ofBijective m ⟨?_,?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        intro h
        exact Quotient.sound (@Quotient.exact _ (factorSetoid hp hA R hc S) _ _ h)
  · intro x
    induction x using Quotient.inductionOn with
    | h x =>
      obtain ⟨y,hy⟩ := toFactors_surj hp hA R hc S G P f hsurj x
      exact ⟨Quotient.mk _ y,congrArg (Quotient.mk _) hy⟩

variable [DecidableEq Row]
include hinj hsurj in
theorem no_shared_card (hprivate : ∀ i r r', i∈S r → i∈S r' → r=r') :
    Nat.card (Quotient (actualSetoid hp hA R hc S G P f)) = 1 := by
  rw [Nat.card_congr (actualQuotEquiv hp hA R hc S G P f hsurj)]
  exact CommonFactorOrbit.no_shared_card hp hinj hA R hc S hprivate

include hinj hsurj in
theorem shared_prime_card (i0 : I) (r0 r1 : Row) (rn : r0≠r1)
    (hshared : ∀ r,i0∈S r ↔ r=r0 ∨ r=r1)
    (hprivate : ∀ i,i≠i0 → ∀ r r',i∈S r → i∈S r' → r=r') :
    Nat.card (Quotient (actualSetoid hp hA R hc S G P f)) =
      (p i0-1)/Nat.lcm (orderOf (R r0 : ZMod (p i0))) (orderOf (R r1 : ZMod (p i0))) := by
  rw [Nat.card_congr (actualQuotEquiv hp hA R hc S G P f hsurj)]
  exact CommonFactorOrbit.shared_prime_card hp hinj hA R hc S i0 r0 r1 rn hshared hprivate

#print axioms actualSetoid_iff
#print axioms actualQuotEquiv
#print axioms no_shared_card
#print axioms shared_prime_card
end Kourovka.A8.LowTupleSector
