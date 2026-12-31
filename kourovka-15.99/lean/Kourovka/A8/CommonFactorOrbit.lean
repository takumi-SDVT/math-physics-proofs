import Kourovka.A8.FactorLabelTransport
import Kourovka.A8.DiagonalIncidence

/-! A marked tuple with one simple factor per row, including the empty
support (trivial factor). The raw coordinate relation is precisely the
actual simultaneous actor-unit relation on these factor tuples. -/
noncomputable section
namespace Kourovka.A8.CommonFactorOrbit
open Kourovka1599.RootCoordinates FactorSupport FactorLabelTransport
open scoped BigOperators
variable {I Row : Type*} [Fintype I] [DecidableEq I]
variable {p : I → ℕ} {A : ℕ} [NeZero A]
variable (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)
variable (R : Row → ℕ) [∀ r, Fact (R r).Prime] (hc : ∀ r, Nat.Coprime (R r) A)
variable (S : Row → Finset I)

abbrev U (i : I) := (ZMod (p i))ˣ
abbrev Raw := ∀ r : Row, ∀ i : I, U (p:=p) i
abbrev Sector := ∀ r : Row, {f : FactorDivisor (R r) A // factorSupport (hc r) hp hA f = S r}

def rawStep (r : Row) (i : I) : U (p:=p) i := step hA (hc r) i

def sectorMap (v : Raw (p:=p) (Row:=Row)) : Sector hp hA R hc S := fun r =>
  ⟨factorOfCoord (isPrimitiveRoot_primitiveRoot (R:=R r) (A:=A) (hc r))
        (coord hp hinj hA (S r) (v r)),
   factor_support hp hinj hA (hc r) _ (S r) (v r)⟩

theorem sectorMap_surj : Function.Surjective (sectorMap hp hinj hA R hc S) := by
  classical
  intro f
  have h (r : Row) := factor_surj_support hp hinj hA (hc r)
      (isPrimitiveRoot_primitiveRoot (R:=R r) (A:=A) (hc r)) (S r) (f r).val (f r).property
  choose v hv using h
  refine ⟨v,?_⟩
  funext r
  exact Subtype.ext (hv r)

def factorRel (f g : Sector hp hA R hc S) : Prop :=
  ∃ u : (ZMod A)ˣ, ∀ r, factorPow (u : ZMod A) (g r).val = (f r).val

def factorSetoid : Setoid (Sector hp hA R hc S) where
  r := factorRel hp hA R hc S
  iseqv := by
    constructor
    · intro f
      exact ⟨1,fun r => factorPow_one (f r).val⟩
    · intro f g h
      obtain ⟨u,hu⟩ := h
      refine ⟨u⁻¹,fun r => ?_⟩
      rw [← hu r,← factorPow_mul (hc r), ← Units.val_mul,inv_mul_cancel,Units.val_one,factorPow_one]
    · intro f g l h1 h2
      obtain ⟨u,hu⟩ := h1
      obtain ⟨v,hv⟩ := h2
      refine ⟨u*v,fun r => ?_⟩
      rw [Units.val_mul,factorPow_mul (hc r),hv r,hu r]

-- Integer Frobenius shifts can be replaced by one nonnegative shift for the entire row.
include hp in
theorem exists_nat_shift (r : Row) (k : ℤ) :
    ∃ n : ℕ, ∀ i, (rawStep hA R hc r i)^n = (rawStep hA R hc r i)^k := by
  classical
  letI (i : I) : NeZero (p i) := ⟨(hp i).ne_zero⟩
  let T : ∀ i, U (p:=p) i := fun i => rawStep hA R hc r i
  have hpos : 0 < orderOf T := (isOfFinOrder_of_finite T).orderOf_pos
  let m := k % (orderOf T : ℤ)
  have hm : 0 ≤ m := Int.emod_nonneg _ (by exact_mod_cast hpos.ne')
  have hT : T^m.toNat = T^k := by
    rw [← zpow_natCast,Int.toNat_of_nonneg hm,zpow_mod_orderOf]
  exact ⟨m.toNat,fun i => congrFun hT i⟩

theorem transport_rel (t s : Raw (p:=p) (Row:=Row)) :
    DiagonalIncidence.Rel (U (p:=p)) (fun r i => i∈S r)
      (rawStep hA R hc) t s ↔
      factorRel hp hA R hc S (sectorMap hp hinj hA R hc S t)
        (sectorMap hp hinj hA R hc S s) := by
  constructor
  · rintro ⟨b,k,h⟩
    refine ⟨actorUnit hp hinj hA b,fun r => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_shift hp hA R hc r (k r)
    apply (factor_power_iff hp hinj hA (hc r)
      (isPrimitiveRoot_primitiveRoot (R:=R r) (A:=A) (hc r)) (S r) b (s r) (t r)).mpr
    refine ⟨n,fun i hi => ?_⟩
    change t r i = b i * (rawStep hA R hc r i)^n * s r i
    rw [hn i]
    exact h r i hi
  · rintro ⟨u,hu⟩
    let b := unitLabels hA u
    have hb : actorUnit hp hinj hA b = u := actorUnit_unitLabels hp hinj hA u
    have h (r : Row) : ∃ n : ℕ, ∀ i∈S r,
        t r i = b i * (rawStep hA R hc r i)^n * s r i := by
      apply (factor_power_iff hp hinj hA (hc r)
        (isPrimitiveRoot_primitiveRoot (R:=R r) (A:=A) (hc r)) (S r) b (s r) (t r)).mp
      rw [hb]
      exact hu r
    choose n hn using h
    exact ⟨b,fun r => (n r : ℤ),fun r i hi => by simpa only [zpow_natCast] using hn r i hi⟩

/-- Transport any raw label setoid shown equivalent to the incidence relation
to the actual factor-sector quotient. -/
def quotientTransport (E : Setoid (Raw (p:=p) (Row:=Row)))
    (hE : ∀ t s, E.r t s ↔ DiagonalIncidence.Rel (U (p:=p))
      (fun r i => i∈S r) (rawStep hA R hc) t s) :
    Quotient E ≃ Quotient (factorSetoid hp hA R hc S) := by
  let f : Quotient E → Quotient (factorSetoid hp hA R hc S) :=
    Quotient.map (sectorMap hp hinj hA R hc S) fun t s h =>
      (transport_rel hp hinj hA R hc S t s).mp ((hE t s).mp h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro t s h
    refine Quotient.inductionOn₂ t s ?_ h
    intro a b he
    apply Quotient.sound
    apply (hE a b).mpr
    apply (transport_rel hp hinj hA R hc S a b).mpr
    exact @Quotient.exact _ (factorSetoid hp hA R hc S) _ _ he
  · intro q
    refine Quotient.inductionOn q ?_
    intro v
    obtain ⟨a,ha⟩ := sectorMap_surj hp hinj hA R hc S v
    refine ⟨Quotient.mk E a,?_⟩
    exact congrArg (Quotient.mk (factorSetoid hp hA R hc S)) ha

variable [DecidableEq Row]
include hinj in
theorem no_shared_card
    (hprivate : ∀ i r r', i∈S r → i∈S r' → r=r') :
    Nat.card (Quotient (factorSetoid hp hA R hc S)) = 1 := by
  let E := DiagonalIncidence.noSharedSetoid (U (p:=p))
    (fun r i => i∈S r) (rawStep hA R hc) hprivate
  let e := quotientTransport hp hinj hA R hc S E (fun _ _ => Iff.rfl)
  let e2 : Quotient E ≃ PUnit.{1} :=
    DiagonalIncidence.noSharedEquiv (U (p:=p)) (fun r i => i∈S r)
      (rawStep hA R hc) hprivate
  rw [← Nat.card_congr e,Nat.card_congr e2]
  simp

include hinj in
theorem shared_card (i0 : I) (r0 r1 : Row) (rn : r0 ≠ r1)
    (hshared : ∀ r, i0∈S r ↔ r=r0 ∨ r=r1)
    (hprivate : ∀ i, i ≠ i0 → ∀ r r', i∈S r → i∈S r' → r=r')
    [Finite (U (p:=p) i0)] [IsCyclic (U (p:=p) i0)] :
    Nat.card (Quotient (factorSetoid hp hA R hc S)) =
      Nat.card (U (p:=p) i0) /
        Nat.lcm (orderOf (rawStep hA R hc r0 i0)) (orderOf (rawStep hA R hc r1 i0)) := by
  let E := DiagonalIncidence.sharedSetoid (U (p:=p)) (rawStep hA R hc) i0 r0 r1
  let e := quotientTransport hp hinj hA R hc S E
    (fun t s => DiagonalIncidence.sharedSetoid_iff (U (p:=p))
      (fun r i => i∈S r) (rawStep hA R hc) t s i0 r0 r1 rn hshared hprivate)
  rw [← Nat.card_congr e]
  exact DiagonalIncidence.shared_card (U (p:=p)) (rawStep hA R hc) i0 r0 r1 rn

theorem step_order (r : Row) (i : I) :
    orderOf (rawStep hA R hc r i) = orderOf (R r : ZMod (p i)) := by
  rw [← orderOf_units]
  exact congrArg orderOf (step_apply hA (hc r) i)

include hinj in
theorem shared_prime_card (i0 : I) (r0 r1 : Row) (rn : r0 ≠ r1)
    (hshared : ∀ r, i0∈S r ↔ r=r0 ∨ r=r1)
    (hprivate : ∀ i, i ≠ i0 → ∀ r r', i∈S r → i∈S r' → r=r') :
    Nat.card (Quotient (factorSetoid hp hA R hc S)) =
      (p i0 - 1) / Nat.lcm (orderOf (R r0 : ZMod (p i0))) (orderOf (R r1 : ZMod (p i0))) := by
  letI : Fact (p i0).Prime := ⟨hp i0⟩
  rw [shared_card hp hinj hA R hc S i0 r0 r1 rn hshared hprivate,step_order hA R hc,step_order hA R hc]
  rw [Nat.card_eq_fintype_card,ZMod.card_units]

#print axioms step_order
#print axioms shared_prime_card
#print axioms sectorMap_surj
#print axioms transport_rel
#print axioms quotientTransport
#print axioms no_shared_card
#print axioms shared_card
end Kourovka.A8.CommonFactorOrbit
