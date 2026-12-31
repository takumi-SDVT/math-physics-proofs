import Kourovka.A8.PaddedSector

/-! The nonexceptional F5 elementary sectors are genuine GL-conjugacy
classes of order-dividing-A linear operators on the 4-space. The common
actor quotient is identified with the actual marked simple-factor quotient. -/
noncomputable section
namespace Kourovka.A8.OperatorSector
open Kourovka1599.RootCoordinates FactorSupport RowShapes SimpleSplit BlockInvariant
open RootBlockLink GLPower
open scoped BigOperators

variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ i, (p i).Prime)
variable (hinj : Function.Injective p) (hA : A = ∏ i, p i) (hc : Nat.Coprime R A)

abbrev V4 (R : ℕ) := Fin 4 → ZMod R
theorem dim4 : Module.finrank (ZMod R) (V4 R) = 4 := by simp [V4]

include hc in
theorem cast_ne_zero : (A : ZMod R) ≠ 0 := by
  exact (ZMod.natCast_eq_zero_iff A R).not.mpr
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : R.Prime)).mp hc)

abbrev Classes := OpClasses (ZMod R) (V4 R) A

def opMSet (q : Classes (R:=R) (A:=A)) : DivisorMultiset (ZMod R) A 4 :=
  ⟨(glEquiv (V4 R) (cast_ne_zero hc) q).1,
   (glEquiv (V4 R) (cast_ne_zero hc) q).2.trans dim4⟩

def opMSetEquiv : Classes (R:=R) (A:=A) ≃ DivisorMultiset (ZMod R) A 4 := by
  refine Equiv.ofBijective (opMSet hc) ⟨?_,?_⟩
  · intro x y h
    apply (glEquiv (V4 R) (cast_ne_zero hc)).injective
    exact Subtype.ext (congrArg (fun m : DivisorMultiset (ZMod R) A 4 => m.1) h)
  · intro m
    let m' : DivisorMultiset (ZMod R) A (Module.finrank (ZMod R) (V4 R)) :=
      ⟨m.1,m.2.trans dim4.symm⟩
    let q := (glEquiv (V4 R) (cast_ne_zero hc)).symm m'
    refine ⟨q,Subtype.ext ?_⟩
    exact congrArg (fun m : DivisorMultiset (ZMod R) A (Module.finrank (ZMod R) (V4 R)) => m.1) ((glEquiv (V4 R) (cast_ne_zero hc)).apply_symm_apply m')

abbrev OpSector (S : Finset (Fin 6)) :=
  {q : Classes (R:=R) (A:=A) // PaddedSector.multiSupport hp hA hc (opMSet hc q).1 = S}

def sectorEquiv (S : Finset (Fin 6)) :
    OpSector hp hA hc S ≃ PaddedSector.Multi hp hA hc S where
  toFun q := ⟨opMSet hc q.1,q.2⟩
  invFun m := ⟨(opMSetEquiv hc).symm m.1,by
    change PaddedSector.multiSupport hp hA hc ((opMSetEquiv hc) ((opMSetEquiv hc).symm m.1)).1 = S
    rw [Equiv.apply_symm_apply]
    exact m.2⟩
  left_inv q := Subtype.ext ((opMSetEquiv hc).symm_apply_apply q.1)
  right_inv m := Subtype.ext ((opMSetEquiv hc).apply_symm_apply m.1)

variable (r : F5Row) (S : Finset (Fin 6))
variable (hr : RowOrderHyp r R p) (hm : supportCode S ∈ r.supports)
variable (he : ¬ (r=.row1 ∧ S={0}))

def singleOpEquiv : PaddedSector.Single hp hA hc S ≃ OpSector hp hA hc S :=
  (PaddedSector.padEquiv hp hinj hA hc r S hr hm he).trans (sectorEquiv hp hA hc S).symm

theorem singleOp_mset (f : PaddedSector.Single hp hA hc S) :
    opMSet hc (singleOpEquiv hp hinj hA hc r S hr hm he f).1 =
      (PaddedSector.padMap hp hinj hA hc r S hr hm f).1 := by
  let m := (PaddedSector.padEquiv hp hinj hA hc r S hr hm he) f
  exact congrArg Subtype.val ((sectorEquiv hp hA hc S).apply_symm_apply m)

theorem singleOp_power_iff (u : (ZMod A)ˣ) (f g : PaddedSector.Single hp hA hc S) :
    ((opMSet hc (singleOpEquiv hp hinj hA hc r S hr hm he g).1).1.map (unitBlockEquiv hc u)) =
      (opMSet hc (singleOpEquiv hp hinj hA hc r S hr hm he f).1).1 ↔
      factorPow (u : ZMod A) g.1 = f.1 := by
  rw [singleOp_mset hp hinj hA hc r S hr hm he g,singleOp_mset hp hinj hA hc r S hr hm he f]
  exact PaddedSector.padMap_power_iff hp hinj hA hc r S hr hm u f g

/-- The multiset relation on operator classes is exactly actual intertwining
of any representative of the first class raised to the unit power with a
representative of the second class. -/
theorem opMSet_power_iff_intertwines (u : (ZMod A)ˣ)
    (T T' : FiniteOrderOp (ZMod R) (V4 R) A) :
    ((opMSet hc (Quotient.mk (opConjSetoid (ZMod R) (V4 R) A) T)).1.map (unitBlockEquiv hc u)) =
      (opMSet hc (Quotient.mk (opConjSetoid (ZMod R) (V4 R) A) T')).1 ↔
      ∃ e : V4 R ≃ₗ[ZMod R] V4 R, Intertwines e (T.1^(u : ZMod A).val) T'.1 :=
  (gl_iff_power (cast_ne_zero hc) hc u T T').symm

#print axioms dim4
#print axioms opMSetEquiv
#print axioms singleOpEquiv
#print axioms singleOp_power_iff
#print axioms opMSet_power_iff_intertwines
end Kourovka.A8.OperatorSector
