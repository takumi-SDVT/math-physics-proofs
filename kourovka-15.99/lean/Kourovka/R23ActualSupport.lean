import Kourovka.R23ActionTuple
import Kourovka.R23P4Sector
import Kourovka.R23P3Sector
import Kourovka.A8.LowTupleSector

/-! Support decomposition of actual R23 tuple actions, with the same
three choices per row as the arithmetic polynomial. -/
noncomputable section
namespace Kourovka1599.R23ActualSupport
open R23OrbitPolynomial R23RowTable R23ChoiceSupport R23HeisTable R23TagWeights
open R23GroupOrbit R23ActionTuple ActorCoordinates Kourovka.A8
open scoped BigOperators
variable {A R1 R2 R3 : ℕ} [NeZero A]
variable [Fact R1.Prime] [Fact (3<R1)] [Fact R2.Prime] [Fact (3<R2)] [Fact R3.Prime] [Fact (3<R3)]

abbrev Rvec : Fin 3→ℕ := ![R1,R2,R3]
instance primeRow (r : Fin 3) : Fact ((Rvec (R1:=R1) (R2:=R2) (R3:=R3) r).Prime) :=
  match r with
  | ⟨0,_⟩ => inferInstanceAs (Fact R1.Prime)
  | ⟨1,_⟩ => inferInstanceAs (Fact R2.Prime)
  | ⟨2,_⟩ => inferInstanceAs (Fact R3.Prime)
instance largeRow (r : Fin 3) : Fact (3<Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) :=
  match r with
  | ⟨0,_⟩ => inferInstanceAs (Fact (3<R1))
  | ⟨1,_⟩ => inferInstanceAs (Fact (3<R2))
  | ⟨2,_⟩ => inferInstanceAs (Fact (3<R3))

variable {p : Fin 3→ℕ} (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ i,p i) (hc : ∀ r,Nat.Coprime (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) A)
variable (m : Mode) (h : ∀ r,RowHyp m r (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) p)
variable (t : R23TagTriple)

abbrev RowAct (r : Fin 3) := C A →* MulAut (rowGroup (R1:=R1) (R2:=R2) (R3:=R3) t r)

def supportAt (r : Fin 3) : RowAct (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t r → Finset (Fin 3) :=
  match r with
  | ⟨0,_⟩ => R23P4Sector.support hp hinj hA (hc 0) m (h 0) t.1
  | ⟨1,_⟩ => R23P3Sector.support hp hinj hA (hc 1) m 1 (by decide) (h 1) t.2.1
  | ⟨2,_⟩ => R23P3Sector.support hp hinj hA (hc 2) m 2 (by decide) (h 2) t.2.2

def supportLabel (x : Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t) : Fin 3→Finset (Fin 3) :=
  fun r=>supportAt hp hinj hA hc m h t r (x r)

theorem support_valid (r : Fin 3) (ρ : RowAct (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t r) :
    LowFactorSupport.Admissible (R:=Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) (p:=p) (dim r)
      (supportAt hp hinj hA hc m h t r ρ) := by
  fin_cases r
  · exact R23P4Sector.support_admissible hp hinj hA (hc 0) m (h 0) t.1 ρ
  · exact R23P3Sector.support_admissible hp hinj hA (hc 1) m 1 (by decide) (h 1) t.2.1 ρ
  · exact R23P3Sector.support_admissible hp hinj hA (hc 2) m 2 (by decide) (h 2) t.2.2 ρ

theorem support_conj (r : Fin 3) (ρ σ : RowAct (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t r)
    (α : MulAut (rowGroup (R1:=R1) (R2:=R2) (R3:=R3) t r)) (β : MulAut (C A))
    (hβ : A3.Compatible ρ σ α β) :
    supportAt hp hinj hA hc m h t r ρ=supportAt hp hinj hA hc m h t r σ := by
  fin_cases r
  · exact R23P4Sector.support_compatible hp hinj hA (hc 0) m (h 0) t.1 ρ σ α β hβ
  · exact R23P3Sector.support_compatible hp hinj hA (hc 1) m 1 (by decide) (h 1) t.2.1 ρ σ α β hβ
  · exact R23P3Sector.support_compatible hp hinj hA (hc 2) m 2 (by decide) (h 2) t.2.2 ρ σ α β hβ

variable (h12 : R1<R2) (h23 : R2<R3)
theorem support_inv (x y : Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t)
    (he : (tupleOrbitSetoid h12 h23 t).r x y) :
    supportLabel hp hinj hA hc m h t x=supportLabel hp hinj hA hc m h t y := by
  obtain ⟨β,hβ⟩ := (tupleOrbit_iff h12 h23 t x y).mp he
  funext r
  obtain ⟨α,hα⟩ := hβ r
  exact support_conj hp hinj hA hc m h t r (x r) (y r) α β hα

abbrev ChoiceIdx := Fin 3→Fin 3
def supportsOf (s : ChoiceIdx) : Fin 3→Finset (Fin 3) := fun r=>choiceSupport (choice m r (s r))

def labelIndex (x : Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t) : ChoiceIdx :=
  fun r=>Classical.choose ((actual_choices (h r) _).mp (support_valid hp hinj hA hc m h t r (x r)))

theorem supportsOf_labelIndex (x : Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t) :
    supportsOf m (labelIndex hp hinj hA hc m h t x)=supportLabel hp hinj hA hc m h t x := by
  funext r
  exact Classical.choose_spec ((actual_choices (h r) _).mp (support_valid hp hinj hA hc m h t r (x r)))

theorem supportsOf_injective : Function.Injective (supportsOf m) := by
  intro x y e
  funext r
  exact choice_injective m r (congrFun e r)

theorem labelIndex_iff (x : Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t) (s : ChoiceIdx) :
    labelIndex hp hinj hA hc m h t x=s ↔ supportLabel hp hinj hA hc m h t x=supportsOf m s := by
  rw [← supportsOf_labelIndex hp hinj hA hc m h t x]
  exact (supportsOf_injective m).eq_iff.symm

theorem labelIndex_inv (x y : Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t)
    (he : (tupleOrbitSetoid h12 h23 t).r x y) :
    labelIndex hp hinj hA hc m h t x=labelIndex hp hinj hA hc m h t y := by
  apply supportsOf_injective m
  rw [supportsOf_labelIndex,supportsOf_labelIndex]
  exact support_inv hp hinj hA hc m h t h12 h23 x y he

variable (s : ChoiceIdx)
def tagAllowed : Prop :=
  allowed4 (choice m 0 (s 0)) t.1 ∧ allowed3 (choice m 1 (s 1)) t.2.1 ∧ allowed3 (choice m 2 (s 2)) t.2.2

abbrev P (r : Fin 3) (ρ : RowAct (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t r) : Prop :=
  supportAt hp hinj hA hc m h t r ρ=supportsOf m s r

abbrev RowFiber (r : Fin 3) := {ρ : RowAct (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t r // P hp hinj hA hc m h t s r ρ}

theorem allowed_of_fiber (x : ∀ r, RowFiber hp hinj hA hc m h t s r) : tagAllowed m t s :=
  ⟨R23P4Sector.allowed hp hinj hA (hc 0) m (h 0) (s 0) t.1 (x 0),
    R23P3Sector.allowed hp hinj hA (hc 1) m 1 (by decide) (h 1) (s 1) t.2.1 (x 1),
    R23P3Sector.allowed hp hinj hA (hc 2) m 2 (by decide) (h 2) (s 2) t.2.2 (x 2)⟩

def factorMap (r : Fin 3) : RowFiber hp hinj hA hc m h t s r →
    {f : Kourovka1599.RootCoordinates.FactorDivisor (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) A //
      Kourovka.A8.FactorSupport.factorSupport (hc r) hp hA f=supportsOf m s r} :=
  match r with
  | ⟨0,_⟩ => R23P4Sector.fiberMap hp hinj hA (hc 0) m (h 0) (s 0) t.1
  | ⟨1,_⟩ => R23P3Sector.fiberMap hp hinj hA (hc 1) m 1 (by decide) (h 1) (s 1) t.2.1
  | ⟨2,_⟩ => R23P3Sector.fiberMap hp hinj hA (hc 2) m 2 (by decide) (h 2) (s 2) t.2.2

theorem factorMap_surj (ha : tagAllowed m t s) (r : Fin 3) :
    Function.Surjective (factorMap hp hinj hA hc m h t s r) := by
  fin_cases r
  · exact R23P4Sector.fiberMap_surj hp hinj hA (hc 0) m (h 0) (s 0) t.1 ha.1
  · exact R23P3Sector.fiberMap_surj hp hinj hA (hc 1) m 1 (by decide) (h 1) (s 1) t.2.1 ha.2.1
  · exact R23P3Sector.fiberMap_surj hp hinj hA (hc 2) m 2 (by decide) (h 2) (s 2) t.2.2 ha.2.2

theorem factorMap_fixed_iff (r : Fin 3) (ρ σ : RowFiber hp hinj hA hc m h t s r) (u : (ZMod A)ˣ) :
    (∃ α : MulAut (rowGroup (R1:=R1) (R2:=R2) (R3:=R3) t r), A3.Compatible ρ.1 σ.1 α ((actorUnits A).symm u)) ↔
      Kourovka1599.RootCoordinates.factorPow (u : ZMod A) (factorMap hp hinj hA hc m h t s r σ).1 =
        (factorMap hp hinj hA hc m h t s r ρ).1 := by
  fin_cases r
  · exact R23P4Sector.fiberMap_fixed_iff hp hinj hA (hc 0) m (h 0) (s 0) t.1 ρ σ u
  · exact R23P3Sector.fiberMap_fixed_iff hp hinj hA (hc 1) m 1 (by decide) (h 1) (s 1) t.2.1 ρ σ u
  · exact R23P3Sector.fiberMap_fixed_iff hp hinj hA (hc 2) m 2 (by decide) (h 2) (s 2) t.2.2 ρ σ u

#print axioms support_valid
#print axioms support_inv
#print axioms labelIndex_inv
#print axioms allowed_of_fiber
#print axioms factorMap_surj
#print axioms factorMap_fixed_iff
end Kourovka1599.R23ActualSupport
