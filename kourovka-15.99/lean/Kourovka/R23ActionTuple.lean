import Kourovka.R23GroupOrbit
import Kourovka.A8.ActualActionOrbit

/-! Actual R23 kernel product action equivalence, with a single shared
actor automorphism and the 4,3,3 group models. -/
noncomputable section
namespace Kourovka1599.R23ActionTuple
open A5.P4Count R23GroupOrbit F5GroupOrbit ActorCoordinates KernelProductAut
variable {A R1 R2 R3 : ℕ} [NeZero A]
variable [Fact R1.Prime] [Fact (3<R1)] [Fact R2.Prime] [Fact (3<R2)] [Fact R3.Prime] [Fact (3<R3)]

abbrev rowModel (t : R23TagTriple) (r : Fin 3) : GModel :=
  match r with
  | ⟨0,_⟩ => model R1 t.1
  | ⟨1,_⟩ => P3.oddModels R2 t.2.1
  | ⟨2,_⟩ => P3.oddModels R3 t.2.2

abbrev rowGroup (t : R23TagTriple) (r : Fin 3) : Type :=
  (rowModel (R1:=R1) (R2:=R2) (R3:=R3) t r).carrier

instance rowGroupInst (t : R23TagTriple) (r : Fin 3) : Group (rowGroup (R1:=R1) (R2:=R2) (R3:=R3) t r) :=
  (rowModel (R1:=R1) (R2:=R2) (R3:=R3) t r).inst

abbrev Acts (t : R23TagTriple) := ∀ r : Fin 3, C A →* MulAut (rowGroup (R1:=R1) (R2:=R2) (R3:=R3) t r)

def tupleEquiv (t : R23TagTriple) : Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t ≃
    (C A →* MulAut (model R1 t.1)) ×
      (C A →* MulAut (P3.oddModels R2 t.2.1)) ×
      (C A →* MulAut (P3.oddModels R3 t.2.2)) where
  toFun x := (x 0,x 1,x 2)
  invFun x r := match r with
    | ⟨0,_⟩ => x.1
    | ⟨1,_⟩ => x.2.1
    | ⟨2,_⟩ => x.2.2
  left_inv x := by funext r; fin_cases r <;> rfl
  right_inv _ := rfl

variable (h12 : R1<R2) (h23 : R2<R3)

def cop12 (t : R23TagTriple) : Nat.Coprime (Nat.card (model R1 t.1)) (Nat.card (P3.oddModels R2 t.2.1)) := by
  rw [model_card,P3.card_oddModels]
  exact ((Nat.coprime_primes (Fact.out : R1.Prime) (Fact.out : R2.Prime)).mpr h12.ne).pow 4 3
def cop13 (t : R23TagTriple) : Nat.Coprime (Nat.card (model R1 t.1)) (Nat.card (P3.oddModels R3 t.2.2)) := by
  rw [model_card,P3.card_oddModels]
  exact ((Nat.coprime_primes (Fact.out : R1.Prime) (Fact.out : R3.Prime)).mpr (h12.trans h23).ne).pow 4 3
def cop23 (t : R23TagTriple) : Nat.Coprime (Nat.card (P3.oddModels R2 t.2.1)) (Nat.card (P3.oddModels R3 t.2.2)) := by
  rw [P3.card_oddModels,P3.card_oddModels]
  exact ((Nat.coprime_primes (Fact.out : R2.Prime) (Fact.out : R3.Prime)).mpr h23.ne).pow 3 3

instance finite4 (t : R23TagTriple) : Finite (model R1 t.1) :=
  Nat.finite_of_card_ne_zero (by rw [model_card]; exact pow_ne_zero _ (Fact.out : R1.Prime).ne_zero)
instance finite3 (R : ℕ) [Fact R.Prime] (tag : Fin 5) : Finite (P3.oddModels R tag) :=
  Nat.finite_of_card_ne_zero (by rw [P3.card_oddModels]; exact pow_ne_zero _ (Fact.out : R.Prime).ne_zero)

def productEquiv (t : R23TagTriple) : (C A →* MulAut (R23Kernel R1 R2 R3 t)) ≃
    Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t :=
  (actionProd3Equiv (cop12 h12 t) (cop13 h12 h23 t) (cop23 h23 t)).trans (tupleEquiv t).symm

def tupleOrbitSetoid (t : R23TagTriple) : Setoid (Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t) :=
  Setoid.comap (productEquiv h12 h23 t).symm (ActionOrbitSetoid (R23Kernel R1 R2 R3 t) (C A))

theorem tupleOrbit_iff (t : R23TagTriple)
    (x y : Acts (A:=A) (R1:=R1) (R2:=R2) (R3:=R3) t) :
    (tupleOrbitSetoid h12 h23 t).r x y ↔
      ∃ β : MulAut (C A), ∀ r : Fin 3, ∃ α : MulAut (rowGroup (R1:=R1) (R2:=R2) (R3:=R3) t r),
        A3.Compatible (x r) (y r) α β := by
  let u := (productEquiv h12 h23 t).symm x
  let v := (productEquiv h12 h23 t).symm y
  have hu : productEquiv h12 h23 t u=x := (productEquiv h12 h23 t).apply_symm_apply x
  have hv : productEquiv h12 h23 t v=y := (productEquiv h12 h23 t).apply_symm_apply y
  change ActionOrbitRel u v ↔ _
  unfold ActionOrbitRel
  rw [KernelProductAut.exists_compatible_prod3_iff (cop12 h12 t) (cop13 h12 h23 t) (cop23 h23 t)]
  have hu0 := congrFun hu (0 : Fin 3)
  have hu1 := congrFun hu (1 : Fin 3)
  have hu2 := congrFun hu (2 : Fin 3)
  have hv0 := congrFun hv (0 : Fin 3)
  have hv1 := congrFun hv (1 : Fin 3)
  have hv2 := congrFun hv (2 : Fin 3)
  change actionFactor1 (cop12 h12 t) (cop13 h12 h23 t) (cop23 h23 t) u=x 0 at hu0
  change actionFactor2 (cop12 h12 t) (cop13 h12 h23 t) (cop23 h23 t) u=x 1 at hu1
  change actionFactor3 (cop12 h12 t) (cop13 h12 h23 t) (cop23 h23 t) u=x 2 at hu2
  change actionFactor1 (cop12 h12 t) (cop13 h12 h23 t) (cop23 h23 t) v=y 0 at hv0
  change actionFactor2 (cop12 h12 t) (cop13 h12 h23 t) (cop23 h23 t) v=y 1 at hv1
  change actionFactor3 (cop12 h12 t) (cop13 h12 h23 t) (cop23 h23 t) v=y 2 at hv2
  rw [hu0,hu1,hu2,hv0,hv1,hv2]
  constructor
  · rintro ⟨β,a,b,c,ha,hb,hc⟩
    refine ⟨β,?_⟩
    intro r
    fin_cases r
    · exact ⟨a,ha⟩
    · exact ⟨b,hb⟩
    · exact ⟨c,hc⟩
  · rintro ⟨β,hβ⟩
    obtain ⟨a,ha⟩ := hβ 0
    obtain ⟨b,hb⟩ := hβ 1
    obtain ⟨c,hc⟩ := hβ 2
    exact ⟨β,a,b,c,ha,hb,hc⟩

def quotientEquiv (t : R23TagTriple) :
    Quotient (ActionOrbitSetoid (R23Kernel R1 R2 R3 t) (C A)) ≃
      Quotient (tupleOrbitSetoid (A:=A) h12 h23 t) :=
  Kourovka.A8.ActualActionOrbit.quotientCongr _ _ (productEquiv h12 h23 t) (by
    intro x y
    change _ ↔ (ActionOrbitSetoid (R23Kernel R1 R2 R3 t) (C A)).r _ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply])

#print axioms tupleOrbit_iff
#print axioms quotientEquiv
end Kourovka1599.R23ActionTuple
