import Kourovka.F5GroupOrbit
import Kourovka.A8.ActualSectorSum

/-! Connect G17's exact group-isomorphism classes to the proved actual
simultaneous-action orbit polynomial, with no independent per-row actor
reparametrization. -/
noncomputable section
namespace Kourovka.A8.F5GnuFormula
open Kourovka1599 Kourovka1599.A5.P4Count Kourovka1599.F5GroupOrbit
open ActorCoordinates KernelProductAut RowShapes ActualRowSupport ActualActionOrbit ActualSectorSum
open scoped BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {A : ℕ} [NeZero A] (R : F5Row → ℕ)
variable [∀ r, Fact (R r).Prime] [∀ r, Fact (3<R r)]
variable (h12 : R .row1 < R .row2) (h23 : R .row2 < R .row3)

def actsTripleEquiv (t : F5Row → Tag) :
    Acts (A:=A) R t ≃
      (C A →* MulAut (model (R .row1) (t .row1))) ×
        (C A →* MulAut (model (R .row2) (t .row2))) ×
        (C A →* MulAut (model (R .row3) (t .row3))) where
  toFun x := (x .row1,x .row2,x .row3)
  invFun x r := match r with
    | .row1 => x.1
    | .row2 => x.2.1
    | .row3 => x.2.2
  left_inv x := by funext r; cases r <;> rfl
  right_inv x := rfl

def RpairCoprime (r s : F5Row) (hne : R r ≠ R s) (i j : Tag) :
    Nat.Coprime (Nat.card (model (R r) i)) (Nat.card (model (R s) j)) := by
  rw [model_card,model_card]
  exact ((Nat.coprime_primes (Fact.out : (R r).Prime) (Fact.out : (R s).Prime)).mpr hne).pow 4 4

def productActionEquiv (t : F5TagTriple) :
    (C A →* MulAut (F5Kernel (R .row1) (R .row2) (R .row3) t)) ≃
      Acts (A:=A) R (tagTripleEquiv.symm t) := by
  letI : Finite (model (R .row1) t.1) := Nat.finite_of_card_ne_zero (by rw [model_card]; exact pow_ne_zero _ (Fact.out : (R .row1).Prime).ne_zero)
  letI : Finite (model (R .row2) t.2.1) := Nat.finite_of_card_ne_zero (by rw [model_card]; exact pow_ne_zero _ (Fact.out : (R .row2).Prime).ne_zero)
  letI : Finite (model (R .row3) t.2.2) := Nat.finite_of_card_ne_zero (by rw [model_card]; exact pow_ne_zero _ (Fact.out : (R .row3).Prime).ne_zero)
  exact (actionProd3Equiv (RpairCoprime R .row1 .row2 h12.ne t.1 t.2.1)
    (RpairCoprime R .row1 .row3 (h12.trans h23).ne t.1 t.2.2)
    (RpairCoprime R .row2 .row3 h23.ne t.2.1 t.2.2)).trans (actsTripleEquiv R (tagTripleEquiv.symm t)).symm

include h12 h23 in
theorem productAction_rel_iff (t : F5TagTriple)
    (x y : C A →* MulAut (F5Kernel (R .row1) (R .row2) (R .row3) t)) :
    (ActionOrbitSetoid (F5Kernel (R .row1) (R .row2) (R .row3) t) (C A)).r x y ↔
      (orbitSetoid (A:=A) R (tagTripleEquiv.symm t)).r
        (productActionEquiv R h12 h23 t x) (productActionEquiv R h12 h23 t y) := by
  rw [show (ActionOrbitSetoid (F5Kernel (R .row1) (R .row2) (R .row3) t) (C A)).r x y = ActionOrbitRel x y from rfl]
  have hh := actionOrbitRel_f5Kernel_iff_shared_beta h12 h23 t x y
  dsimp only at hh
  rw [hh]
  constructor
  · rintro ⟨β,a1,a2,a3,h1,h2,h3⟩
    refine ⟨β,fun r => ?_⟩
    cases r
    · exact ⟨a1,h1⟩
    · exact ⟨a2,h2⟩
    · exact ⟨a3,h3⟩
  · rintro ⟨β,hβ⟩
    obtain ⟨a1,h1⟩ := hβ .row1
    obtain ⟨a2,h2⟩ := hβ .row2
    obtain ⟨a3,h3⟩ := hβ .row3
    exact ⟨β,a1,a2,a3,h1,h2,h3⟩

def productQuotEquiv (t : F5TagTriple) :
    Quotient (ActionOrbitSetoid (F5Kernel (R .row1) (R .row2) (R .row3) t) (C A)) ≃
      Quotient (orbitSetoid (A:=A) R (tagTripleEquiv.symm t)) :=
  quotientCongr _ _ (productActionEquiv R h12 h23 t) (productAction_rel_iff R h12 h23 t)

def sigmaProductEquiv :
    (Σ t : F5TagTriple, Quotient (ActionOrbitSetoid (F5Kernel (R .row1) (R .row2) (R .row3) t) (C A))) ≃
      (Σ t : F5Row → Tag, Quotient (orbitSetoid (A:=A) R t)) :=
  Equiv.sigmaCongr tagTripleEquiv.symm (productQuotEquiv (A:=A) R h12 h23)

variable {p : Fin 6 → ℕ} (hp : ∀ j,(p j).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ j,p j) (hc : ∀ r, Nat.Coprime (R r) A)
variable (hr : ∀ r, RowOrderHyp r (R r) p)

include hp hinj hA hc hr h12 h23 in
theorem gnu_f5_exact
    (h1 : A < R .row1) (h2 : A * (R .row1)^4 < R .row2)
    (h3 : A * (R .row1)^4 * (R .row2)^4 < R .row3)
    (hs : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a≤4 → b≤4 → a+b≠0 →
      ¬ (R .row2)^a * (R .row3)^b ≡ 1 [MOD R .row1])
    (hc2 : ∀ a b : ℕ, a≤4 → b≤4 → a+b≠0 →
      ¬ (R .row1)^a * (R .row3)^b ≡ 1 [MOD R .row2])
    (a1 a2 a3 a4 a5 : ℕ) (ha1 : 0<a1)
    (p1 : p 0=4*a1+1) (p2 : p 1=6*a2+1) (p3 : p 2=12*a3+1)
    (p4 : p 3=12*a4+1) (p5 : p 4=4*a5+1) :
    gnu (A * (R .row1)^4 * (R .row2)^4 * (R .row3)^4) =
      9410+323*a1+76*a2+38*a3+136*a4+68*a5 := by
  rw [f5_gnu_eq_card_sigma h1 h2 h3 hs hcop hc1 hc2]
  rw [Nat.card_congr (sigmaProductEquiv (A:=A) R h12 h23)]
  exact actual_total_action_count hp hinj hA R hc hr hs a1 a2 a3 a4 a5 ha1 p1 p2 p3 p4 p5

#print axioms productAction_rel_iff
#print axioms sigmaProductEquiv
#print axioms gnu_f5_exact
end Kourovka.A8.F5GnuFormula
