import Kourovka.R23SectorSum

/-! Exact original GNU count of the (4,3,3) towers. The arithmetic
polynomial is now obtained from actual group isomorphism classes. -/
noncomputable section
namespace Kourovka1599.R23GnuFormula
open R23OrbitPolynomial R23GroupOrbit R23ActionTuple R23ActualSupport R23SectorSum F5GroupOrbit
open ActorCoordinates
open scoped BigOperators
variable {A R1 R2 R3 : ℕ} [NeZero A]
variable [Fact R1.Prime] [Fact (3<R1)] [Fact R2.Prime] [Fact (3<R2)] [Fact R3.Prime] [Fact (3<R3)]
variable {p : Fin 3→ℕ} (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
variable (hA : A=∏ i,p i) (hc : ∀ r,Nat.Coprime (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) A)
variable (m : Mode) (h : ∀ r,R23RowTable.RowHyp m r (Rvec (R1:=R1) (R2:=R2) (R3:=R3) r) p)
variable (h12 : R1<R2) (h23 : R2<R3)

def sigmaProductEquiv :
    (Σ t : R23TagTriple, Quotient (ActionOrbitSetoid (R23Kernel R1 R2 R3 t) (C A))) ≃
      (Σ t : R23TagTriple, Quotient (tupleOrbitSetoid (A:=A) h12 h23 t)) :=
  Equiv.sigmaCongrRight (quotientEquiv h12 h23)

include hp hinj hA hc h h12 h23 in
theorem gnu_r23_exact (h1 : A<R1) (h2 : A*R1^4<R2) (h3 : A*R1^4*R2^3<R3)
    (hs : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a≤3 → b≤3 → a+b≠0 → ¬R2^a*R3^b≡1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a≤4 → b≤3 → a+b≠0 → ¬R1^a*R3^b≡1 [MOD R2])
    (a b c : ℕ) (p0 : p 0=6*a+1) (p1 : p 1=4*b+1) (p2 : p 2=6*c+1) :
    gnu (A*R1^4*R2^3*R3^3) = (if m=.odd then 1039 else 1030)+16*a+16*b+34*c := by
  rw [r23_gnu_eq_card_sigma h1 h2 h3 hs hcop hc1 hc2]
  rw [Nat.card_congr (sigmaProductEquiv (A:=A) h12 h23)]
  exact actual_total hp hinj hA hc m h h12 h23 a b c p0 p1 p2

#print axioms sigmaProductEquiv
#print axioms gnu_r23_exact
end Kourovka1599.R23GnuFormula
