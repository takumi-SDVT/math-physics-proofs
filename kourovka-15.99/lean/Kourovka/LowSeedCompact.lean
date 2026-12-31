import Kourovka.LowSeedPairs
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Kourovka1599.LowSeedCompact
open LowSeedPairs

def Good (X R : Nat) (p q : Fin 3 → Nat) : Prop :=
  (∀ i, X ≤ p i) ∧ (∀ i, X ≤ q i) ∧
  (∀ i, 2*p i ≤ 3*X) ∧ (∀ i, 2*q i ≤ 3*X) ∧
  (∀ i, p i % 6 = 1) ∧ (∀ i, q i % 4 = 1) ∧
  (∀ i, p i ≠ q i) ∧ Function.Injective p ∧ Function.Injective q ∧
  (∀ i, (p i-1)/6+(q i-1)/4 = R)

instance (X R : Nat) (p q : Fin 3 → Nat) : Decidable (Good X R p q) := by
  unfold Good
  infer_instance

theorem primes3 (a b c : Nat) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    ∀ i : Fin 3, (![a,b,c] i).Prime := by
  intro i
  fin_cases i <;> assumption

def ofGood (X R : Nat) (p q : Fin 3 → Nat)
    (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hg : Good X R p q) : Seed X R := by
  rcases hg with ⟨lp,lq,up,uq,mp,mq,ne,ip,iq,sm⟩
  exact ⟨p,q,hp,hq,lp,lq,up,uq,mp,mq,ne,ip,iq,sm⟩

#print axioms primes3
#print axioms ofGood
end Kourovka1599.LowSeedCompact
