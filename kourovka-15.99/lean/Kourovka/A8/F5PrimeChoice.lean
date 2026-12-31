import Kourovka.A8.F5PrimeChoiceBase
noncomputable section
namespace Kourovka.A8.F5PrimeChoice
open Kourovka1599 RowShapes F5GnuFormula
open scoped BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
def actor5 (a1 a2 a3 a4 a5 : ℕ) : Fin 5 → ℕ :=
  ![4*a1+1,6*a2+1,12*a3+1,12*a4+1,4*a5+1]
def actor6 (p : Fin 5 → ℕ) (u : ℕ) : Fin 6 → ℕ :=
  ![p 0,p 1,p 2,p 3,p 4,u]

theorem actor_vector (a1 a2 a3 a4 a5 : ℕ) (h : F5Inputs a1 a2 a3 a4 a5) :
    ∃ p : Fin 6→ℕ,
      (∀ i,(p i).Prime) ∧ (∀ i,19<p i) ∧ Function.Injective p ∧
      (∀ i j,i≠j → ¬p i∣p j-1) ∧
      p 0=4*a1+1 ∧ p 1=6*a2+1 ∧ p 2=12*a3+1 ∧
      p 3=12*a4+1 ∧ p 4=4*a5+1 ∧ 3∣p 5-1 := by
  let q := actor5 a1 a2 a3 a4 a5
  obtain ⟨h0,h1,h2,h3,h4,k01,k02,k03,k04,k12,k13,k14,k23,k24,k34⟩ := h
  have hprime : ∀ i,(q i).Prime := by
    intro i
    fin_cases i
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h4.1
  have hgt : ∀ i,19<q i := by
    intro i
    fin_cases i
    · exact h0.2
    · exact h1.2
    · exact h2.2
    · exact h3.2
    · exact h4.2
  obtain ⟨u,hu,hug,hu3,hn⟩ := exists_large_aux_actor q hprime hgt
  let p := actor6 q u
  refine ⟨p,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,hu3⟩
  · intro i
    fin_cases i
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h4.1
    · exact hu
  · intro i
    fin_cases i
    · exact h0.2
    · exact h1.2
    · exact h2.2
    · exact h3.2
    · exact h4.2
    · exact (hug 0).1.trans (hug 0).2
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (k01.1 hij).elim
      | exact (k01.1 hij.symm).elim
      | exact (k02.1 hij).elim
      | exact (k02.1 hij.symm).elim
      | exact (k03.1 hij).elim
      | exact (k03.1 hij.symm).elim
      | exact (k04.1 hij).elim
      | exact (k04.1 hij.symm).elim
      | exact (k12.1 hij).elim
      | exact (k12.1 hij.symm).elim
      | exact (k13.1 hij).elim
      | exact (k13.1 hij.symm).elim
      | exact (k14.1 hij).elim
      | exact (k14.1 hij.symm).elim
      | exact (k23.1 hij).elim
      | exact (k23.1 hij.symm).elim
      | exact (k24.1 hij).elim
      | exact (k24.1 hij.symm).elim
      | exact (k34.1 hij).elim
      | exact (k34.1 hij.symm).elim
      | exact ((Nat.ne_of_lt (hug 0).2) hij).elim
      | exact ((Nat.ne_of_lt (hug 0).2) hij.symm).elim
      | exact ((Nat.ne_of_lt (hug 1).2) hij).elim
      | exact ((Nat.ne_of_lt (hug 1).2) hij.symm).elim
      | exact ((Nat.ne_of_lt (hug 2).2) hij).elim
      | exact ((Nat.ne_of_lt (hug 2).2) hij.symm).elim
      | exact ((Nat.ne_of_lt (hug 3).2) hij).elim
      | exact ((Nat.ne_of_lt (hug 3).2) hij.symm).elim
      | exact ((Nat.ne_of_lt (hug 4).2) hij).elim
      | exact ((Nat.ne_of_lt (hug 4).2) hij.symm).elim
  · intro i j hne
    fin_cases i <;> fin_cases j <;> first
      | exact (hne rfl).elim
      | exact k01.2.1
      | exact k01.2.2
      | exact k02.2.1
      | exact k02.2.2
      | exact k03.2.1
      | exact k03.2.2
      | exact k04.2.1
      | exact k04.2.2
      | exact k12.2.1
      | exact k12.2.2
      | exact k13.2.1
      | exact k13.2.2
      | exact k14.2.1
      | exact k14.2.2
      | exact k23.2.1
      | exact k23.2.2
      | exact k24.2.1
      | exact k24.2.2
      | exact k34.2.1
      | exact k34.2.2
      | exact (hn 0).1
      | exact (hn 0).2
      | exact (hn 1).1
      | exact (hn 1).2
      | exact (hn 2).1
      | exact (hn 2).2
      | exact (hn 3).1
      | exact (hn 3).2
      | exact (hn 4).1
      | exact (hn 4).2


#print axioms actor_vector
end Kourovka.A8.F5PrimeChoice
