import Kourovka.A5.ActorOrderRestriction
import Kourovka.A8.RowShapes

/-! Instantiate exact non-elementary actor restrictions for each F5 row.
Only prime p1 may act on row1, and no prime may act on rows2 or3. -/
noncomputable section
namespace Kourovka1599.A5.F5NonElementaryActions
open Kourovka1599.A5.P4Count ActorCoordinates
open Kourovka1599.A5.ActorOrderRestriction
open Kourovka.A8.RowShapes
open scoped BigOperators

variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ j,(p j).Prime) (hA : A=∏ j,p j) (hc : Nat.Coprime R A)

include hp hA in
theorem prime_divisor_actor {y : ℕ} (hy : y.Prime) (hya : y∣A) :
    ∃ j : Fin 6, y=p j := by
  rw [hA] at hya
  obtain ⟨j,_,hj⟩ := (hy.prime.dvd_finsetProd_iff p).mp hya
  exact ⟨j,(Nat.prime_dvd_prime_iff_eq hy (hp j)).mp hj⟩

include hc in
theorem prime_ne_kernel {y : ℕ} (hy : y.Prime) (hya : y∣A) : y≠R := by
  intro e
  have h := (Nat.Prime.coprime_iff_not_dvd (Fact.out : R.Prime)).mp hc
  exact h (e ▸ hya)

theorem high_degree_rows (r : F5Row) (hr : r≠.row1)
    (hord : RowOrderHyp r R p) (j : Fin 6) : 3≤orderOf (R : ZMod (p j)) := by
  have h := hord j
  cases r with
  | row1 => exact (hr rfl).elim
  | row2 =>
    fin_cases j <;> simp [F5Row.entry,F5Row.table,F5OrbitPolynomial.row2] at h <;> omega
  | row3 =>
    fin_cases j <;> simp [F5Row.entry,F5Row.table,F5OrbitPolynomial.row3] at h <;> omega

theorem high_degree_row1 (hord : RowOrderHyp .row1 R p) (j : Fin 6) (hj : j≠0) :
    3≤orderOf (R : ZMod (p j)) := by
  have h := hord j
  fin_cases j <;> simp [F5Row.entry,F5Row.table,F5OrbitPolynomial.row1] at h hj ⊢ <;> omega

include hp hA hc in
theorem row23_trivial (r : F5Row) (hr : r≠.row1) (hord : RowOrderHyp r R p)
    (i : Tag) (he : i≠.inl 0) (ρ : C A →* MulAut (model R i)) : ρ=1 := by
  apply nonelt_trivial_of_high_actor i he _ ρ
  intro y hy hya
  obtain ⟨j,hj⟩ := prime_divisor_actor hp hA hy hya
  refine ⟨prime_ne_kernel hc hy hya,?_⟩
  rw [hj]
  exact high_degree_rows r hr hord j

include hp hA hc in
theorem row1_order_dvd_p1 (hs : Squarefree A) (hord : RowOrderHyp .row1 R p)
    (i : Tag) (he : i≠.inl 0) (ρ : C A →* MulAut (model R i)) :
    orderOf (ρ (g A))∣p 0 := by
  apply nonelt_order_dvd_exception i he hs (hp 0) _ ρ
  intro y hy hya hyn
  obtain ⟨j,hj⟩ := prime_divisor_actor hp hA hy hya
  refine ⟨prime_ne_kernel hc hy hya,?_⟩
  rw [hj]
  exact high_degree_row1 hord j (fun e => hyn (hj.trans (congrArg p e)))

#print axioms row23_trivial
#print axioms row1_order_dvd_p1
end Kourovka1599.A5.F5NonElementaryActions
