import Kourovka.R23RowTable
import Kourovka.P3ActorRestriction
import Kourovka.A5.ActorOrderRestriction

/-! Concrete exclusions for every non-elementary lower kernel row. -/
noncomputable section
namespace Kourovka1599.R23ActorRestriction
open R23OrbitPolynomial R23RowTable
open ActorCoordinates A5.P4Count A5.ActorOrderRestriction
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]
variable {p : Fin 3→ℕ} (hp : ∀ i,(p i).Prime) (hA : A=∏ i,p i) (hc : Nat.Coprime R A)

include hp hA in
theorem prime_divisor_actor {y : ℕ} (hy : y.Prime) (hya : y∣A) :
    ∃ i : Fin 3,y=p i := by
  rw [hA] at hya
  obtain ⟨i,_,hi⟩ := (hy.prime.dvd_finsetProd_iff p).mp hya
  exact ⟨i,(Nat.prime_dvd_prime_iff_eq hy (hp i)).mp hi⟩

include hc in
theorem prime_ne_kernel {y : ℕ} (hya : y∣A) (he : y=R) : False := by
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : R.Prime)).mp hc (he ▸ hya)

theorem all_degree_ge_two (m : Mode) (r : Fin 3) (h : RowHyp m r R p) (i : Fin 3) :
    2≤orderOf (R : ZMod (p i)) := by
  have := actual_gt_half h i
  have hd : 3≤dim r := by fin_cases r <;> decide
  omega

theorem row0_high (m : Mode) (h : RowHyp m 0 R p) (i : Fin 3) :
    3≤orderOf (R : ZMod (p i)) := by
  have := h i
  cases m <;> fin_cases i <;> simp [entry] at this <;> omega

include hp hA hc in
theorem row0_nonelt_trivial (m : Mode) (h : RowHyp m 0 R p)
    (i : Tag) (hi : i≠.inl 0) (ρ : C A →* MulAut (model R i)) : ρ=1 := by
  apply nonelt_trivial_of_high_actor i hi _ ρ
  intro y hy hya
  obtain ⟨j,hj⟩ := prime_divisor_actor hp hA hy hya
  refine ⟨fun he=>prime_ne_kernel hc hya he,?_⟩
  rw [hj]
  exact row0_high m h j

include hp hA hc in
theorem p3_inactive_trivial (m : Mode) (r : Fin 3) (h : RowHyp m r R p)
    (i : Fin 5) (hi : i≠2) (hj : i≠3)
    (ρ : C A →* MulAut (P3.oddModels R i)) : ρ=1 := by
  apply P3ActorRestriction.inactive_trivial i hi hj _ ρ
  intro y hy hya
  obtain ⟨j,hj'⟩ := prime_divisor_actor hp hA hy hya
  refine ⟨fun he=>prime_ne_kernel hc hya he,?_⟩
  rw [hj']
  exact all_degree_ge_two m r h j

def heisIndex (m : Mode) (r : Fin 3) : Fin 3 :=
  match m with
  | .odd => if r=1 then 0 else 1
  | .even => if r=1 then 1 else 2

theorem heis_exact_degree (m : Mode) (r : Fin 3) (hr : r≠0) (h : RowHyp m r R p) :
    orderOf (R : ZMod (p (heisIndex m r)))=2 := by
  have hh := h (heisIndex m r)
  cases m <;> fin_cases r <;> first | exact (hr rfl).elim | simpa [entry,heisIndex] using hh

theorem heis_other_high (m : Mode) (r : Fin 3) (hr : r≠0) (h : RowHyp m r R p)
    (i : Fin 3) (hi : i≠heisIndex m r) : 3≤orderOf (R : ZMod (p i)) := by
  have hh := h i
  cases m <;> fin_cases r <;> fin_cases i <;>
    first | exact (hr rfl).elim | exact (hi rfl).elim |
      (simp [entry] at hh; omega)

include hp hA hc in
theorem heis_single_order (hinj : Function.Injective p) (hs : Squarefree A)
    (m : Mode) (r : Fin 3) (hr : r≠0) (h : RowHyp m r R p)
    (ρ : C A →* MulAut (P3.oddModels R 3)) :
    orderOf (ρ (g A))∣p (heisIndex m r) := by
  apply P3ActorRestriction.heisenberg_order_dvd_exception hs (hp _) _ ρ
  intro y hy hya hne
  obtain ⟨i,hi⟩ := prime_divisor_actor hp hA hy hya
  refine ⟨fun he=>prime_ne_kernel hc hya he,?_⟩
  rw [hi]
  apply heis_other_high m r hr h i
  exact fun e=>hne (hi.trans (congrArg p e))

#print axioms row0_nonelt_trivial
#print axioms p3_inactive_trivial
#print axioms heis_single_order
end Kourovka1599.R23ActorRestriction
