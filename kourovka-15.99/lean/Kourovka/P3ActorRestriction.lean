import Kourovka.P3InactiveAbelian
import Kourovka.P3InactiveSemidirect
import Kourovka.P3HeisenbergHighDegree
import Kourovka.A5.ActorOrderRestriction

/-! Restrict actual cyclic actors on the p³ models in the lower R2/R3
construction. The only possible non-elementary active row is the
Heisenberg model with a degree-two actor. -/
noncomputable section
namespace Kourovka1599.P3ActorRestriction
open P3 ActorCoordinates
open Kourovka1599.A5.HighDegreeExclusion
open Kourovka1599.A5.ActorOrderRestriction
variable {R x A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]

theorem coprime_of_deg_ge_two (hx : x.Prime) (hxp : x≠R)
    (hd : 2≤orderOf (R : ZMod x)) : x.Coprime (R*(R-1)) := by
  letI : Fact x.Prime := ⟨hx⟩
  apply (hx.coprime_iff_not_dvd).mpr
  intro h
  rcases hx.dvd_mul.mp h with h|h
  · exact hxp ((Nat.prime_dvd_prime_iff_eq hx (Fact.out : R.Prime)).mp h)
  · have h' : x∣R^1-1 := by simpa using h
    have h'' := (dvd_pow_sub_one_iff (p:=R) (x:=x) 1).mp h'
    exact (by omega : ¬orderOf (R : ZMod x)≤1) (Nat.le_of_dvd (by decide) h'')

theorem inactive_no_order (i : Fin 5) (hi : i≠2) (hj : i≠3)
    (hx : x.Prime) (hxp : x≠R) (hd : 2≤orderOf (R : ZMod x))
    (σ : MulAut (oddModels R i)) : orderOf σ≠x := by
  intro h
  have hp : σ^x=1 := by rw [← h]; exact pow_orderOf_eq_one _
  have hc := coprime_of_deg_ge_two (R:=R) hx hxp hd
  have htr : σ=1 := by
    fin_cases i
    · exact P3InactiveAbelian.M1_trivial _ hp hc
    · exact P3InactiveAbelian.M2_trivial _ hp hc
    · exact (hi rfl).elim
    · exact (hj rfl).elim
    · exact P3InactiveSemidirect.semidirect_trivial R _ hp hc
  exact hx.ne_one (by simpa [htr] using h.symm)

theorem inactive_trivial (i : Fin 5) (hi : i≠2) (hj : i≠3)
    (h : ∀ y,y.Prime → y∣A → y≠R ∧ 2≤orderOf (R : ZMod y))
    (ρ : C A →* MulAut (oddModels R i)) : ρ=1 := by
  letI : Finite (oddModels R i) := Nat.finite_of_card_ne_zero (by
    rw [card_oddModels]; exact pow_ne_zero _ (Fact.out : R.Prime).ne_zero)
  apply (atGen_eq_one_iff ρ).mp
  apply order_eq_one_of_no_prime_order (NeZero.pos A) (ρ (g A))
    (orderOf_dvd_iff_pow_eq_one.mpr (map_pow_card ρ))
  intro y hy hd σ
  exact inactive_no_order i hi hj hy (h y hy hd).1 (h y hy hd).2 σ

theorem heisenberg_trivial_of_high (h : ∀ y,y.Prime → y∣A → y≠R ∧
    3≤orderOf (R : ZMod y)) (ρ : C A →* MulAut (oddModels R 3)) : ρ=1 := by
  letI : Finite (oddModels R 3) := Nat.finite_of_card_ne_zero (by
    rw [card_oddModels]; exact pow_ne_zero _ (Fact.out : R.Prime).ne_zero)
  apply (atGen_eq_one_iff ρ).mp
  apply order_eq_one_of_no_prime_order (NeZero.pos A) (ρ (g A))
    (orderOf_dvd_iff_pow_eq_one.mpr (map_pow_card ρ))
  intro y hy hd σ
  letI : Fact y.Prime := ⟨hy⟩
  exact P3HeisenbergHighDegree.high_no_order (h y hy hd).1 (h y hy hd).2 σ

theorem heisenberg_order_dvd_exception (hs : Squarefree A) (hx : x.Prime)
    (h : ∀ y,y.Prime → y∣A → y≠x → y≠R ∧ 3≤orderOf (R : ZMod y))
    (ρ : C A →* MulAut (oddModels R 3)) : orderOf (ρ (g A))∣x := by
  letI : Finite (oddModels R 3) := Nat.finite_of_card_ne_zero (by
    rw [card_oddModels]; exact pow_ne_zero _ (Fact.out : R.Prime).ne_zero)
  apply order_dvd_single_prime hs hx (ρ (g A))
    (orderOf_dvd_iff_pow_eq_one.mpr (map_pow_card ρ))
  intro y hy hd hne σ
  letI : Fact y.Prime := ⟨hy⟩
  exact P3HeisenbergHighDegree.high_no_order (h y hy hd hne).1 (h y hy hd hne).2 σ

#print axioms inactive_trivial
#print axioms heisenberg_trivial_of_high
#print axioms heisenberg_order_dvd_exception
end Kourovka1599.P3ActorRestriction
