import Kourovka.A5.F5NonElementaryActions
import Kourovka.A5.PrimeActorFactor

/-! On row 1, exactly four non-elementary kernel tags permit a nontrivial
action. Each has one orbit, compatible for any global actor unit with the
required single coordinate. On rows 2 and 3 non-elementary actions vanish. -/
noncomputable section
namespace Kourovka1599.A5.F5NonElementaryOrbit
open Kourovka1599.A5.P4Count Kourovka1599.A5.LocalDegreeTwo
open Kourovka1599.A5.F5NonElementaryActions Kourovka1599.A5.PrimeActorFactor
open Kourovka1599.A5.HighDegreeExclusion
open ActorCoordinates Kourovka.A8.RowShapes Kourovka.A8.FactorLabelTransport
open scoped BigOperators
variable {R A : ℕ} [Fact R.Prime] [Fact (3<R)] [NeZero A]
variable {p : Fin 6 → ℕ} (hp : ∀ j,(p j).Prime) (hA : A=∏ j,p j) (hc : Nat.Coprime R A)
variable (hs : Squarefree A) (hord : RowOrderHyp .row1 R p)

include hp hc hA hord in
theorem degree_two_hyp : p 0∣R+1 ∧ ¬ p 0∣R*(R-1) := by
  letI : Fact (p 0).Prime := ⟨hp 0⟩
  have ho := (rowOrderHyp_row1_iff R p).mp hord |>.1
  have hdiv : p 0∣R^2-1 := (dvd_pow_sub_one_iff (p:=R) (x:=p 0) 2).mpr (by rw [ho])
  have hnot : ¬ p 0∣R-1 := by
    intro h
    have h' := (dvd_pow_sub_one_iff (p:=R) (x:=p 0) 1).mp (by simpa using h)
    rw [ho] at h'
    omega
  have hprod : R^2-1=(R+1)*(R-1) := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : R.Prime).ne_zero
    have hh : (z+1)^2=(z+2)*z+1 := by ring
    change (z+1)^2-1=(z+2)*z
    rw [hh,Nat.add_sub_cancel]
  rw [hprod] at hdiv
  have hz : ¬ p 0∣R := by
    have c := hc.coprime_dvd_right (pdvd hA 0)
    exact (Nat.Prime.coprime_iff_not_dvd (hp 0)).mp c.symm
  exact ⟨((hp 0).dvd_mul.mp hdiv).resolve_right hnot,fun h => ((hp 0).dvd_mul.mp h).elim hz hnot⟩

include hp hA hc hs hord in
theorem row1_active_iff (i : Tag) (he : i≠.inl 0) :
    (∃ ρ : C A →* MulAut (model R i),ρ≠1) ↔ active i := by
  letI : Fact (p 0).Prime := ⟨hp 0⟩
  have h := degree_two_hyp hp hA hc hord
  rw [← eligible_iff R (p 0) i he h.1 h.2]
  constructor
  · rintro ⟨ρ, hρ⟩
    have hpow := orderOf_dvd_iff_pow_eq_one.mp (row1_order_dvd_p1 hp hA hc hs hord i he ρ)
    refine ⟨deflate ρ hpow,?_⟩
    intro hz
    apply hρ
    rw [← inflate_deflate (pdvd hA 0) ρ hpow,hz]
    rfl
  · rintro ⟨ρ,hρ⟩
    exact ⟨inflate (pdvd hA 0) ρ,fun hz => hρ ((inflate_eq_one_iff (pdvd hA 0) ρ).mp hz)⟩

include hp hA hc hs hord in
theorem row1_compatible_on_coordinate (i : Tag) (he : i≠.inl 0)
    (ρ σ : C A →* MulAut (model R i)) (hr : ρ≠1) (hσ : σ≠1) :
    ∃ α : MulAut (model R i), ∃ b : (ZMod (p 0))ˣ,
      ∀ u : (ZMod A)ˣ, unitLabels hA u 0=b →
      A3.Compatible ρ σ α ((actorUnits A).symm u) := by
  letI : Fact (p 0).Prime := ⟨hp 0⟩
  have h := degree_two_hyp hp hA hc hord
  have ha := (row1_active_iff hp hA hc hs hord i he).mp ⟨ρ,hr⟩
  have hρp := orderOf_dvd_iff_pow_eq_one.mp (row1_order_dvd_p1 hp hA hc hs hord i he ρ)
  have hσp := orderOf_dvd_iff_pow_eq_one.mp (row1_order_dvd_p1 hp hA hc hs hord i he σ)
  let r := deflate ρ hρp
  let s := deflate σ hσp
  have er : inflate (pdvd hA 0) r=ρ := inflate_deflate _ _ _
  have es : inflate (pdvd hA 0) s=σ := inflate_deflate _ _ _
  have hr' : r≠1 := by
    intro hz
    apply hr
    rw [← er,hz]
    rfl
  have hs' : s≠1 := by
    intro hz
    apply hσ
    rw [← es,hz]
    rfl
  obtain ⟨α,β,hc'⟩ := compatible_active R (p 0) i ha h.1 h.2 r s hr' hs'
  refine ⟨α,actorUnits (p 0) β,fun u hu => ?_⟩
  rw [← er,← es,compatible_inflate_iff hA 0 r s α u, hu, MulEquiv.symm_apply_apply]
  exact hc'

#print axioms row1_active_iff
#print axioms row1_compatible_on_coordinate
end Kourovka1599.A5.F5NonElementaryOrbit
