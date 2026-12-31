import Kourovka.A5.CentralActorPlane
import Kourovka.A5.CentralSL2Lift
import Kourovka.A5.AbelianActorPlanes
import Kourovka.A8.PrimeLinearElement

/-! The two eligible central-order-p² nonabelian types have nontrivial
prime actor actions; the other four have none. All nontrivial actions
on each eligible type are equivalent. -/
noncomputable section
namespace Kourovka1599.A5.CentralActorCount
open Kourovka.A5.CentralModels
open Kourovka1599.A5.CentralPower Kourovka1599.A5.CentralActorPlane
open Kourovka.A5.CentralSL2Lift Kourovka.A8.PrimeLinearElement
open Kourovka1599.A5.AbelianActorPlanes
open Subgroup

variable {p x : ℕ} [Fact p.Prime] [Fact (3 < p)]

def context (i : I) : BranchIContext (IModel p i) p := by
  have h := Kourovka.A5.CentralModels.model (Fact.out : p.Prime) (Fact.out : 3<p) i
  refine ⟨Fact.out,h.1,h.2.2.1,?_⟩
  intro hc
  obtain ⟨a,b,hab⟩ := h.2.1
  exact hab (hc.is_comm.comm a b)

theorem compatible_central {G A : Type*} [Group G] [Finite G] [Group A]
    (ctx : BranchIContext G p) (hx : x.Prime) (hndvd : ¬ x ∣ p*(p-1))
    (ca : Nat.card A=x) (ρ σ : A →* MulAut G) (hρ : ρ ≠ 1) (hσ : σ ≠ 1) :
    ∃ α β, A3.Compatible ρ σ α β := by
  letI : Fact x.Prime := ⟨hx⟩
  letI : CommGroup (G ⧸ center G) := quotientCommGroup ctx
  letI : Module (ZMod p) (Additive (G ⧸ center G)) := quotientZModModule ctx
  letI : Nontrivial (Additive (G ⧸ center G)) := quotient_nontrivial ctx
  exact Kourovka1599.PlaneOrbit.compatible (pi ctx) (pi_free ctx hx hndvd)
    (Kourovka1599.SeriesAction.actor_cast_ne_zero hx hndvd) ca hρ hσ

theorem exists_C0_E0 (hx : x.Prime) (hdiv : x ∣ p+1) (hndvd : ¬ x ∣ p-1) :
    (∃ σ : MulAut (IModel p .C0), orderOf σ = x) ∧
    (∃ σ : MulAut (IModel p .E0), orderOf σ = x) := by
  obtain ⟨S,hS,hd⟩ := exists_det_one_plane_element (p:=p)
    (Fin 2 → ZMod p) (by simp) hx hdiv hndvd
  have hd' : LinearMap.det S.toLinearMap = 1 := by
    rw [← LinearEquiv.coe_det,hd]; rfl
  obtain ⟨a,ha,_⟩ := exists_lift_C0_of_fin2Equiv p (Fact.out : p.Prime)
    (Fact.out : 3<p) S hd'
  obtain ⟨b,hb,_⟩ := exists_lift_E0_of_fin2Equiv p (Fact.out : p.Prime)
    (Fact.out : 3<p) S hd'
  exact ⟨⟨a,ha.trans hS⟩,⟨b,hb.trans hS⟩⟩

theorem card_powers_eq_one_of_qZero {G : Type} [Group G]
    (hz : CenterKilled p G) (hq : QZero p G) : Nat.card (powers p G) = 1 := by
  have hs : powers p G = {1} := by
    ext z
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨t,ht,he⟩ := hq g
      change g^p ∈ ({1} : Set G)
      rw [← he,hz t ht]
      simp
    · intro h
      have : z = 1 := Set.mem_singleton_iff.mp h
      subst z
      exact ⟨1,one_pow _⟩
  rw [hs]
  simp

theorem exists_order_iff (i : I) (hx : x.Prime) (hdiv : x ∣ p+1)
    (hndvd : ¬ x ∣ p*(p-1)) :
    (∃ σ : MulAut (IModel p i), orderOf σ = x) ↔ i=.C0 ∨ i=.E0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3<p := Fact.out
  have hn : ¬ x ∣ p-1 := fun h => hndvd (dvd_mul_of_dvd_right h p)
  have hE := exists_C0_E0 (p:=p) hx hdiv hn
  constructor
  · intro h
    have hq := qZero_of_exists_orderOf (context (p:=p) i) hx hndvd h
    have ht := (Kourovka.A5.CentralModels.model hp hp3 i).2.2.2
    cases i with
    | C0 => exact Or.inl rfl
    | E0 => exact Or.inr rfl
    | C1 => exact (ht.2 hq).elim
    | EL =>
      have he := card_powers_eq_one_of_qZero ht.1 hq
      exact (hp.ne_one (ht.2.1.symm.trans he)).elim
    | ET =>
      have he := card_powers_eq_one_of_qZero ht.1 hq
      exact (hp.ne_one (ht.2.1.symm.trans he)).elim
    | E2 =>
      have he := card_powers_eq_one_of_qZero ht.1 hq
      have : p^2=1 := ht.2.symm.trans he
      exfalso
      nlinarith [hp.one_lt]
  · rintro (rfl|rfl)
    · exact hE.1
    · exact hE.2

theorem nontrivial_hom_order {G A : Type*} [Group G] [Group A] [Finite A]
    (hx : x.Prime) (ca : Nat.card A=x) (ρ : A →* G) (hρ : ρ ≠ 1) :
    ∃ σ : G, orderOf σ=x := by
  have hh : ∃ a, ρ a ≠ 1 := by
    by_contra! h
    apply hρ
    ext a
    exact h a
  obtain ⟨a,ha⟩ := hh
  letI : Fact x.Prime := ⟨hx⟩
  refine ⟨ρ a,orderOf_eq_prime ?_ ha⟩
  rw [← map_pow,← ca,pow_card_eq_one',map_one]

theorem nontrivial_action_iff (i : I) (hx : x.Prime) (hdiv : x ∣ p+1)
    (hndvd : ¬ x ∣ p*(p-1)) :
    (∃ ρ : Multiplicative (ZMod x) →* MulAut (IModel p i), ρ ≠ 1) ↔ i=.C0 ∨ i=.E0 := by
  letI : Fact x.Prime := ⟨hx⟩
  rw [← exists_order_iff (p:=p) i hx hdiv hndvd]
  constructor
  · rintro ⟨ρ,hρ⟩
    exact nontrivial_hom_order hx (natCard_multiplicative_zmod x) ρ hρ
  · rintro ⟨σ,hσ⟩
    exact exists_nontrivial_hom_of_orderOf hx hσ

#print axioms context
#print axioms compatible_central
#print axioms exists_order_iff
#print axioms nontrivial_action_iff
end Kourovka1599.A5.CentralActorCount
