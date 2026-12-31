import Kourovka.R23GroupOrbit
import Kourovka.A5.ElementaryModel

/-! Actual group catalogues for root ranks 1 through 4. Rank three
and four are terminal; only the rank-one/two catalogues can serve as
free actor types in a subsequent step. -/
noncomputable section
namespace Kourovka1599.R8RankModels
open ActorCoordinates F5GroupOrbit
variable (p : ℕ) [Fact p.Prime] [Fact (3<p)]

abbrev E (d : ℕ) := Multiplicative (Fin d → ZMod p)

theorem elem_card (d : ℕ) : Nat.card (E p d)=p^d := by
  rw [show Nat.card (E p d) = Nat.card (Fin d → ZMod p) from rfl, Nat.card_fun,Nat.card_fin]
  exact congrArg (fun z : ℕ=>z^d) (by rw [Nat.card_eq_fintype_card,ZMod.card])

theorem elem_pow (d : ℕ) (g : E p d) : g^p=1 := by
  apply Multiplicative.toAdd.injective
  change p • g.toAdd=0
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]

theorem elementary_recognize {G : Type} [Group G] (d : ℕ)
    (hcard : Nat.card G=p^d) (hc : ∀ a b : G,a*b=b*a)
    (hp : ∀ g : G,g^p=1) : Nonempty (G ≃* E p d) := by
  letI : CommGroup G := {(inferInstance : Group G) with mul_comm:=hc}
  letI : Module (ZMod p) (Additive G) :=
    AddCommGroup.zmodModule (fun g=>by
      change Additive.ofMul (g.toMul^p)=0
      rw [hp];rfl)
  have hc' : Nat.card (Additive G)=p^d := hcard
  letI : Finite (Additive G) := Nat.finite_of_card_ne_zero
    (by rw [hc']; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  letI : Fintype (Additive G) := Fintype.ofFinite _
  have hdim : Module.finrank (ZMod p) (Additive G)=d := by
    have h := Module.card_eq_pow_finrank (K:=ZMod p) (V:=Additive G)
    rw [ZMod.card,Fintype.card_eq_nat_card,hc'] at h
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h.symm
  have he : Module.finrank (ZMod p) (Additive G)=
      Module.finrank (ZMod p) (Fin d→ZMod p) := by simpa using hdim
  letI mf : Module.Finite (ZMod p) (Additive G) := Module.Finite.of_finite
  letI ff : Module.Free (ZMod p) (Additive G) := Module.Free.of_divisionRing (ZMod p) (Additive G)
  obtain ⟨e⟩ := @FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (ZMod p) (Additive G)
    (Fin d→ZMod p) _ _ _ ff _ _ _ _ mf _ he
  exact ⟨AddEquiv.toMultiplicativeRight e.toAddEquiv⟩

theorem prime_complete {G : Type} [Group G] (hG : Nat.card G=p) :
    Nonempty (G ≃* C p) := by
  letI : Finite G := Nat.finite_of_card_ne_zero (hG ▸?_)
  · letI : IsCyclic G := isCyclic_of_prime_card hG
    exact mulEquiv_actorC_of_isCyclic (Fact.out : p.Prime).pos hG
  · exact (Fact.out : p.Prime).ne_zero

theorem square_complete {G : Type} [Group G] (hG : Nat.card G=p^2) :
    Nonempty (G ≃* C (p^2)) ∨ Nonempty (G ≃* E p 2) := by
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  by_cases h : IsCyclic G
  · left
    letI := h
    exact mulEquiv_actorC_of_isCyclic (pow_pos (Fact.out : p.Prime).pos _) hG
  · right
    letI : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hG
    apply elementary_recognize p 2 hG mul_comm
    intro g
    have hd := orderOf_dvd_natCard g
    rw [hG] at hd
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
    interval_cases k
    · have ho : g=1 := orderOf_eq_one_iff.mp (by simpa using he)
      simp [ho]
    · have hpow := pow_orderOf_eq_one g
      rw [he,pow_one] at hpow
      exact hpow
    · exact (h (isCyclic_of_orderOf_eq_card g (he.trans hG.symm))).elim

theorem square_distinct : ¬Nonempty (C (p^2) ≃* E p 2) := by
  rintro ⟨e⟩
  have h := elem_pow p 2 (e (g (p^2)))
  rw [← map_pow,← map_one e] at h
  have hv := e.injective h
  change p • (1 : ZMod (p^2))=0 at hv
  rw [nsmul_eq_mul,mul_one] at hv
  have hd := (ZMod.natCast_eq_zero_iff p (p^2)).mp hv
  have hle := Nat.le_of_dvd (Fact.out : p.Prime).pos hd
  have hp := (Fact.out : p.Prime).one_lt
  nlinarith

#print axioms elem_card
#print axioms elementary_recognize
#print axioms prime_complete
#print axioms square_complete
#print axioms square_distinct
end Kourovka1599.R8RankModels
