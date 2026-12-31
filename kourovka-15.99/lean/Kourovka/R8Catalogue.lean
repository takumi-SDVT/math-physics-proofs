import Kourovka.R8CrossIso
import Kourovka.R8RankModels
import Kourovka.A8.LowElementaryAction

/-! Finite catalogues of actual groups, with exact cardinality,
completeness and pairwise nonisomorphism. The largest-node extension
is indexed by the actual kernel tag, actual child-group tag, and
unmarked action orbits. No numerical recurrence is assumed. -/
noncomputable section
namespace Kourovka1599.R8Catalogue
open Subgroup SemidirectProduct F5GroupOrbit

structure Catalogue (n : ℕ) where
  pos : 0<n
  I : Type
  [finiteI : Finite I]
  model : I→GModel
  card_eq : ∀ i,Nat.card (model i)=n
  distinct : ∀ i j,Nonempty (model i ≃* model j) → i=j
  complete : ∀ (G : Type) [Group G], Nat.card G=n → ∃ i,Nonempty (G ≃* model i)

attribute [instance] Catalogue.finiteI
instance {n : ℕ} (C : Catalogue n) (i : C.I) : Finite (C.model i) :=
  Nat.finite_of_card_ne_zero (by rw [C.card_eq]; exact C.pos.ne')

theorem gnu_eq {n : ℕ} (C : Catalogue n) : gnu n=Nat.card C.I := by
  let e := Finite.equivFin C.I
  exact gnu_eq_of_models C.pos (C.model ∘ e.symm)
    (fun i=>C.card_eq _) (fun i j hij=>e.symm.injective (C.distinct _ _ hij))
    (fun G _ hG=>by
      obtain ⟨i,hi⟩ := C.complete G hG
      refine ⟨e i,?_⟩
      change Nonempty (G ≃* C.model (e.symm (e i)))
      rw [Equiv.symm_apply_apply]
      exact hi)

abbrev SDIndex {n m : ℕ} (K : Catalogue n) (H : Catalogue m) :=
  Σ i : K.I, Σ j : H.I, Quotient (ActionOrbitSetoid (K.model i) (H.model j))

def sdModel {n m : ℕ} (K : Catalogue n) (H : Catalogue m) (t : SDIndex K H) : GModel :=
  ⟨(K.model t.1) ⋊[t.2.2.out] (H.model t.2.1)⟩

theorem sdModel_card {n m : ℕ} (K : Catalogue n) (H : Catalogue m) (t : SDIndex K H) :
    Nat.card (sdModel K H t)=n*m := by
  change Nat.card (_ ⋊[t.2.2.out] _)=n*m
  rw [SemidirectProduct.card,K.card_eq,H.card_eq]

theorem sdModel_distinct {n m : ℕ} (K : Catalogue n) (H : Catalogue m)
    (hc : n.Coprime m) (hnil : ∀ i,Group.IsNilpotent (K.model i))
    (t t' : SDIndex K H) (he : Nonempty (sdModel K H t ≃* sdModel K H t')) : t=t' := by
  rcases t with ⟨i,j,a⟩
  rcases t' with ⟨i',j',b⟩
  obtain ⟨e⟩ := he
  change (K.model i) ⋊[a.out] (H.model j) ≃* (K.model i') ⋊[b.out] (H.model j') at e
  have hc1 : (Nat.card (K.model i)).Coprime (Nat.card (H.model j')) := by rw [K.card_eq,H.card_eq];exact hc
  have hc2 : (Nat.card (K.model i')).Coprime (Nat.card (H.model j)) := by rw [K.card_eq,H.card_eq];exact hc
  have hi := K.distinct i i' (R8CrossIso.kernel_iso hc1 hc2 e)
  have hj := H.distinct j j' ⟨R8CrossIso.actor_iso hc1 hc2 e⟩
  subst i'
  subst j'
  letI := hnil i
  have hrel : ActionOrbitRel a.out b.out := (iso_iff_orbit_nilpotent hc1 _ _).mp ⟨e⟩
  have heq : a=b := by
    rw [← Quotient.out_eq a,← Quotient.out_eq b]
    exact Quotient.sound hrel
  subst b
  rfl

theorem sdModel_complete {q d m : ℕ} (K : Catalogue (q^d)) (H : Catalogue m)
    (hq : q.Prime) (hbig : m<q) (G : Type) [Group G] (hG : Nat.card G=q^d*m) :
    ∃ t : SDIndex K H, Nonempty (G ≃* sdModel K H t) := by
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos K.pos H.pos).ne')
  obtain ⟨P,C,hPn,hP,hC,_,hcompl,⟨e⟩⟩ := R8ForestSplit.largest_split hq H.pos hbig hG
  letI := hPn
  obtain ⟨i,⟨ei⟩⟩ := K.complete (↑P) hP
  obtain ⟨j,⟨ej⟩⟩ := H.complete (↑C) hC
  let ρ : C →* MulAut P := (P.normalizerMonoidHom).comp (inclusion (P.normalizer_eq_top ▸ le_top))
  let τ := transportAction ρ ei ej
  let a : Quotient (ActionOrbitSetoid (K.model i) (H.model j)) := Quotient.mk _ τ
  have hrel : ActionOrbitRel τ a.out := Quotient.exact (Quotient.out_eq a).symm
  obtain ⟨α,β,h⟩ := hrel
  exact ⟨⟨i,j,a⟩,⟨(e.symm.trans (semidirectTransportIso ρ ei ej)).trans (A3.semidirectIso α β h)⟩⟩

def extend {q d m : ℕ} (K : Catalogue (q^d)) (H : Catalogue m)
    (hq : q.Prime) (hbig : m<q) : Catalogue (q^d*m) where
  pos := Nat.mul_pos K.pos H.pos
  I := SDIndex K H
  finiteI := by
    letI (i : K.I) : ∀ j : H.I, Finite (Quotient (ActionOrbitSetoid (K.model i) (H.model j))) := by
      intro j
      letI : Finite (MulAut (K.model i)) := Finite.of_injective
        (fun a : MulAut (K.model i)=> (a : K.model i→K.model i)) DFunLike.coe_injective
      letI : Finite (H.model j →* MulAut (K.model i)) := Finite.of_injective
        (fun f : H.model j →* MulAut (K.model i) => (f : H.model j→MulAut (K.model i))) DFunLike.coe_injective
      exact Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
    change Finite (Σ i : K.I, Σ j : H.I, Quotient (ActionOrbitSetoid (K.model i) (H.model j)))
    infer_instance
  model := sdModel K H
  card_eq := sdModel_card K H
  distinct := sdModel_distinct K H ((hq.coprime_iff_not_dvd.mpr
    (not_dvd_of_lt_prime hq H.pos hbig)).pow_left d)
    (fun i => by
      letI : Fact q.Prime := ⟨hq⟩
      exact (IsPGroup.of_card (K.card_eq i)).isNilpotent)
  complete := sdModel_complete K H hq hbig

#print axioms gnu_eq
#print axioms sdModel_card
#print axioms sdModel_distinct
#print axioms sdModel_complete
#print axioms extend
end Kourovka1599.R8Catalogue
