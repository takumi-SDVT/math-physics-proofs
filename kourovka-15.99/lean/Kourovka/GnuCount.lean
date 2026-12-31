import Kourovka.Statement
import Mathlib.SetTheory.Cardinal.NatCard

/-!
Duet. From a classification to a value of `gnu`: if every group of order `n` is isomorphic to
one of `k` pairwise non-isomorphic models, each of order `n`, then `gnu n = k`.
-/

namespace Kourovka1599

/-- The table's carrier, kept apart from `Fin n` so that its own group is the only instance. -/
def TCarrier {n : ℕ} (_T : GroupTable n) : Type := Fin n

instance {n : ℕ} (T : GroupTable n) : Group (TCarrier T) := T.toGroup

theorem tcarrier_mul {n : ℕ} (T : GroupTable n) (a b : TCarrier T) :
    a * b = (T.mul a b : Fin n) := rfl

/-- A bundled group (a model of an isomorphism type). -/
structure GModel where
  carrier : Type
  [inst : Group carrier]

attribute [instance] GModel.inst

instance : CoeSort GModel Type := ⟨GModel.carrier⟩

theorem tableIso_of_mulEquiv {n : ℕ} {S T : GroupTable n} (e : TCarrier S ≃* TCarrier T) :
    S.IsIso T :=
  ⟨e.toEquiv, fun a b => e.map_mul a b⟩

def mulEquiv_of_tableIso {n : ℕ} {S T : GroupTable n} (e : Fin n ≃ Fin n)
    (he : ∀ a b, e (S.mul a b) = T.mul (e a) (e b)) : TCarrier S ≃* TCarrier T :=
  { toEquiv := e, map_mul' := he }

theorem gnu_eq_of_models {n k : ℕ} (hn : 0 < n) (M : Fin k → GModel)
    (hcard : ∀ i, Nat.card (M i) = n)
    (hdist : ∀ i j, Nonempty (M i ≃* M j) → i = j)
    (hall : ∀ (G : Type) [Group G], Nat.card G = n → ∃ i, Nonempty (G ≃* M i)) :
    gnu n = k := by
  classical
  have hT : ∀ T : GroupTable n, ∃ i, Nonempty (TCarrier T ≃* M i) := fun T =>
    hall (TCarrier T) (Nat.card_fin n)
  have huniq : ∀ (T : GroupTable n) i j, Nonempty (TCarrier T ≃* M i) →
      Nonempty (TCarrier T ≃* M j) → i = j := by
    rintro T i j ⟨ei⟩ ⟨ej⟩
    exact hdist i j ⟨ei.symm.trans ej⟩
  let f : GroupClasses n → Fin k :=
    Quotient.lift (fun T => Classical.choose (hT T)) (by
      rintro S T ⟨e, he⟩
      obtain ⟨eT⟩ := Classical.choose_spec (hT T)
      exact huniq S _ _ (Classical.choose_spec (hT S)) ⟨(mulEquiv_of_tableIso e he).trans eT⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      rename_i S T
      apply Quotient.sound
      change Classical.choose (hT S) = Classical.choose (hT T) at hab
      obtain ⟨eS⟩ := Classical.choose_spec (hT S)
      obtain ⟨eT⟩ := Classical.choose_spec (hT T)
      rw [hab] at eS
      exact tableIso_of_mulEquiv (eS.trans eT.symm)
    · intro i
      have hfin : Finite (M i) := Nat.finite_of_card_ne_zero (by rw [hcard i]; omega)
      let eq : (M i) ≃ Fin n := (Finite.equivFin (M i)).trans (finCongr (hcard i))
      let T : GroupTable n := GroupTable.ofGroup eq
      refine ⟨Quotient.mk _ T, ?_⟩
      apply huniq T
      · exact Classical.choose_spec (hT T)
      · refine ⟨⟨eq.symm, fun a b => ?_⟩⟩
        show eq.symm (eq (eq.symm a * eq.symm b)) = eq.symm a * eq.symm b
        rw [Equiv.symm_apply_apply]
  unfold gnu
  rw [Nat.card_eq_of_bijective f hf, Nat.card_fin]

#print axioms gnu_eq_of_models

end Kourovka1599
