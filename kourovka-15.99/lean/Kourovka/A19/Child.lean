import Kourovka.A19.Lift
import Kourovka.A5.PrimeActorFactor
import Mathlib.Algebra.Module.ZMod

namespace Kourovka.A19
open ActorCoordinates Multiplicative Kourovka1599.A5.PrimeActorFactor
variable {p : ℕ} {X Y : Type} [CommGroup X] [CommGroup Y]

abbrev Plane (p : ℕ) := Multiplicative (Fin 2 → ZMod p)

def Child (p : ℕ) (X : Type) [CommGroup X] : Prop :=
  Nonempty (X ≃* C p) ∨ Nonempty (X ≃* C (p^2)) ∨ Nonempty (X ≃* Plane p)

theorem transport (a : X ≃* Y) (h : Lifts p Y) : Lifts p X := by
  intro T _ ht f g hf hg
  have nz (v : X →* T) (hv : v ≠ 1) : v.comp a.symm.toMonoidHom ≠ 1 := by
    intro he
    apply hv
    exact MonoidHom.ext fun x => by simpa using DFunLike.congr_fun he (a x)
  obtain ⟨e,he⟩ := h T ht _ _ (nz f hf) (nz g hg)
  exact ⟨(a.trans e).trans a.symm,fun x => by simpa using he (a x)⟩

variable [hp : Fact p.Prime]

theorem Child.card (c : Child p X) : ∃ n : ℕ, Nat.card X = p^n := by
  unfold Child at c
  rcases c with a|a|a <;> obtain ⟨a⟩ := a
  · exact ⟨1,by rw [Nat.card_congr a.toEquiv,cardC,pow_one]⟩
  · exact ⟨2,by rw [Nat.card_congr a.toEquiv,cardC]⟩
  · refine ⟨2,?_⟩
    rw [Nat.card_congr a.toEquiv]
    change Nat.card (Fin 2 → ZMod p) = _
    simp [Nat.card_eq_fintype_card,ZMod.card]

theorem Child.lifts (c : Child p X) : Lifts p X := by
  unfold Child at c
  rcases c with a|a|a <;> obtain ⟨a⟩ := a
  · exact transport a (cyclicLift p ⟨1, (pow_one p).symm⟩)
  · exact transport a (cyclicLift _ ⟨2,rfl⟩)
  · apply transport a
    apply exponentLift
    intro x
    apply toAdd.injective
    rw [toAdd_pow]
    exact ZModModule.char_nsmul_eq_zero p _

theorem Child.quot (c : Child p X) : ∃ v : X →* C p, ∃ x, v x = g p := by
  unfold Child at c
  rcases c with a|a|a <;> obtain ⟨a⟩ := a
  · exact ⟨a.toMonoidHom,a.symm (g p),a.apply_symm_apply _⟩
  · let v := primeQuot (dvd_pow_self p (by decide : 2 ≠ 0))
    refine ⟨v.comp a.toMonoidHom,a.symm (g _),?_⟩
    simp [v]
  · let v : Plane p →* C p := (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod p) 0).toMultiplicative
    refine ⟨v.comp a.toMonoidHom,a.symm (ofAdd (fun _ => 1)),?_⟩
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,a.apply_symm_apply]
    rfl
end Kourovka.A19
