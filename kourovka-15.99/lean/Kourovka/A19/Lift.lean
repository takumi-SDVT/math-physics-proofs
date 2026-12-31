import Kourovka.A19.Align
import Kourovka.ActorCoordinates

namespace Kourovka.A19
open ActorCoordinates Multiplicative
variable {p : ℕ} [hp : Fact p.Prime]

theorem cardC (n : ℕ) [NeZero n] : Nat.card (C n) = n := by
  change Nat.card (ZMod n) = n
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem cyclicLift (n : ℕ) [NeZero n] (hn : ∃ k : ℕ, n = p^k) : Lifts p (C n) := by
  intro T _ ht f u hf hu
  have hu' : u (g n) ≠ 1 := fun h => hu (ActorCoordinates.hom_ext n h)
  obtain ⟨m,hm⟩ := mem_powers_of_prime_card ht (g' := f (g n)) hu'
  change u (g n) ^ m = f (g n) at hm
  have hc : (Nat.card (C n)).Coprime m := by
    rw [cardC, hn.choose_spec]
    apply Nat.Coprime.pow_left
    apply hp.out.coprime_iff_not_dvd.mpr
    rintro ⟨k,rfl⟩
    apply hf
    apply ActorCoordinates.hom_ext n
    change f (g n) = 1
    rw [← hm, pow_mul, ← ht, pow_card_eq_one', one_pow]
  let e : MulAut (C n) := { powCoprime hc with
    map_mul' := fun a b => mul_pow a b m }
  have he : u.comp e.toMonoidHom = f := ActorCoordinates.hom_ext n (by
    change u (g n ^ m) = _
    rw [map_pow]
    exact hm)
  exact ⟨e, DFunLike.congr_fun he⟩

theorem exponentLift {X : Type} [CommGroup X] [Finite X] (hx : ∀ x : X, x^p = 1) :
    Lifts p X := by
  intro T _ ht f u hf hu
  have h : ∃ x, f x ≠ 1 ∧ u x ≠ 1 := by
    obtain ⟨x,hx'⟩ : ∃ x, f x ≠ 1 := by
      by_contra! h
      exact hf (MonoidHom.ext h)
    obtain ⟨y,hy⟩ : ∃ y, u y ≠ 1 := by
      by_contra! h
      exact hu (MonoidHom.ext h)
    by_cases a : u x = 1
    · by_cases b : f y = 1
      · exact ⟨x*y,by simpa [b] using hx',by simpa [a] using hy⟩
      · exact ⟨y,b,hy⟩
    · exact ⟨x,hx',a⟩
  obtain ⟨x,fx,ux⟩ := h
  let l := homOfRoot p X x (hx x)
  have hl : l (g p) = x := pow_val_one (hx x)
  have bij (v : X →* T) (hv : v x ≠ 1) : Function.Bijective (v.comp l) := by
    refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨?_, (cardC p).trans ht.symm⟩
    intro y
    obtain ⟨m,hm⟩ := mem_powers_of_prime_card ht (g' := y) hv
    exact ⟨g p ^ m, by rw [map_pow, MonoidHom.comp_apply, hl]; exact hm⟩
  let a := MulEquiv.ofBijective (u.comp l) (bij u ux)
  let s := l.comp a.symm.toMonoidHom
  have hs (t : T) : u (s t) = t := a.apply_symm_apply t
  let E : X →* X := MonoidHom.id X * (s.comp u)⁻¹ * s.comp f
  have he (y : X) : E y = y * (s (u y))⁻¹ * s (f y) := rfl
  have H (y : X) : u (E y) = f y := by simp [he,hs]
  have hi : Function.Injective E := by
    apply (injective_iff_map_eq_one E).mpr
    intro y hy
    have fy : f y = 1 := by rw [← H,hy,map_one]
    rw [he,fy,map_one,mul_one,mul_inv_eq_one] at hy
    have hz : a.symm (u y) = 1 := by
      apply (bij f fx).1
      rw [map_one]
      exact (congrArg f hy.symm).trans fy
    exact hy.trans (show l (a.symm (u y)) = 1 by rw [hz,map_one])
  exact ⟨MulEquiv.ofBijective E ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩),H⟩
end Kourovka.A19
