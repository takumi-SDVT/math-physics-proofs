import Kourovka.A19.Kernel

namespace Kourovka.A19

def orbits (H : Type*) (L : Type) [Group H] [Group L] : Setoid (H →* MulAut L) where
  r f g := ∃ a : MulAut L, ∃ b : MulAut H, A3.Compatible f g a b
  iseqv := by
    constructor
    · intro f
      exact ⟨1,1,fun _ => rfl⟩
    · rintro f g ⟨a,b,h⟩
      refine ⟨a⁻¹,b.symm,fun x => ?_⟩
      have hh : g (b (b.symm x)) = MulAut.conj a (f (b.symm x)) := h _
      rw [b.apply_symm_apply] at hh
      change f (b.symm x) = MulAut.conj (a⁻¹) (g x)
      rw [hh, map_inv, MulAut.inv_apply_self]
    · rintro f g k ⟨a,b,h⟩ ⟨c,e,j⟩
      refine ⟨c*a,b.trans e,fun x => ?_⟩
      change k (e (b x)) = MulAut.conj (c*a) (f x)
      rw [j,h,map_mul]
      rfl

variable {q d : ℕ} [Fact q.Prime] {I : Type*} [DecidableEq I] [Fintype I]
  {G : I → Type} [∀ i, CommGroup (G i)] {p : I → ℕ}
  (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) (hc : ∀ i, Child (p i) (G i))
  (hd : 0 < d) (ho : ∀ i, orderOf (q : ZMod (p i)) = d)
  (hs : ∀ i, ¬ p i ^ 2 ∣ q^d - 1)

noncomputable def orbitEquiv :
    Quotient (orbits (∀ i, G i) (K q d)) ≃ Set I := by
  let z := orbits (∀ i, G i) (K q d)
  let F : Quotient z → Set I := Quotient.lift support
    (fun f g => (compatible_iff hp hc hd ho inj hs f g).mp)
  apply Equiv.ofBijective F
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ f =>
      induction y using Quotient.inductionOn with
      | _ g =>
        exact fun h => Quotient.sound ((compatible_iff hp hc hd ho inj hs f g).mpr h)
  · intro S
    obtain ⟨f,h⟩ := all_supports hp hc hd ho S
    exact ⟨Quotient.mk z f,h⟩

include hp inj hc hd ho hs in
theorem orbitEquiv_mk (f : (∀ i, G i) →* MulAut (K q d)) :
    orbitEquiv hp inj hc hd ho hs (Quotient.mk _ f) = support f := rfl

include hp inj hc hd ho hs in
theorem orbit_count :
    Nat.card (Quotient (orbits (∀ i, G i) (K q d))) = 2 ^ Fintype.card I := by
  classical
  rw [Nat.card_congr (orbitEquiv hp inj hc hd ho hs),Nat.card_eq_fintype_card,Fintype.card_set]

end Kourovka.A19
