import Kourovka.A19.Orbits

namespace Kourovka.A19
open ActorCoordinates
variable {I : Type*} [Fintype I] [DecidableEq I] {G : I → Type} [∀ i, CommGroup (G i)]
  {q d : ℕ} {p : I → ℕ}

omit [Fintype I] in
theorem mem_support {B : Type} [Group B] (f : (∀ i, G i) →* B) (i : I) :
    i ∈ support f ↔ ∃ x : G i, f (Pi.mulSingle i x) ≠ 1 := by
  change part f i ≠ 1 ↔ _
  constructor
  · intro h
    by_contra! hn
    exact h (MonoidHom.ext hn)
  · rintro ⟨x,hx⟩ he
    exact hx (DFunLike.congr_fun he x)

/-- The local A19 statement, with the numeric restrictions of the forest application. -/
theorem requested (hq : q.Prime) (_hq17 : 17 < q) (hd : 1 ≤ d) (_hd4 : d ≤ 4)
    (hp : ∀ i, (p i).Prime) (_hp17 : ∀ i, 17 < p i) (_hne : ∀ i, p i ≠ q)
    (inj : Function.Injective p) (ho : ∀ i, orderOf (q : ZMod (p i)) = d)
    (hs : ∀ i, ¬ p i ^ 2 ∣ q^d - 1)
    (hc : ∀ i, Nonempty (G i ≃* C (p i)) ∨ Nonempty (G i ≃* C (p i ^ 2)) ∨
        Nonempty (G i ≃* Multiplicative (Fin 2 → ZMod (p i)))) :
    (∀ (f g : (∀ i, G i) →* MulAut (K q d)) (a : MulAut (K q d))
      (b : MulAut (∀ i, G i)), A3.Compatible f g a b → support f = support g) ∧
    (∀ f g : (∀ i, G i) →* MulAut (K q d),
      (∃ a b, A3.Compatible f g a b) ↔ support f = support g) ∧
    (∀ S : Set I, ∃ f : (∀ i, G i) →* MulAut (K q d), support f = S) ∧
    (∀ f : (∀ i, G i) →* MulAut (K q d), support f = ∅ ↔ f = 1) ∧
    (∃ e : Quotient (orbits (∀ i, G i) (K q d)) ≃ Set I,
      ∀ f, e (Quotient.mk _ f) = support f) ∧
    Nat.card (Quotient (orbits (∀ i, G i) (K q d))) = 2 ^ Fintype.card I := by
  have : Fact q.Prime := ⟨hq⟩
  have H := compatible_iff hp hc hd ho inj hs
  exact ⟨fun f g a b h => (H f g).mp ⟨a,b,h⟩,H,all_supports hp hc hd ho,
    support_empty,⟨orbitEquiv hp inj hc hd ho hs,orbitEquiv_mk hp inj hc hd ho hs⟩,
    orbit_count hp inj hc hd ho hs⟩

end Kourovka.A19
