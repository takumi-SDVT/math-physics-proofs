import Kourovka.A19.Arithmetic
import Kourovka.A19.Product
import Kourovka.A8.ElementaryActionBridge
import Kourovka.A8.PrimeLinearElement
import Kourovka.A5.ActorOrderRestriction

namespace Kourovka.A19
open A8.ElementaryActionBridge A8.PrimeLinearElement
open Kourovka1599.A5.ActorOrderRestriction
abbrev K (q d : ℕ) := Multiplicative (Fin d → ZMod q)

variable {q d : ℕ} [hq : Fact q.Prime]

theorem autBound {p : ℕ} (hp : p.Prime) (hd : 0 < d)
    (ho : orderOf (q : ZMod p) = d) (hs : ¬ p^2 ∣ q^d - 1) :
    ¬ p^2 ∣ Nat.card (MulAut (K q d)) := by
  let e := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod q) (Fin d → ZMod q))
  rw [Nat.card_congr (autLinear q (Fin d → ZMod q)).toEquiv,
      ← Nat.card_congr e.toEquiv]
  exact matrixBound hp hd ho hs

variable {I : Type*} [DecidableEq I] [Fintype I] {G : I → Type} [∀ i, CommGroup (G i)]
  {p : I → ℕ} (hp : ∀ i, (p i).Prime) (hc : ∀ i, Child (p i) (G i))
  (hd : 0 < d) (ho : ∀ i, orderOf (q : ZMod (p i)) = d)

include hp hc hd ho in
theorem all_supports (S : Set I) :
    ∃ f : (∀ i, G i) →* MulAut (K q d), support f = S := by
  let F := GaloisField q d
  let V := Fin d → ZMod q
  have dim : Module.finrank (ZMod q) F = Module.finrank (ZMod q) V :=
    (GaloisField.finrank q hd.ne').trans (by simp [V])
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq dim
  let u := (autLinear q V).symm.toMonoidHom.comp (mulUnitTransport V e)
  have hu : Function.Injective u :=
    (autLinear q V).symm.injective.comp (mulUnitTransport_injective V e)
  apply realize hp hc u hu _ S
  intro i
  obtain ⟨t,ht⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  apply prime_order_of_dvd_order t (hp i)
  rw [ht,Nat.card_units,GaloisField.card q d hd.ne']
  exact divides hq.out (ho i)

include hp hc hd ho in
theorem compatible_iff (inj : Function.Injective p) (hs : ∀ i, ¬ p i ^ 2 ∣ q^d - 1)
    (f g : (∀ i, G i) →* MulAut (K q d)) :
    (∃ a : MulAut (K q d), ∃ b : MulAut (∀ i, G i), A3.Compatible f g a b) ↔
    support f = support g :=
  product_iff hp inj hc (fun i => autBound (hp i) hd (ho i) (hs i)) f g
end Kourovka.A19
