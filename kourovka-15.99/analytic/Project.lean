import Twist
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
open DirichletCharacter
namespace A17
abbrev Ch := DirichletCharacter ℂ 12
theorem card : Fintype.card Ch = 4 := by
  rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  decide
theorem project {X a : ℝ} (hx : 0 < X) (ha : 0 < a) :
    (∑ χ : Ch, T X a χ) = 4 * (G X a : ℂ) := by
  unfold T G
  rw [← Summable.tsum_finsetSum (f := twist X a) (fun χ _ => sumTw hx ha χ),
    Complex.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [twist, ← Finset.mul_sum, sum_characters_eq]
  letI : Fact (1 < (12:ℕ)) := ⟨by decide⟩
  have e : (n : ZMod 12) = 1 ↔ n % 12 = 1 := by
    rw [← (ZMod.val_injective 12).eq_iff, ZMod.val_natCast, ZMod.val_one]
  simp only [e, show Nat.totient 12 = 4 by decide]
  unfold F W
  split <;> simp [mul_comm]
#print axioms card
#print axioms project
end A17
