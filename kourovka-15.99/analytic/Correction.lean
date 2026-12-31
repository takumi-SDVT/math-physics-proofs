import Sparse
import Support
open Real Set
namespace A17
theorem correction {X a : ℝ} (hx : 0 < X) (ha : 1/2 ≤ a) (χ : Ch) :
    ‖T X a χ - T X a χ.primitiveCharacter‖ ≤ 384*√X := by
  have ap : 0 < a := by linarith
  have s := sumW hx ap
  let R := fun p : ℕ => range (fun k : ℕ => p^k)
  have b := ((s.indicator (R 2)).add (s.indicator (R 3))).mul_left 2
  have d := ((sumTw hx ap χ).sub (sumTw hx ap χ.primitiveCharacter)).norm
  unfold T
  rw [← (sumTw hx ap χ).tsum_sub (sumTw hx ap χ.primitiveCharacter)]
  refine (norm_tsum_le_tsum_norm d).trans ((d.tsum_le_tsum ?_ b).trans ?_)
  · intro n
    have w : 0 ≤ W X a n := by unfold W K; positivity
    have u := (norm_sub_le (twist X a χ n) (twist X a χ.primitiveCharacter n)).trans
      (add_le_add (tw_le X a χ n) (tw_le X a χ.primitiveCharacter n))
    by_cases hn : twist X a χ n = twist X a χ.primitiveCharacter n
    · rw [hn, sub_self, norm_zero]
      unfold indicator
      split_ifs <;> linarith
    have h : n ∈ R 2 ∨ n ∈ R 3 := support X a χ n hn
    unfold indicator
    split_ifs <;> first | linarith | tauto
  · rw [tsum_mul_left, (s.indicator (R 2)).tsum_add (s.indicator (R 3))]
    unfold R
    linarith only [sparse hx ha Nat.prime_two (by decide), sparse hx ha Nat.prime_three (by decide)]
#print axioms correction
end A17
