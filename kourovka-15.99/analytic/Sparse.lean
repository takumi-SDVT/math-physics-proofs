import Powers
open Real Set
namespace A17
theorem sparse {X a : ℝ} (hx : 0 < X) (ha : 1/2 ≤ a)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≤ 3) :
    (∑' n, (range (fun k : ℕ => p^k)).indicator (W X a) n) ≤ 96 * √X := by
  have hi := (pow_right_strictMono₀ hp.one_lt).injective
  have ss := (sumW hx (show 0 < a by linarith)).comp_injective hi
  rw [← hi.tsum_eq (Set.support_indicator_subset ..)]
  simp only [indicator_of_mem (mem_range_self _)]
  refine (ss.tsum_le_tsum (powers hx ha hp hp3)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left
      (24 * √X))).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring
#print axioms sparse
end A17
