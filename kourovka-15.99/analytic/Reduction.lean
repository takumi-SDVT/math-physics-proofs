import Point
import Parseval
open Real
namespace A17
theorem reduction {X h : ℝ} (hx : 0 < X) (hh : 0 < h) (hl : h < 1)
    (he : 4*h*(log X + 0.347) = 1) :
    (∑' n, term X n) ≤ (G X (1-h) - G X 1)/(4*h^2) - G X 1/2 + G X 3/2 := by
  have a := sumF hx (sub_pos.mpr hl)
  have b := sumF hx (show (0:ℝ) < 1 by norm_num)
  have c := sumF hx (show (0:ℝ) < 3 by norm_num)
  have d := (a.sub b).div_const (4*h^2)
  have e := b.div_const 2
  have f := c.div_const 2
  refine ((summable_term hx).tsum_le_tsum (point hx hh he) ((d.sub e).add f)).trans_eq ?_
  rw [(d.sub e).tsum_add f, d.tsum_sub e, tsum_div_const, a.tsum_sub b,
    tsum_div_const, tsum_div_const]
  rfl
#print axioms reduction
end A17
