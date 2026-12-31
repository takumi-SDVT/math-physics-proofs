import Shape
namespace A17
theorem budget {L h A B D C : ℝ} (hc : 0 ≤ C) (hp : 0 < h) (hh : h ≤ 1/160)
    (he : 4*h*(L+0.347) = 1)
    (ha : A ≤ C * (shape (1-h) + h^2/100))
    (hb : C * (1-h^2/100) ≤ B)
    (hd : D ≤ C * 0.193) :
    (A-B)/(4*h^2) - B/2 + D/2 ≤ C * (3/2)*(L+0.4) := by
  have a := ha.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (shape_le hp hh) _) hc)
  have b : (A-B)/(4*h^2) ≤ C * (3/2*(L+0.347) + 15/32 + 3*h/4 + 1/200) := by
    rw [div_le_iff₀ (by positivity)]
    unfold P at a
    linarith only [a,hb,congrArg (fun z : ℝ => C*h*z) he]
  linarith only [b,hb,hd,hc,mul_le_mul_of_nonneg_left hh hc,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hh 2) hc]
#print axioms budget
end A17
