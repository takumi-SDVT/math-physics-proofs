import AP
open Real MeasureTheory
namespace A17
theorem weighted {X : ℝ} (hx : 4*10^22 ≤ X) (hm : MajorAt (300*U X)) : Target X := by
  obtain ⟨xp,hp,hh,_⟩ := onset hx
  have c : 0 ≤ C X := by unfold C B2; positivity
  apply gaussian hx
  · have z := (abs_le.mp (ap (a:=1-H X) hx (by linarith) (by linarith) hm)).2
    linarith
  · have z := (abs_le.mp (ap (a:=1) hx (by norm_num) (by norm_num) hm)).1
    simp [shape] at z
    linarith
  · have z := (abs_le.mp (ap (a:=3) hx (by norm_num) le_rfl hm)).2
    have s : shape 3 ≤ 0.1929 := by
      rw [shape, div_le_iff₀ (by positivity)]
      have : 5.19 ≤ √((3:ℝ)^3) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    linarith only [z,c,mul_le_mul_of_nonneg_left s c,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hh 2) c]
#print axioms weighted
end A17
