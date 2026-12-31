import Project
open DirichletCharacter
namespace A17
open scoped Classical in
theorem transfer {X a M E : ℝ} (hx : 0 < X) (ha : 0 < a)
    (h : ∀ χ : Ch, ‖T X a χ - (if χ = 1 then (4:ℂ)*M else 0)‖ ≤ E) :
    |G X a - M| ≤ E := by
  have b := (norm_sum_le (Finset.univ : Finset Ch)
    (fun χ => T X a χ - (if χ = 1 then (4:ℂ)*M else 0))).trans
    (Finset.sum_le_sum (fun χ _ => h χ))
  rw [Finset.sum_sub_distrib, project hx ha, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul] at b
  norm_num at b
  linarith
#print axioms transfer
end A17
