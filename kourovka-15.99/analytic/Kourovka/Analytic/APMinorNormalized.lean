import Kourovka.Analytic.APMinorProjection

noncomputable section
namespace Kourovka.Analytic
open Real ReducedDenominator

lemma L1_ge_one : 1≤L1 := by
  unfold L1
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [Real.pi_gt_three]

lemma AP_normalized_of_shift_bound {X α E : ℝ} (hx : 7e20≤X)
    (m : ℕ) (shift : Fin 3→ℝ) (coeff : Fin 3→ℂ)
    (hc : ∑ i,‖coeff i‖=1)
    (hp : ‖A18.S m A18.s X α-∑ i,coeff i*A18.S 1 A18.s X (α+shift i)‖≤4)
    (hh : ∀ i, ‖A18.S 1 A18.s X (α+shift i)/(L1*X:ℝ)‖≤E) :
    ‖A18.S m A18.s X α/(L1*X:ℝ)‖≤E+1e-18 := by
  have hxp : 0<X := by linarith
  have hp' : 0<L1*X := mul_pos L1_pos hxp
  have hnorm : ∀ i, ‖A18.S 1 A18.s X (α+shift i)‖≤E*(L1*X) := by
    intro i
    have h := hh i
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp'] at h
    exact (div_le_iff₀ hp').mp h
  have hsum : ‖∑ i,coeff i*A18.S 1 A18.s X (α+shift i)‖≤E*(L1*X) := by
    calc
      _ ≤ ∑ i, ‖coeff i*A18.S 1 A18.s X (α+shift i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖coeff i‖*(E*(L1*X)) := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hnorm i) (norm_nonneg _)
      _ = _ := by rw [←Finset.sum_mul,hc,one_mul]
  have hw : ‖A18.S m A18.s X α‖≤4+E*(L1*X) := by
    have htri := norm_add_le (A18.S m A18.s X α-∑ i,coeff i*A18.S 1 A18.s X (α+shift i))
      (∑ i,coeff i*A18.S 1 A18.s X (α+shift i))
    rw [sub_add_cancel] at htri
    linarith
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp']
  apply (div_le_iff₀ hp').mpr
  have hLX : 7e20≤L1*X := hx.trans (le_mul_of_one_le_left hxp.le L1_ge_one)
  nlinarith only [hw,show (4:ℝ)≤1e-18*(L1*X) by linarith]

theorem ap4_normalized {X α E : ℝ} (hx : 7e20≤X)
    (hh : ∀ i,‖A18.S 1 A18.s X (α+shift4 i)/(L1*X:ℝ)‖≤E) :
    ‖A18.S 4 A18.s X α/(L1*X:ℝ)‖≤E+1e-18 :=
  AP_normalized_of_shift_bound hx 4 shift4 coeff4 coeff4_l1
    (ap4_s_projection_bound (by linarith) α) hh

theorem ap6_normalized {X α E : ℝ} (hx : 7e20≤X)
    (hh : ∀ i,‖A18.S 1 A18.s X (α+shift6 i)/(L1*X:ℝ)‖≤E) :
    ‖A18.S 6 A18.s X α/(L1*X:ℝ)‖≤E+1e-18 :=
  AP_normalized_of_shift_bound hx 6 shift6 coeff6 coeff6_l1
    (ap6_s_projection_bound (by linarith) α) hh
#print axioms ap4_normalized
#print axioms ap6_normalized
def r12Shift (i : Fin 5) : Fin 3→ℝ := if i=1 then shift6 else shift4

theorem actual_minor_three_row_bound {N α E : ℝ} (hN : MajorRaw.Nmin≤N)
    (i : Fin 5) (hi : i=0 ∨ i=1 ∨ i=4)
    (hh : ∀ j, ‖A18.S 1 A18.s (r12X N i)
       ((r12bCoeffs i:ℝ)*α+r12Shift i j)/(L1*r12X N i:ℝ)‖≤E) :
    ‖r12S N i α‖≤E+1e-18 := by
  have hX := r12X_lower hN i
  rcases hi with rfl|rfl|rfl
  · exact ap4_normalized hX hh
  · exact ap6_normalized hX hh
  · exact ap4_normalized hX hh

#print axioms actual_minor_three_row_bound
end Kourovka.Analytic
