import A18Continuous
import A18Fourier
import A18Mellin
open MeasureTheory A17 Real FourierTransform
noncomputable section
namespace A18
variable {m d : ℕ} [NeZero m] [NeZero d] {X T δ β : ℝ}
theorem weighted_int (h : m ∣ d) (β T δ : ℝ) (hx : 0 < X) :
    IntegrableOn (fun u => r u * E h β T (X*u) (δ*u)) I := by
  refine (contE h β T δ hx).integrableOn_Icc.bdd_mul (c:=(16:ℝ)) rm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  simpa [abs_of_nonneg (rb hu).1] using (rb hu).2
theorem majorS (major : R12Major) (h : m ∣ d) (hp : ∃ k : ℕ, (d:ℝ)*β = k)
    (hx : 4 ≤ X) (ht : max (10*π*|δ|) 50 ≤ T) :
    ‖S m s X (β+δ/X) - X * C h β * 𝓕 (fun x => (s x : ℂ)) (-δ)‖ ≤
      ∫ u in I, r u * E h β T (X*u) (δ*u) := by
  have xp : 0 < X := by linarith
  rw [exchange m _ xp, fourierS, ← integral_const_mul,
    ← integral_sub (mix_int m _ xp) ((main_int δ).const_mul _)]
  apply norm_integral_le_of_norm_le (weighted_int h β T δ xp)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have up := ip hu
  have xx : 1 ≤ X*u := by nlinarith [hu.1]
  have tt : max (10*π*|δ*u|) 50 ≤ T := by
    rw [abs_mul, abs_of_pos up]
    exact le_trans (max_le_max (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg δ) hu.2) (by positivity)) le_rfl) ht
  have a := majorB major h hp xx tt
  rw [mul_div_mul_right _ _ up.ne'] at a
  have main : X * C h β * ((eta u : ℂ) * hat (δ*u)) =
      (r u : ℂ) * (↑(X*u) * C h β * hat (δ*u)) := by
    have un : (u:ℂ) ≠ 0 := by exact_mod_cast up.ne'
    rw [r,Complex.ofReal_div,Complex.ofReal_mul]
    field_simp
  rw [mix,main, ← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rb hu).1]
  exact mul_le_mul_of_nonneg_left a (rb hu).1
theorem rationalS (major : R12Major) (c A Q : ℕ) (hq : 0 < Q)
    (hx : 4 ≤ X) (ht : max (10*π*|δ|) 50 ≤ T) :
    letI := dpos m c Q hq
    let h : m ∣ D m c Q := Nat.dvd_lcm_left _ _
    let β := c * (A:ℝ) / Q
    ‖S m s X (β+δ/X) - X * C h β * 𝓕 (fun x => (s x : ℂ)) (-δ)‖ ≤
      ∫ u in I, r u * E h β T (X*u) (δ*u) := by
  letI := dpos m c Q hq
  exact majorS (d:=D m c Q) major (Nat.dvd_lcm_left _ _) (period c A Q hq) hx ht
#print axioms weighted_int
#print axioms majorS
#print axioms rationalS
end A18
