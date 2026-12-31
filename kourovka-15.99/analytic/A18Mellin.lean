import A18Kernel
open A17 MeasureTheory Set Real
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace A18
variable {X u : ℝ} (m : ℕ) (α : ℝ)
lemma scale (hx : 0 < X) (hu : u ∈ I) (n : ℕ) : w (X*u) n ≤ 16 * w X n := by
  have up := ip hu
  have low : (n:ℝ)/X ≤ n/(X*u) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_of_le_one_right hx.le hu.2)
  have high : (n:ℝ)/(X*u) ≤ 4*(n/X) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg (α:=ℝ) n)]
  have l := pow_le_pow_left₀ (by positivity) low 2
  have a := pow_le_pow_left₀ (by positivity) high 2
  unfold w W K
  have le := mul_le_mul a (exp_monotone (mul_le_mul_of_nonpos_left l
    (show -(1/2:ℝ) ≤ 0 by norm_num))) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left le (show 0 ≤ Λ n by positivity)).trans_eq (by ring)
def F (m : ℕ) (X α : ℝ) (n : ℕ) (u : ℝ) := (r u : ℂ) * term m b (X*u) α n
lemma fm (X : ℝ) (n : ℕ) : Measurable (F m X α n) := by
  unfold F term
  by_cases h : (n : ZMod m) = 1 <;> simp only [h, if_true, if_false] <;> fun_prop
lemma fn (hx : 0 < X) (n : ℕ) (hu : u ∈ I) :
    ‖F m X α n u‖ ≤ r u * (16 * w X n) := by
  rw [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rb hu).1]
  exact mul_le_mul_of_nonneg_left ((tn (mul_pos hx (ip hu)) m α n).trans (scale hx hu n)) (rb hu).1
lemma fi (hx : 0 < X) (n : ℕ) : IntegrableOn (F m X α n) I := by
  refine (int_r.mul_const (16*w X n)).mono' (fm m α X n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact fn m α hx n hu
theorem absolute (hx : 0 < X) : Summable fun n => ∫ u in I, ‖F m X α n u‖ := by
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _)
    _ (((sw hx).mul_left 16).mul_left (∫ u in I, r u))
  intro n
  rw [← integral_mul_const]
  apply integral_mono_ae (fi m α hx n).norm (int_r.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact fn m α hx n hu
theorem one_term (X : ℝ) (n : ℕ) : term m s X α n = ∫ u in I, F m X α n u := by
  unfold F term
  split
  · rw [s_eq, Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with u
    push_cast
    rw [show (n:ℝ)/X/u = n/(X*u) by ring]
    ring
  · simp
def mix (m : ℕ) (X α u : ℝ) := (r u : ℂ) * S m b (X*u) α
theorem exchange (hx : 0 < X) : S m s X α = ∫ u in I, mix m X α u := by
  unfold S
  simp_rw [one_term]
  rw [integral_tsum_of_summable_integral_norm (F:=F m X α) (fi m α hx) (absolute m α hx)]
  simp only [F, mix, S, tsum_mul_left]
theorem absS (hx : 0 < X) : Summable (term m s X α) := by
  simp_rw [show term m s X α = fun n => ∫ u in I, F m X α n u from funext (one_term m α X)]
  exact (absolute m α hx).of_norm_bounded (fun n => norm_integral_le_integral_norm _)
theorem mix_int (hx : 0 < X) : IntegrableOn (mix m X α) I := by
  have eq : mix m X α = fun u => ∑' n, F m X α n u := by
    ext u : 1
    simp only [F, mix, S, tsum_mul_left]
  rw [eq]
  refine (int_r.mul_const (∑' n, 16 * w X n)).mono'
    (AEStronglyMeasurable.tsum fun n => (fi m α hx n).1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [← tsum_mul_left]
  have ss := ((sw hx).mul_left 16).mul_left (r u)
  have a := (ss.of_norm_bounded (f:=fun n => F m X α n u) (fun n => fn m α hx n hu)).norm
  exact (norm_tsum_le_tsum_norm a).trans (a.tsum_le_tsum (fun n => fn m α hx n hu) ss)
#print axioms absolute
#print axioms exchange
#print axioms absS
#print axioms mix_int
end A18
