import PrimePowerDyadic

noncomputable section
namespace Kourovka.Analytic
open Real Finset MeasureTheory Set

/-- Uniform Mellin weight bound with the same cumulative square-root input.
The proof uses the actual positive Mellin kernel, not an approximate weight. -/
theorem dyadic_s_mass (R : Finset ℕ) (w : ℕ→ℝ) {K X : ℝ}
    (hK : 0≤K) (hX : 0<X) (hw : ∀ n,0≤w n)
    (hc : ∀ y : ℝ,0<y → (∑ n∈R.filter (fun n : ℕ=>(n:ℝ)≤y),w n)≤K*√y) :
    (∑ n∈R,w n*A18.s (n/X))≤10*K*√X := by
  let f := fun (n : ℕ) (u : ℝ)=>w n*(A18.r u*A17.b ((n/X)/u))
  have fi (n : ℕ) (_ : n∈R) : IntegrableOn (f n) A18.I :=
    (grid_s_kernel_int (n/X)).const_mul _
  have hdom := A18.int_r.mul_const (4.5*K*√X)
  have hsum := integrable_finsetSum (s:=R) fi
  simp_rw [A18.s_eq,←integral_const_mul]
  change (∑ n∈R, ∫ u in A18.I,f n u)≤_
  rw [←integral_finsetSum _ fi]
  calc
    _ ≤ ∫ u in A18.I,A18.r u*(4.5*K*√X) := by
      apply integral_mono_ae hsum hdom
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hup := A18.ip hu
      have hs := dyadic_b_mass R w hK (mul_pos hX hup) hw hc
      have he : (∑ n∈R,f n u)=A18.r u*(∑ n∈R,w n*A17.b (n/(X*u))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        unfold f
        rw [div_div]
        ring
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (A18.rb hu).1
      refine hs.trans ?_
      have hxu : X*u≤X := by
        exact mul_le_of_le_one_right hX.le hu.2
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hxu) (by positivity)
    _ = (2*log 2)^2*(4.5*K*√X) := by rw [integral_mul_const,grid_r_mass]
    _ ≤ _ := by
      have hl : 0≤log 2 := log_nonneg (by norm_num)
      have hm : (2*log 2)^2≤(2*0.694:ℝ)^2 := by
        apply pow_le_pow_left₀ (by positivity) (by linarith [log_two_lt_d9])
      have hpos : 0≤4.5*K*√X := by positivity
      have hmul := mul_le_mul_of_nonneg_right hm hpos
      have hz : 0≤K*√X := by positivity
      norm_num at hmul
      nlinarith
#print axioms dyadic_s_mass
end Kourovka.Analytic
