import BadTotalMass

noncomputable section
namespace A22
open Real Finset MeasureTheory Set Kourovka.Analytic
open scoped ArithmeticFunction.vonMangoldt

lemma row_s_sup (t : ℝ) : A18.s t≤1.42 := by
  rw [A18.s_eq]
  calc
    _ ≤ ∫ u in A18.I,A18.r u*0.736 := by
      apply integral_mono_ae (grid_s_kernel_int t) (A18.int_r.mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact mul_le_mul_of_nonneg_left (grid_b_sup _) (A18.rb hu).1
    _ = (2*log 2)^2*0.736 := by rw [integral_mul_const,grid_r_mass]
    _ ≤ 1.42 := by
      have hlog : 0≤log 2 := log_nonneg (by norm_num)
      have hh : (2*log 2)^2≤(2*0.694:ℝ)^2 := by
        apply pow_le_pow_left₀ (by positivity) (by linarith [log_two_lt_d9])
      nlinarith

lemma row_b_small (t : ℝ) : A17.b t≤t^2 := by
  unfold A17.b
  split
  · exact mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr (by nlinarith))
  · positivity

lemma row_s_small (t : ℝ) : A18.s t≤9*t^2 := by
  rw [A18.s_eq]
  calc
    _ ≤ ∫ u in A18.I,t^2*(A18.eta u/u^3) := by
      apply integral_mono_ae (grid_s_kernel_int t) ((eta_moment_integrable 3).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      calc
        _ ≤ A18.r u*(t/u)^2 := mul_le_mul_of_nonneg_left (row_b_small _) (A18.rb hu).1
        _ = _ := by unfold A18.r; field_simp [(A18.ip hu).ne']
    _ = _ := by rw [integral_const_mul,eta_inverse_cube_moment,mul_comm]

lemma rowEta_sup (i : I) (t : ℝ) : rowEta i t≤S i := by
  fin_cases i
  · exact row_s_sup t
  · exact row_s_sup t
  · exact grid_b_sup t
  · exact grid_b_sup t
  · exact row_s_sup t

lemma rowEta_small (i : I) (t : ℝ) : rowEta i t≤16*t^2 := by
  fin_cases i
  · exact (row_s_small t).trans (by nlinarith [sq_nonneg t])
  · exact (row_s_small t).trans (by nlinarith [sq_nonneg t])
  · exact (row_b_small t).trans (by nlinarith [sq_nonneg t])
  · exact (row_b_small t).trans (by nlinarith [sq_nonneg t])
  · exact (row_s_small t).trans (by nlinarith [sq_nonneg t])

theorem row_nonnegative {N : ℕ} {W : Weights} (hn : Nmin≤N) (hW : RowFormula N W) : NN N W := by
  obtain ⟨t,hs⟩ := scale_exists (by exact_mod_cast hn : (Nmin:ℝ)≤N)
  intro i n hn
  rw [hW i n]
  split
  · exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (rowEta_nonneg _ _)) (mul_pos Lpos (hs.xpI i)).le
  · exact le_rfl

theorem row_peak {N : ℕ} {W : Weights} (hn : Nmin≤N) (hW : RowFormula N W) (i : I)
    (n : ℕ) (hr : n∈R N) : W i n≤cap N i := by
  obtain ⟨t,hs⟩ := scale_exists (by exact_mod_cast hn : (Nmin:ℝ)≤N)
  have hd := mul_pos Lpos (hs.xpI i)
  have hs' := hs.cap0 i
  by_cases hn0 : n=0
  · subst n
    rw [hW i 0]
    simp
    exact hs'
  have hnN : n≤N := by simpa [R] using hr
  have hp : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [hW i n]
  split
  · unfold cap
    apply div_le_div_of_nonneg_right _ hd.le
    rw [mul_comm (S i)]
    exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log hp (by exact_mod_cast hnN)))
      (rowEta_sup i _) (rowEta_nonneg _ _) hs.lp
  · exact hs'

theorem row_tiny {N : ℕ} {W : Weights} (hn : Nmin≤N) (hW : RowFormula N W) (i : I) :
    single N (W i) tiny≤small N i := by
  classical
  obtain ⟨t,hs⟩ := scale_exists (by exact_mod_cast hn : (Nmin:ℝ)≤N)
  have hx := hs.xpI i
  have hd := mul_pos Lpos hx
  let z := log 19*16*(19/X N i)^2/(L*X N i)
  have hz : 0≤z := by unfold z; positivity
  let B := (R N).filter tiny
  have hsub : B⊆Finset.Icc 1 19 := by
    intro a ha
    obtain ⟨_,ht⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨ht.1.one_le,ht.2⟩
  have hterm (a : ℕ) (ha : a∈B) : W i a≤z := by
    obtain ⟨_,ht⟩ := mem_filter.mp ha
    have ha1 : 0<(a:ℝ) := by exact_mod_cast ht.1.pos
    have ha19 : (a:ℝ)≤19 := by exact_mod_cast ht.2
    rw [hW i a]
    unfold z
    split
    · apply div_le_div_of_nonneg_right _ hd.le
      rw [mul_assoc]
      exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log ha1 ha19))
        ((rowEta_small i _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha19 hx.le) 2) (by norm_num)))
        (rowEta_nonneg i _) (log_nonneg (by norm_num))
    · exact hz
  unfold single
  rw [←sum_filter]
  change (∑ n∈B,W i n)≤_
  calc
    _ ≤ ∑ _a∈B,z := sum_le_sum hterm
    _ ≤ ∑ _a∈Finset.Icc (1:ℕ) 19,z := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hz)
    _ = _ := by simp [small,z];ring

theorem row_support {N : ℕ} {W : Weights} (hW : RowFormula N W) : Support N W := by
  intro i a ha h1 hprime hpow
  rw [hW i a,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
  split <;> simp

/-- Complete local bad-tuple estimate for the actual formula-interface. The
two analytic inputs are precisely R12Major and TG nonprime cumulative growth.
Uses the elementary harmonic alternative to the sharper directed-row bound. -/
theorem bad_count_of_row_formula {N : ℕ} {W : Weights} (hn : Nmin≤N)
    (hW : RowFormula N W) (major : A17.R12Major) (hnp : NonprimeCumulative) :
    (N:ℝ)/M*r12BadCount N W<0.00004 := by
  have hnn := row_nonnegative hn hW
  have htot := actual_total_estimate hn hW major
  have hpeak := row_peak hn hW
  have hp := actual_power_estimate hn hW hnp
  have ht := row_tiny hn hW
  have hsupport := row_support hW
  have hunary (i : I) : single N (W i) (fun a=>¬good i a)≤pp N i+small N i := by
    refine le_trans ?_ (add_le_add (hp i) (ht i))
    unfold single
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro a ha
    have hw := hnn i a ha
    by_cases hm : a % m i = 1
    · by_cases hprime : Nat.Prime a
      · by_cases ht' : 19<a
        · simp [good,primeOK,hprime,hm,ht',powerBad,tiny,not_le.mpr ht']
        simp [good,primeOK,hprime,hm,ht',powerBad,tiny,le_of_not_gt ht']
      by_cases hpp : IsPrimePow a
      · simp [powerBad,tiny,good,primeOK,hprime,hpp]
      have hz : W i a=0 := by
        rw [hW i a,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
        split <;> simp
      simp [hz]
    have hz : W i a=0 := by simp [hW i a,hm]
    simp [hz]
  have heq (i j : I) (_ : i<j) := equality_pair_bound hnn i j (hpeak j) (htot i) hn
  have hcross (i j : I) (_ : i≠j) := elementary_cross_pairs hn hW hnn hpeak htot i j
  have hb := finiteGlue hnn htot hpeak hunary heq hcross
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by unfold M;positivity))
    (numerical_elementary (by exact_mod_cast hn))

#print axioms bad_count_of_row_formula
end A22
