import MellinGrid

noncomputable section
namespace Kourovka.Analytic
open Real Finset MeasureTheory Set

lemma grid_b_inv_sq {t : ℝ} (ht : 0<t) : A17.b t≤3/t^2 := by
  have hh : t^2/4≤exp (t^2/4-1) := by linarith [add_one_le_exp (t^2/4-1)]
  have hs := pow_le_pow_left₀ (by positivity : 0≤t^2/4) hh 2
  have he := mul_le_mul_of_nonneg_right hs (exp_pos (-(t^2)/2)).le
  rw [←exp_nat_mul,←exp_add] at he
  norm_num at he
  rw [show (2:ℝ)*(t^2/4-1)+ -(t^2)/2 = -2 by ring] at he
  have hev : (16:ℝ)*exp (-2)≤3 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have h := exp_one_gt_d9
    have e : exp 2=(exp 1)^2 := by rw [←exp_nat_mul];norm_num
    rw [e]
    nlinarith
  rw [A17.b,if_pos ht,le_div_iff₀ (sq_pos_of_pos ht)]
  nlinarith

def dyadicSet (R : Finset ℕ) (X : ℝ) (k : ℕ) : Finset ℕ :=
  R.filter (fun n=> (n:ℝ)≤2^(k+1)*X)

lemma dyadicSet_mono (R : Finset ℕ) {X : ℝ} (hX : 0<X) (k : ℕ) :
    dyadicSet R X k⊆dyadicSet R X (k+1) := by
  intro n hn
  obtain ⟨hm,hle⟩ := mem_filter.mp hn
  apply mem_filter.mpr
  refine ⟨hm,hle.trans ?_⟩
  rw [pow_succ (2:ℝ) (k+1)]
  have hp : 0≤(2:ℝ)^(k+1)*X := by positivity
  linarith

/-- A finite positive measure with cumulative square-root growth has bounded
Gaussian mass. No analytic-number-theory theorem is assumed or imported here. -/
theorem dyadic_b_mass (R : Finset ℕ) (w : ℕ→ℝ) {K X : ℝ}
    (hK : 0≤K) (hX : 0<X) (hw : ∀ n,0≤w n)
    (hc : ∀ y : ℝ,0<y → (∑ n∈R.filter (fun n : ℕ=>(n:ℝ)≤y),w n)≤K*√y) :
    (∑ n∈R,w n*A17.b (n/X))≤4.5*K*√X := by
  classical
  let F := fun n : ℕ=>w n*A17.b (n/X)
  have hF (n : ℕ) : 0≤F n := mul_nonneg (hw n) (grid_b_nonneg _)
  have haux (k : ℕ) :
      (∑ n∈dyadicSet R X k,F n)≤(4.5-3/(2:ℝ)^k)*K*√X := by
    induction k with
    | zero =>
      have ha := hc (2*X) (by positivity)
      have hs : √(2*X)≤2*√X := by
        rw [sqrt_mul (by norm_num : (0:ℝ)≤2)]
        exact mul_le_mul_of_nonneg_right (by rw [sqrt_le_iff];norm_num) (sqrt_nonneg _)
      calc
        _ ≤ ∑ n∈dyadicSet R X 0,w n*0.736 :=
          sum_le_sum fun n _=>mul_le_mul_of_nonneg_left (grid_b_sup _) (hw n)
        _ = (∑ n∈dyadicSet R X 0,w n)*0.736 := by rw [sum_mul]
        _ ≤ (K*√(2*X))*0.736 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          simpa [dyadicSet] using ha
        _ ≤ (4.5-3/(2:ℝ)^0)*K*√X := by
          have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK) (by norm_num : 0≤(0.736:ℝ))
          apply ht.trans
          have hpos : 0≤K*√X := by positivity
          norm_num only [pow_zero,div_one]
          nlinarith
    | succ k ih =>
      let A := dyadicSet R X k
      let B := dyadicSet R X (k+1)
      have hAB : A⊆B := dyadicSet_mono R hX k
      have hy : 0<(2:ℝ)^(k+1) := by positivity
      have hz : 0<(2:ℝ)^(k+2)*X := by positivity
      have hs : √((2:ℝ)^(k+2)*X)≤2^(k+1)*√X := by
        rw [sqrt_mul (by positivity)]
        apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
        apply (sqrt_le_iff).2
        constructor
        · positivity
        · rw [pow_succ (2:ℝ) (k+1),pow_succ (2:ℝ) k]
          have hp : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
          nlinarith
      have hlayer : (∑ n∈B\A,F n)≤(3/(2:ℝ)^(k+1))*K*√X := by
        calc
          _ ≤ ∑ n∈B\A,w n*(3/((2:ℝ)^(k+1))^2) := by
            apply sum_le_sum
            intro n hn
            have hnot := (mem_sdiff.mp hn).2
            have hR := (mem_filter.mp (mem_sdiff.mp hn).1).1
            have hlt : (2:ℝ)^(k+1)<(n:ℝ)/X := by
              apply (lt_div_iff₀ hX).2
              by_contra! hc'
              exact hnot (mem_filter.mpr ⟨hR,hc'⟩)
            have ht : 0<(n:ℝ)/X := hy.trans hlt
            exact mul_le_mul_of_nonneg_left ((grid_b_inv_sq ht).trans
              (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hy)
                (pow_le_pow_left₀ hy.le hlt.le 2))) (hw n)
          _ = (∑ n∈B\A,w n)*(3/((2:ℝ)^(k+1))^2) := by rw [sum_mul]
          _ ≤ (K*√((2:ℝ)^(k+2)*X))*(3/((2:ℝ)^(k+1))^2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun n _ _=>hw n)).trans
              (hc _ hz)
          _ ≤ (3/(2:ℝ)^(k+1))*K*√X := by
            apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK)
              (by positivity : 0≤3/((2:ℝ)^(k+1))^2)).trans_eq
            field_simp [hy.ne'] <;> ring
      have he : (∑ n∈B,F n)=(∑ n∈B\A,F n)+(∑ n∈A,F n) :=
        (sum_sdiff hAB).symm
      rw [he]
      apply (add_le_add hlayer ih).trans_eq
      rw [pow_succ (2:ℝ) k]
      have hp : (2:ℝ)^k≠0 := by positivity
      field_simp [hp] <;> ring
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (((R.sup id:ℕ):ℝ)/X) (show (1:ℝ)<2 by norm_num)
  have he : dyadicSet R X k=R := by
    ext n
    simp only [dyadicSet,mem_filter]
    refine ⟨And.left,fun hn=>⟨hn,?_⟩⟩
    have hle : n≤R.sup id := le_sup (f:=id) hn
    have hleR : (n:ℝ)≤(R.sup id:ℕ) := by exact_mod_cast hle
    exact hleR.trans (((div_lt_iff₀ hX).mp hk).le.trans (by
      rw [pow_succ (2:ℝ) k]
      have hp : 0≤(2:ℝ)^k*X := by positivity
      linarith))
  rw [←he]
  exact (haux k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hK) (sqrt_nonneg _))

#print axioms grid_b_inv_sq
#print axioms dyadic_b_mass
end Kourovka.Analytic
