import BadPowerMass
import Kourovka.Analytic.BadWeightBounds
import Parseval

noncomputable section
namespace Kourovka.Analytic
open Real Finset Set MeasureTheory A17Local
open scoped ArithmeticFunction.vonMangoldt
set_option maxHeartbeats 700000

lemma t_mul_b_le_two {t : ℝ} (ht : 0<t) : t*A17.b t≤2 := by
  by_cases h : t≤2
  · calc
      _ ≤ t*0.736 := mul_le_mul_of_nonneg_left (gaussian_b_le_sup t) ht.le
      _ ≤ _ := by linarith
  · have ht2 : 2<t := lt_of_not_ge h
    calc
      _ ≤ t*(3/t^2) := mul_le_mul_of_nonneg_left (grid_b_inv_sq ht) ht.le
      _ = 3/t := by field_simp
      _ ≤ _ := (div_le_iff₀ ht).2 (by linarith)

lemma lambda_b_log {X : ℝ} (hX : 1≤X) (n : ℕ) :
    Λ n*A17.b (n/X)≤log X+2 := by
  have hx : 0<X := by linarith
  have hlog := log_nonneg hX
  by_cases hn : n=0
  · simp [hn]; linarith
  · have hp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have ht : 0<(n:ℝ)/X := div_pos hp hx
    have h1 := log_le_sub_one_of_pos ht
    rw [log_div hp.ne' hx.ne'] at h1
    have hb := grid_b_nonneg ((n:ℝ)/X)
    have hb1 : A17.b ((n:ℝ)/X)≤1 := (gaussian_b_le_sup _).trans (by norm_num)
    calc
      _ ≤ log (n:ℝ)*A17.b (n/X) := mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log hb
      _ ≤ (log X+(n:ℝ)/X)*A17.b (n/X) :=
        mul_le_mul_of_nonneg_right (by linarith) hb
      _ ≤ log X+2 := by
        rw [add_mul]
        linarith [mul_le_of_le_one_right hlog hb1,t_mul_b_le_two ht]

def keptCoeff (X : ℝ) (n : ℕ) : ℂ :=
  if n.Prime ∧ sqrt X<(n:ℝ) then A17.coeff X n else 0

def omittedCoeff (X : ℝ) (n : ℕ) : ℂ :=
  if n.Prime ∧ sqrt X<(n:ℝ) then 0 else A17.coeff X n

lemma kept_prime {X : ℝ} {n : ℕ} (h : keptCoeff X n≠0) : n.Prime ∧ sqrt X<(n:ℝ) := by
  unfold keptCoeff at h
  split at h
  · assumption
  · contradiction
lemma kept_summable {X : ℝ} (hx : 0<X) : Summable fun n=>‖keptCoeff X n‖ := by
  refine Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (fun n=>?_) (A17.absSum hx)
  unfold keptCoeff; split <;> simp [norm_nonneg]
lemma omit_summable {X : ℝ} (hx : 0<X) : Summable fun n=>‖omittedCoeff X n‖ := by
  refine Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (fun n=>?_) (A17.absSum hx)
  unfold omittedCoeff; split <;> simp [norm_nonneg]

lemma omit_term_le {X : ℝ} (hx : 1≤X) (n : ℕ) :
    ‖omittedCoeff X n‖^2 ≤
    (log X+2)*(A22.nzWeight n*A17.b (n/X)) +
      if 0<n ∧ (n:ℝ)≤sqrt X then log X^2/X^2 else 0 := by
  have hxp : 0<X := by linarith
  have hlog : 0≤log X := log_nonneg hx
  have hb := grid_b_nonneg ((n:ℝ)/X)
  have hl := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
  have hnonneg : 0≤(log X+2)*(A22.nzWeight n*A17.b (n/X)) :=
    mul_nonneg (by linarith) (mul_nonneg (A22.nzWeight_nonneg n) hb)
  unfold omittedCoeff
  by_cases hp : n.Prime
  · by_cases hn : sqrt X<(n:ℝ)
    · rw [if_pos ⟨hp,hn⟩]
      simp only [norm_zero,zero_pow (by decide: (2:ℕ)≠0)]
      split <;> positivity
    · rw [if_neg (by simp [hp,hn]),A17.square]
      have hpos : 0<n := hp.pos
      have hn' : (n:ℝ)≤sqrt X := le_of_not_gt hn
      rw [if_pos ⟨hpos,hn'⟩]
      have hnp : (0:ℝ)<n := by exact_mod_cast hpos
      have hsx : sqrt X≤X := (Real.sqrt_le_iff).2 ⟨hxp.le,by nlinarith⟩
      have hnX : (n:ℝ)≤X := hn'.trans hsx
      have hΛ : Λ n≤log X := ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log hnp hnX)
      have hbb : A17.b (n/X)≤1/X := by
        refine (gaussian_b_le_sq _).trans ?_
        rw [div_pow, show (1/X:ℝ)=X/X^2 by field_simp]
        apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hxp)).mpr
        have hs := pow_le_pow_left₀ hnp.le hn' 2
        rw [sq_sqrt hxp.le] at hs
        exact hs
      have hterm : A17.term X n≤log X^2/X^2 := by
        unfold A17.term
        split
        · rw [←mul_pow,←div_pow]
          apply pow_le_pow_left₀ (mul_nonneg hl hb)
          exact (mul_le_mul hΛ hbb hb hlog).trans_eq (by ring)
        · positivity
      linarith
  · rw [if_neg (by simp [hp]),A17.square]
    have hnz : A22.nzWeight n=Λ n := by simp [A22.nzWeight,hp]
    have hlb : A17.term X n≤(log X+2)*(A22.nzWeight n*A17.b (n/X)) := by
      rw [hnz,A17.term]
      split
      · rw [←mul_pow,sq]
        exact mul_le_mul_of_nonneg_right (lambda_b_log hx n) (mul_nonneg hl hb)
      · simpa [hnz] using hnonneg
    exact hlb.trans (le_add_of_nonneg_right (by split <;> positivity))

theorem omitted_square_sum (hnp : A22.NonprimeCumulative) {X : ℝ} (hx : 1≤X) :
    (∑' n,‖omittedCoeff X n‖^2)≤
      (log X+2)*(1.4262*10*sqrt X)+sqrt X*(log X^2/X^2) := by
  have hxp : 0<X := by linarith
  have hlog : 0≤log X := log_nonneg hx
  apply Real.tsum_le_of_sum_le (fun n=>sq_nonneg _)
  intro R
  calc
    _ ≤ ∑ n∈R, ((log X+2)*(A22.nzWeight n*A17.b (n/X)) +
      if 0<n ∧ (n:ℝ)≤sqrt X then log X^2/X^2 else 0) := sum_le_sum (fun n _=>omit_term_le hx n)
    _ = (log X+2)*(∑ n∈R,A22.nzWeight n*A17.b (n/X)) +
      (∑ n∈R, if 0<n ∧ (n:ℝ)≤sqrt X then log X^2/X^2 else 0) := by rw [sum_add_distrib,mul_sum]
    _ ≤ _ := by
      apply add_le_add (mul_le_mul_of_nonneg_left (A22.powerMass_b hnp R hxp) (by linarith))
      rw [←sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh : R.filter (fun n : ℕ=>0<n ∧ (n:ℝ)≤sqrt X)⊆Icc 1 ⌊sqrt X⌋₊ := by
        intro n hn
        have hn' := (mem_filter.mp hn).2
        exact mem_Icc.mpr ⟨hn'.1,(Nat.le_floor_iff (sqrt_nonneg X)).2 hn'.2⟩
      have hcard := Finset.card_le_card hh
      rw [Nat.card_Icc] at hcard
      have hc : (R.filter (fun n : ℕ=>0<n ∧ (n:ℝ)≤sqrt X)).card≤⌊sqrt X⌋₊ := by omega
      exact (by exact_mod_cast hc : ((R.filter (fun n : ℕ=>0<n ∧ (n:ℝ)≤sqrt X)).card:ℝ)≤⌊sqrt X⌋₊).trans (Nat.floor_le (sqrt_nonneg X))

#print axioms omitted_square_sum
end Kourovka.Analytic
