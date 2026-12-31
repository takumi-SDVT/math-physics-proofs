import Kourovka.Analytic.GaussianDerivatives
import Mathlib.Analysis.Real.Pi.Bounds

namespace Kourovka.Analytic
open MeasureTheory Set Filter Topology

noncomputable def gm := Real.sqrt ((9-Real.sqrt 33)/2)
noncomputable def gp := Real.sqrt ((9+Real.sqrt 33)/2)

theorem sqrt33_bounds : (5.74456:ℝ) < Real.sqrt 33 ∧ Real.sqrt 33 < 5.74457 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤33)
  have hn := Real.sqrt_nonneg (33:ℝ)
  constructor <;> nlinarith

theorem gm_sq : gm^2 = (9-Real.sqrt 33)/2 := by
  unfold gm
  exact Real.sq_sqrt (by linarith [sqrt33_bounds.2])
theorem gp_sq : gp^2 = (9+Real.sqrt 33)/2 := by
  unfold gp
  exact Real.sq_sqrt (by linarith [sqrt33_bounds.1])
theorem gm_pos : 0<gm := Real.sqrt_pos.mpr (by linarith [sqrt33_bounds.2])
theorem gp_pos : 0<gp := Real.sqrt_pos.mpr (by linarith [sqrt33_bounds.1])
theorem gm_lt_gp : gm<gp := by
  have hm := gm_sq
  have hp := gp_sq
  have h := sqrt33_bounds.1
  nlinarith [gm_pos,gp_pos]

theorem gb3_factored (t : ℝ) :
    gb3 t = -t*(t^2-gm^2)*(t^2-gp^2)*gauss t := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤33)
  rw [gm_sq,gp_sq]
  unfold gb3 gterm
  ring_nf
  linear_combination (-1/4:ℝ)*t*gauss t*hs

theorem gb3_neg_left {t : ℝ} (ht : 0≤t) (hm : t≤gm) : gb3 t≤0 := by
  have h1 : t^2-gm^2≤0 := by nlinarith [gm_pos]
  have h2 : t^2-gp^2≤0 := by nlinarith [gp_pos,gm_lt_gp]
  rw [gb3_factored]
  have h3 := mul_nonneg_of_nonpos_of_nonpos h1 h2
  have h4 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) h3
  rw [mul_assoc (-t)]
  exact mul_nonpos_of_nonpos_of_nonneg h4 (by unfold gauss; positivity)

theorem gb3_pos_middle {t : ℝ} (hm : gm≤t) (hp : t≤gp) : 0≤gb3 t := by
  have ht := gm_pos.le.trans hm
  have h1 : 0≤t^2-gm^2 := by nlinarith [gm_pos]
  have h2 : t^2-gp^2≤0 := by nlinarith [gp_pos]
  rw [gb3_factored,mul_assoc (-t)]
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht)
    (mul_nonpos_of_nonneg_of_nonpos h1 h2)) (by unfold gauss; positivity)

theorem gb3_neg_right {t : ℝ} (hp : gp≤t) : gb3 t≤0 := by
  have ht := gp_pos.le.trans hp
  have h1 : 0≤t^2-gm^2 := by nlinarith [gm_pos,gm_lt_gp]
  have h2 : 0≤t^2-gp^2 := by nlinarith [gp_pos]
  rw [gb3_factored,mul_assoc (-t)]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht) (mul_nonneg h1 h2)) (by unfold gauss; positivity)

theorem gb2_at_gm : gb2 gm = (8-2*Real.sqrt 33)*Real.exp (-(9-Real.sqrt 33)/4) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤33)
  have hp : gm^4-5*gm^2+2 = 8-2*Real.sqrt 33 := by
    rw [show gm^4=(gm^2)^2 by ring,gm_sq]
    nlinarith
  unfold gb2 gterm gauss
  simp only [pow_zero,one_mul]
  calc
    _ = (gm^4-5*gm^2+2)*Real.exp (-gm^2/2) := by ring
    _ = _ := by
      rw [hp,gm_sq]
      congr 2
      ring

theorem gb2_at_gp : gb2 gp = (8+2*Real.sqrt 33)*Real.exp (-(9+Real.sqrt 33)/4) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤33)
  have hp : gp^4-5*gp^2+2 = 8+2*Real.sqrt 33 := by
    rw [show gp^4=(gp^2)^2 by ring,gp_sq]
    nlinarith
  unfold gb2 gterm gauss
  simp only [pow_zero,one_mul]
  calc
    _ = (gp^4-5*gp^2+2)*Real.exp (-gp^2/2) := by ring
    _ = _ := by
      rw [hp,gp_sq]
      congr 2
      ring

theorem exp_neg_minor_upper : Real.exp (-(9-Real.sqrt 33)/4) ≤ (0.44315:ℝ) := by
  have he := Real.sum_le_exp_of_nonneg (x:=(0.8138575:ℝ)) (by norm_num) 10
  have hn : (100000/44315:ℝ) ≤ ∑ k∈Finset.range 10, (0.8138575:ℝ)^k / (k.factorial:ℝ) := by
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hx : (0.8138575:ℝ) ≤ (9-Real.sqrt 33)/4 := by linarith [sqrt33_bounds.2]
  have hl := hn.trans (he.trans (Real.exp_le_exp.mpr hx))
  rw [show -(9-Real.sqrt 33)/4 = -((9-Real.sqrt 33)/4) by ring,Real.exp_neg]
  apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num : 0<(0.44315:ℝ))).mpr
  convert hl using 1 <;> norm_num

theorem exp_neg_major_upper : Real.exp (-(9+Real.sqrt 33)/4) ≤ (0.02507:ℝ) := by
  have he := Real.sum_le_exp_of_nonneg (x:=(3.68614:ℝ)) (by norm_num) 18
  have hn : (100000/2507:ℝ) ≤ ∑ k∈Finset.range 18, (3.68614:ℝ)^k / (k.factorial:ℝ) := by
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hx : (3.68614:ℝ) ≤ (9+Real.sqrt 33)/4 := by linarith [sqrt33_bounds.1]
  have hl := hn.trans (he.trans (Real.exp_le_exp.mpr hx))
  rw [show -(9+Real.sqrt 33)/4 = -((9+Real.sqrt 33)/4) by ring,Real.exp_neg]
  apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num : 0<(0.02507:ℝ))).mpr
  convert hl using 1 <;> norm_num

theorem gb2_critical_gap : gb2 gp - gb2 gm < (2.035:ℝ) := by
  have h1 : gb2 gp ≤ (8+2*5.74457)*0.02507 := by
    rw [gb2_at_gp]
    apply mul_le_mul (by linarith [sqrt33_bounds.2]) exp_neg_major_upper (Real.exp_pos _).le
    norm_num
  have h2 : -gb2 gm ≤ (2*5.74457-8)*0.44315 := by
    rw [gb2_at_gm,← neg_mul]
    apply mul_le_mul (by linarith [sqrt33_bounds.2]) exp_neg_minor_upper (Real.exp_pos _).le
    norm_num
  linarith

#print axioms gb3_neg_left
#print axioms gb3_pos_middle
#print axioms gb3_neg_right
#print axioms gb2_critical_gap
end Kourovka.Analytic
