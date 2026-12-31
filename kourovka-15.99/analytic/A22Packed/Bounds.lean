import A22Packed.Scale
noncomputable section
namespace A22
open Real
def eps : ℝ := 1/10000000000000000
variable {x t : ℝ}
lemma rp (i : I) : 0 < r i := by linarith [(data i).2.2.2.2.1]
lemma fp (i : I) : 0 < F i := (data i).2.2.2.2.2.1
lemma sp (i : I) : 0 ≤ S i := (data i).2.2.1
lemma su (i : I) : S i ≤ 1.5 := (data i).2.2.2.1
namespace Scale
variable (h : Scale x t)
include h
lemma tp : 0 < t := by linarith [h.t1]
lemma xp : 0 < x := by linarith [h.x1]
lemma lp : 0 ≤ log x := log_nonneg h.x1
lemma xpI (i : I) : 0 < X x i := div_pos (mul_pos h.xp (data i).2.1) (data i).1
lemma xl (i : I) : (r i*t^2)^2 ≤ X x i := by
  rw [X,le_div_iff₀ (data i).1,h.xid]
  convert mul_le_mul_of_nonneg_right (data i).2.2.2.2.2.2.2.1 (show 0 ≤ t^4 by positivity) using 1 <;> ring
lemma coarse (i : I) : 10^21*t^3 ≤ X x i := by
  have ht := h.tp
  refine le_trans ?_ (h.xl i)
  calc
    _ ≤ (50000000000*t^2)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h.t1 (show 0 ≤ t^3 by positivity),
        show 0 ≤ t^3 by positivity]
    _ ≤ _ := by gcongr; exact (data i).2.2.2.2.1
lemma den (i : I) : 10^21*t^3 ≤ L*X x i :=
  (h.coarse i).trans (le_mul_of_one_le_left (h.xpI i).le (by linarith [Llow]))
lemma cap0 (i : I) : 0 ≤ cap x i :=
  div_nonneg (mul_nonneg (sp i) h.lp) (mul_pos Lpos (h.xpI i)).le
lemma capU (i : I) : x * cap x i ≤ F i * t := by
  have ht := h.tp
  have hx := h.xp
  have hc := (data i).1
  have hw := (data i).2.1
  have hf := fp i
  have hl := Lpos
  unfold cap X
  field_simp
  have a := (data i).2.2.2.2.2.2.2.2
  have b := mul_le_mul_of_nonneg_left h.lg (mul_nonneg (sp i) hc.le)
  have d := mul_le_mul_of_nonneg_left Llow (show 0 ≤ F i*t*w i by positivity)
  nlinarith only [b,d,mul_le_mul_of_nonneg_right a ht.le]
lemma ppU (i : I) : t*pp x i ≤ 12/r i := by
  have ht := h.tp
  have hr := rp i
  have hx := h.xpI i
  have hl := Lpos
  have a : r i*t ≤ √(X x i) := by
    refine le_trans ?_ ((le_sqrt (by positivity) hx.le).mpr (h.xl i))
    exact mul_le_mul_of_nonneg_left (by nlinarith [h.t1]) hr.le
  unfold pp
  rw [← sq_sqrt hx.le] -- also changes the radicand
  rw [sqrt_sq (sqrt_nonneg _)]
  have hs := sqrt_pos_of_pos hx
  field_simp
  nlinarith only [a,mul_le_mul_of_nonneg_right Llow hs.le,hs]
lemma smallU (i : I) : t*small x i ≤ eps := by
  have ht := h.tp
  have hx := h.xpI i
  have ht3 : t ≤ t^3 := by simpa using (pow_le_pow_right₀ h.t1 (show 1 ≤ 3 by decide))
  have hx19 : 19 ≤ X x i := by linarith [h.coarse i,h.t1]
  have a : (19/X x i)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hx).mpr hx19)
  have b := mul_le_mul (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<19)) a
    (by positivity) (by norm_num)
  rw [small,← mul_div_assoc,div_le_iff₀ (mul_pos Lpos hx)]
  unfold eps
  linarith only [h.den i,ht3,ht,mul_le_mul_of_nonneg_left b ht.le]
lemma part (i : I) {k : ℝ} (hk : k ≤ 110*t) :
    t * (log x*k/(L*X x i)) ≤ eps/2 := by
  have ht := h.tp
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos Lpos (h.xpI i))]
  have a := mul_le_mul_of_nonneg_left hk h.lp
  have b := mul_le_mul_of_nonneg_right h.lg (show 0 ≤ 110*t by positivity)
  unfold eps
  linarith only [mul_le_mul_of_nonneg_left (a.trans b) ht.le,h.den i,
    show 0 < t^3 by positivity]
lemma eqU (i j : I) : t*equal x i j ≤ eps := by
  have hi := h.xpI i
  have hj := h.xpI j
  have hl := Lpos
  rw [show equal x i j = log x * (1.01*S j)/(L*X x j) by unfold equal U; field_simp]
  exact (h.part j (by linarith [su j,h.t1])).trans (by norm_num [eps])
lemma dirU (i j : I) : t*directed x i j ≤ eps := by
  have hi := h.xpI i
  have hj := h.xpI j
  have hl := Lpos
  rw [show directed x i j = log x * (S i*1.01624*(1+log x))/(L*X x i) +
      log x * (2*S j*1.01)/(L*X x j) by unfold directed U; field_simp,mul_add]
  have a := mul_le_mul_of_nonneg_right (su i) (show 0 ≤ 1+log x by linarith [h.lp])
  exact (add_le_add (h.part i (by linarith [h.lg,h.t1])) (h.part j (by linarith [su j,h.t1]))).trans
    (by linarith)
end Scale
end A22
