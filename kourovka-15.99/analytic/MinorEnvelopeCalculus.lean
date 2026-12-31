import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real Set
noncomputable section
namespace MinorEnvelope

def Z (t : ℝ) := 1.782 * log (log (t / 2)) + 2.507 / log (log (t / 2))
def Ru (t : ℝ) := 0.27125 * log (1 + log (4*t) / (2 * log (27 / 2.004))) + 0.41415
def A (t : ℝ) := (Ru t * log t + 0.8764) * √(Z t) + 2.526
def B (t : ℝ) := 2 * (Z t * (3.25 * log t + 7.82) + 13.66 * log t + 37.55)

/-- A pointwise upper bound on the logarithmic derivative, with signs. -/
structure Rate (f : ℝ → ℝ) (t c : ℝ) : Prop where
  pos : 0 < f t
  diff : DifferentiableAt ℝ f t
  inc : 0 ≤ deriv f t
  bound : t * deriv f t ≤ c * f t

variable {f g : ℝ → ℝ} {t c d : ℝ}

lemma ofSlope {v : ℝ} (hp : 0 < f t) (hv : HasDerivAt f v t)
    (hs : 0 ≤ v) (hb : t * v ≤ c * f t) : Rate f t c :=
  ⟨hp, hv.differentiableAt, hv.deriv.symm ▸ hs, by rwa [hv.deriv]⟩

lemma Rate.weaken (h : Rate f t c) (e : c ≤ d) : Rate f t d :=
  { h with bound := h.bound.trans (mul_le_mul_of_nonneg_right e h.pos.le) }

lemma constant (t : ℝ) {k : ℝ} (hk : 0 < k) : Rate (fun _ => k) t 0 :=
  ofSlope hk (hasDerivAt_const t k) le_rfl (by simp)

lemma Rate.add (h : Rate f t c) (k : Rate g t c) :
    Rate (fun x => f x + g x) t c := by
  refine ofSlope (add_pos h.pos k.pos) (h.diff.hasDerivAt.add k.diff.hasDerivAt)
    (add_nonneg h.inc k.inc) ?_
  linarith only [h.bound, k.bound]

lemma Rate.mul (h : Rate f t c) (k : Rate g t d) :
    Rate (fun x => f x * g x) t (c+d) := by
  refine ofSlope (mul_pos h.pos k.pos) (h.diff.hasDerivAt.mul k.diff.hasDerivAt)
    (add_nonneg (mul_nonneg h.inc k.pos.le) (mul_nonneg h.pos.le k.inc)) ?_
  linarith only [mul_le_mul_of_nonneg_right h.bound k.pos.le,
    mul_le_mul_of_nonneg_left k.bound h.pos.le]

lemma Rate.root (h : Rate f t c) : Rate (fun x => √(f x)) t (c/2) := by
  have hp := sqrt_pos.2 h.pos
  refine ofSlope hp (h.diff.hasDerivAt.sqrt h.pos.ne')
    (div_nonneg h.inc (by positivity)) ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * √(f t))]
  exact h.bound.trans_eq (by conv => lhs; rw [← sq_sqrt h.pos.le]
                             ring)

lemma logBounds (ht : 300 ≤ t) :
    5 ≤ log (t/2) ∧ 5.6 ≤ log t ∧ 1.3 ≤ log (log (t/2)) ∧
    2 ≤ log (27 / 2.004) ∧ 6 ≤ log (4*t) := by
  have p : 0 < t := by linarith
  have e : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]
  have a : 5 ≤ log (t/2) := by
    apply (le_log_iff_exp_le (by positivity)).2
    calc
      exp 5 = exp 1 ^ 5 := by simp
      _ ≤ (2.72 : ℝ)^5 := pow_le_pow_left₀ (exp_pos _).le e _
      _ ≤ t/2 := by linarith
  have b := log_two_gt_d9
  have l := log_div p.ne' (by norm_num : (2 : ℝ) ≠ 0)
  refine ⟨a, by linarith, ?_, ?_, ?_⟩
  · have u := log_le_log (by norm_num : (0 : ℝ) < 2*2)
      (show 2*2 ≤ log (t/2) by linarith)
    rw [log_mul (by norm_num) (by norm_num)] at u
    linarith
  · apply (le_log_iff_exp_le (by norm_num)).2
    calc
      exp 2 = exp 1 ^ 2 := by simp
      _ ≤ (2.72 : ℝ)^2 := pow_le_pow_left₀ (exp_pos _).le e _
      _ ≤ _ := by norm_num
  · rw [log_mul (by norm_num) p.ne']
    have u := log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
    linarith

lemma rateZ (ht : 300 ≤ t) : Rate Z t 0.09 := by
  obtain ⟨ha, _, hb, _, _⟩ := logBounds ht
  let u := log (t/2)
  let y := log u
  have pt : 0 < t := by linarith
  have pu : 0 < u := by unfold u; linarith
  have py : 0 < y := by unfold y u; linarith
  change 5 ≤ u at ha
  change 1.3 ≤ y at hb
  have low : 4 ≤ Z t := by
    change 4 ≤ 1.782 * y + 2.507 / y
    rw [← sub_le_iff_le_add', le_div_iff₀ py]
    nlinarith [sq_nonneg (y - 1.125)]
  have coeff : 0 ≤ 1.782 - 2.507 / y^2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < y^2)]
    nlinarith
  have hy : HasDerivAt (fun x : ℝ => log (log (x/2))) (1/(t*u)) t := by
    have h := (((hasDerivAt_id' t).div_const 2).log
      (by positivity : t/2 ≠ 0)).log pu.ne'
    convert h using 1
    unfold u
    field_simp
  have hz : HasDerivAt Z ((1.782 - 2.507 / y^2) / (t*u)) t := by
    have h := (hy.const_mul 1.782).add ((hasDerivAt_const t (2.507 : ℝ)).fun_div hy py.ne')
    convert h using 1
    · rfl
    change _ = 1.782 * (1/(t*u)) + (0 * y - 2.507 * (1/(t*u))) / y^2
    ring
  refine ofSlope (by linarith) hz (div_nonneg coeff (by positivity)) ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < t*u), mul_left_comm (0.09 * Z t)]
  apply mul_le_mul_of_nonneg_left _ pt.le
  have h := mul_le_mul low ha (by norm_num) (by linarith)
  linarith [show 0 ≤ 2.507 / y^2 by positivity]

lemma rateRu (ht : 300 ≤ t) : Rate Ru t 0.066 := by
  obtain ⟨_, _, _, hd, hw⟩ := logBounds ht
  let a := 2 * log (27 / 2.004)
  let w := log (4*t)
  have pt : 0 < t := by linarith
  have pa : 0 < a := by unfold a; linarith
  have pw : 0 < w := by unfold w; linarith
  have den : 10 ≤ a + w := by unfold a w; linarith
  have arg : 1 ≤ 1 + w/a := le_add_of_nonneg_right (by positivity)
  have low : 0.41415 ≤ Ru t := by
    change _ ≤ 0.27125 * log (1+w/a) + 0.41415
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (log_nonneg arg))
  have hw' : HasDerivAt (fun x : ℝ => log (4*x)) (1/t) t := by
    convert ((hasDerivAt_id' t).const_mul 4).log (by positivity : 4*t ≠ 0) using 1
    field_simp
  have hv : HasDerivAt Ru (0.27125 / (t*(a+w))) t := by
    have h := (((((hw'.div_const a).const_add 1).log
      (by positivity : 1 + w/a ≠ 0)).const_mul 0.27125).add_const 0.41415)
    convert h using 1
    · rfl
    change _ = 0.27125 * (1/t/a / (1+w/a))
    rw [show 1+w/a = (a+w)/a by field_simp]
    field_simp
  refine ofSlope (by linarith) hv (by positivity) ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < t*(a+w)), mul_left_comm (0.066 * Ru t)]
  apply mul_le_mul_of_nonneg_left _ pt.le
  linarith only [mul_le_mul low den (by norm_num) (by linarith)]

lemma rateLog (ht : 300 ≤ t) : Rate log t 0.18 := by
  have h := (logBounds ht).2.1
  have pt : 0 < t := by linarith
  refine ofSlope (by linarith) (hasDerivAt_log pt.ne') (by positivity) ?_
  rw [mul_inv_cancel₀ pt.ne']
  linarith

lemma rateA (ht : 300 ≤ t) : Rate A t 0.291 := by
  have h := (rateRu ht).mul (rateLog ht)
  have k := (h.add ((constant t (show (0 : ℝ) < 0.8764 by norm_num)).weaken
    (by norm_num))).mul (rateZ ht).root
  exact (k.add ((constant t (show (0 : ℝ) < 2.526 by norm_num)).weaken
    (by norm_num))).weaken (by norm_num)

lemma rateB (ht : 300 ≤ t) : Rate B t 0.27 := by
  have lin (m : ℝ) (hm : 0 < m) := (constant t hm).mul (rateLog ht)
  have h := (rateZ ht).mul ((lin 3.25 (by norm_num)).add
    ((constant t (show (0 : ℝ) < 7.82 by norm_num)).weaken (by norm_num)))
  have k := (h.add ((lin 13.66 (by norm_num)).weaken (by norm_num))).add
    ((constant t (show (0 : ℝ) < 37.55 by norm_num)).weaken (by norm_num))
  exact ((constant t (show (0 : ℝ) < 2 by norm_num)).mul k).weaken (by norm_num)

lemma increasing (h : ∀ x, 300 ≤ x → Rate f x c) : MonotoneOn f (Ici 300) :=
  monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x hx => (h x hx).diff.continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).diff.differentiableWithinAt)
    (fun x hx => (h x (interior_subset hx)).inc)

lemma quotient (ht : 300 ≤ t) (h : Rate f t c) :
    DifferentiableAt ℝ (fun x => f x / x ^ c) t ∧
    deriv (fun x => f x / x ^ c) t ≤ 0 := by
  have pt : 0 < t := by linarith
  have pp := rpow_pos_of_pos pt c
  have hv := h.diff.hasDerivAt.fun_div
    ((hasDerivAt_id' t).rpow_const (p := c) (Or.inl pt.ne')) pp.ne'
  refine ⟨hv.differentiableAt, ?_⟩
  rw [hv.deriv, rpow_sub_one pt.ne']
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rw [sub_nonpos, one_mul, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ pt]
  linarith only [mul_le_mul_of_nonneg_right h.bound pp.le]

lemma decreasing (h : ∀ x, 300 ≤ x → Rate f x c) :
    AntitoneOn (fun x => f x / x ^ c) (Ici 300) := by
  have q (x : ℝ) (hx : x ∈ Ici (300 : ℝ)) := quotient hx (h x hx)
  exact antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (q x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (q x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (q x (interior_subset hx)).2)

/-- The uncapped R12b §5 envelope on the full closed ray. -/
theorem minorEnvelopeCalculus :
    (∀ t : ℝ, 300 ≤ t → 0 < Z t ∧ 0 < Ru t ∧ 0 < A t ∧ 0 < B t) ∧
    MonotoneOn Z (Ici 300) ∧ MonotoneOn Ru (Ici 300) ∧
    MonotoneOn A (Ici 300) ∧ MonotoneOn B (Ici 300) ∧
    AntitoneOn (fun t : ℝ => A t / t ^ (0.3 : ℝ)) (Ici 300) ∧
    AntitoneOn (fun t : ℝ => B t / t ^ (0.8 : ℝ)) (Ici 300) :=
  ⟨fun _ ht => ⟨(rateZ ht).pos, (rateRu ht).pos, (rateA ht).pos, (rateB ht).pos⟩,
   increasing (fun _ => rateZ), increasing (fun _ => rateRu),
   increasing (fun _ => rateA), increasing (fun _ => rateB),
   decreasing (fun _ ht => (rateA ht).weaken (by norm_num)),
   decreasing (fun _ ht => (rateB ht).weaken (by norm_num))⟩

end MinorEnvelope
