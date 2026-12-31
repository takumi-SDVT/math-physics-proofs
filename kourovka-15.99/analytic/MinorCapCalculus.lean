import MinorEnvelopeCalculus
import MinorEnvelopeDecay

noncomputable section
namespace MinorEnvelope
open Real Set

/-- In R12b the constant C is log(9 X^(1/3) / 20.04).
The term .001 is included in .41515. -/
def capCore (C r : ℝ) : ℝ :=
  0.27125 * log (1 + log (40*r)/(2*(C-log r))) + 0.41515

def capA (C r : ℝ) : ℝ :=
  (capCore C r * log r + 0.8764) * √(Z r) + 2.526

lemma rateLogLarge {r : ℝ} (hr : 300000≤r) : Rate log r 0.1 := by
  have hp : 0<r := by linarith
  have hl : 10≤log r := by
    apply (le_log_iff_exp_le hp).2
    calc
      exp 10 = exp 1 ^ 10 := by rw [←exp_nat_mul]; norm_num
      _ ≤ (2.72:ℝ)^10 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
      _ ≤ r := by norm_num; linarith
  refine ofSlope (by linarith) (hasDerivAt_log hp.ne') (by positivity) ?_
  rw [mul_inv_cancel₀ hp.ne']
  linarith

lemma rateCap {C r : ℝ} (hr : 300000≤r) (hd : 6≤C-log r) :
    Rate (capCore C) r 0.11 := by
  let d := C-log r
  let u := log (40*r)
  have hp : 0<r := by linarith
  have hdp : 0<d := by dsimp [d]; linarith
  have hup : 0<u := log_pos (by nlinarith)
  have harg : 0<1+u/(2*d) := by positivity
  have hlo : 0.41515≤capCore C r := by
    unfold capCore
    change _≤0.27125*log (1+u/(2*d))+0.41515
    have : 1≤1+u/(2*d) := by linarith [div_nonneg hup.le (show 0≤2*d by positivity)]
    linarith [mul_nonneg (show 0≤(0.27125:ℝ) by norm_num) (log_nonneg this)]
  have hu : HasDerivAt (fun x : ℝ => log (40*x)) (1/r) r := by
    convert ((hasDerivAt_id' r).const_mul 40).log (by positivity : 40*r≠0) using 1
    field_simp
  have hd' : HasDerivAt (fun x : ℝ => C-log x) (-1/r) r := by
    convert (hasDerivAt_const r C).sub (hasDerivAt_log hp.ne') using 1
    ring
  have hv : HasDerivAt (capCore C) (0.27125*(1+u/d)/(r*(2*d+u))) r := by
    have h := (((((hu.fun_div (hd'.const_mul 2) (by positivity : 2*d≠0)).const_add 1).log harg.ne').const_mul 0.27125).add_const 0.41515)
    convert h using 1
    · rfl
    change _ = 0.27125*(((1/r*(2*d)-u*(2*(-1/r)))/(2*d)^2)/(1+u/(2*d)))
    field_simp [hp.ne',hdp.ne',show 2*d+u≠0 by positivity]
    ring
  refine ofSlope (by linarith) hv (by positivity) ?_
  have h1 : r*(0.27125*(1+u/d)/(r*(2*d+u))) ≤ 0.27125/d := by
    rw [show r*(0.27125*(1+u/d)/(r*(2*d+u))) = 0.27125*(d+u)/(d*(2*d+u)) by
      field_simp [hp.ne',hdp.ne',show 2*d+u≠0 by positivity]]
    apply (div_le_iff₀ (show 0<d*(2*d+u) by positivity)).2
    rw [show 0.27125/d*(d*(2*d+u)) = 0.27125*(2*d+u) by field_simp [hdp.ne']]
    linarith
  exact h1.trans (by
    apply (div_le_iff₀ hdp).2
    have hd6 : 6≤d := hd
    nlinarith [mul_le_mul hlo hd6 (by norm_num : 0≤(6:ℝ)) (by linarith)])

lemma rateCapA {C r : ℝ} (hr : 300000≤r) (hd : 6≤C-log r) :
    Rate (capA C) r 0.3 := by
  have h := (rateCap hr hd).mul (rateLogLarge hr)
  have k := (h.add ((constant r (show (0:ℝ)<0.8764 by norm_num)).weaken (by norm_num))).mul
    (rateZ (by linarith : 300≤r)).root
  exact (k.add ((constant r (show (0:ℝ)<2.526 by norm_num)).weaken (by norm_num))).weaken (by norm_num)

theorem capA_decay_interval {C R : ℝ} (hR : 300000≤R) (hdR : 6≤C-log R) :
    AntitoneOn (fun r : ℝ => capA C r / r^(0.3:ℝ)) (Icc 300000 R) := by
  have rr (r : ℝ) (hr : r∈Icc (300000:ℝ) R) : Rate (capA C) r 0.3 := by
    apply rateCapA hr.1
    have h := log_le_log (by linarith [hr.1] : 0<r) hr.2
    linarith
  have q (r : ℝ) (hr : r∈Icc (300000:ℝ) R) := quotient (by linarith [hr.1]) (rr r hr)
  exact antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx => (q x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (q x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (q x (interior_subset hx)).2)

def capAFrozen (C R r : ℝ) : ℝ :=
  (capCore C R * log r + 0.8764) * √(Z r) + 2.526

def capMinA (C R r : ℝ) : ℝ :=
  (capCore C (min r R) * log r + 0.8764) * √(Z r) + 2.526

lemma rateFrozen {C R r : ℝ} (hr : 300000≤r)
    (hR : 300000≤R) (hdR : 6≤C-log R) :
    Rate (capAFrozen C R) r 0.3 := by
  have hc := (rateCap hR hdR).pos
  have h := (constant r hc).mul (rateLogLarge hr)
  have k := (h.add ((constant r (show (0:ℝ)<0.8764 by norm_num)).weaken (by norm_num))).mul
    (rateZ (by linarith : 300≤r)).root
  exact (k.add ((constant r (show (0:ℝ)<2.526 by norm_num)).weaken (by norm_num))).weaken (by norm_num)

lemma capA_frozen_antitone {C R : ℝ} (hR : 300000≤R) (hdR : 6≤C-log R) :
    AntitoneOn (fun r : ℝ => capAFrozen C R r / r^(0.3:ℝ)) (Ici R) := by
  have q (r : ℝ) (hr : r∈Ici R) := quotient
    (by linarith [show R≤r from hr] : 300≤r)
    (rateFrozen (hR.trans hr) hR hdR)
  exact antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (q x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (q x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (q x (interior_subset hx)).2)

theorem capMinA_antitone {C R : ℝ} (hR : 300000≤R) (hdR : 6≤C-log R) :
    AntitoneOn (fun r : ℝ => capMinA C R r / r^(0.3:ℝ)) (Ici 300000) := by
  intro s hs t ht hst
  have hs' : 300000≤s := hs
  by_cases htr : t≤R
  · simpa [capMinA,capA,min_eq_left (hst.trans htr),min_eq_left htr] using
      capA_decay_interval hR hdR ⟨hs',hst.trans htr⟩ ⟨ht,htr⟩ hst
  · have hrt : R≤t := by linarith
    by_cases hsr : s≤R
    · have h1 := capA_decay_interval hR hdR ⟨hs',hsr⟩ ⟨hR,le_rfl⟩ hsr
      have h2 := capA_frozen_antitone hR hdR (show R∈Ici R by simp) hrt hrt
      have he : capA C R = capAFrozen C R R := rfl
      change capA C R / R^(0.3:ℝ) ≤ capA C s / s^(0.3:ℝ) at h1
      rw [he] at h1
      simpa [capMinA,capA,capAFrozen,min_eq_left hsr,min_eq_right hrt] using h2.trans h1
    · have hrs : R≤s := by linarith
      simpa [capMinA,capAFrozen,min_eq_right hrs,min_eq_right hrt] using
        capA_frozen_antitone hR hdR hrs hrt hst

theorem capMinA_sqrt_decay {C R s t : ℝ} (hR : 300000≤R) (hdR : 6≤C-log R)
    (hs : 300000≤s) (hst : s≤t) :
    capMinA C R t/√t ≤ (capMinA C R s/√s)*(s/t)^(0.2:ℝ) := by
  have hp : 0<s := by linarith
  have ht : 0<t := hp.trans_le hst
  have hanti := capMinA_antitone hR hdR (show s∈Ici 300000 from hs) (show t∈Ici 300000 from hs.trans hst) hst
  have h1 : √t=t^(0.3:ℝ)*t^(0.2:ℝ) := by rw [←rpow_add ht,sqrt_eq_rpow]; congr 1; norm_num
  have h2 : √s=s^(0.3:ℝ)*s^(0.2:ℝ) := by rw [←rpow_add hp,sqrt_eq_rpow]; congr 1; norm_num
  rw [h1,h2,div_rpow hp.le ht.le,←div_div]
  calc
    _ ≤ (capMinA C R s/s^(0.3:ℝ))/t^(0.2:ℝ) :=
      div_le_div_of_nonneg_right hanti (rpow_nonneg ht.le _)
    _ = _ := by field_simp [(rpow_pos_of_pos hp (0.3:ℝ)).ne',(rpow_pos_of_pos hp (0.2:ℝ)).ne',(rpow_pos_of_pos ht (0.2:ℝ)).ne']

#print axioms capMinA_sqrt_decay
end MinorEnvelope
