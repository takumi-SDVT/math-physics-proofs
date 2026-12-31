import Tool2FinitePointLink
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set

lemma R_nonneg {x t : ℝ} (hx : 0<x) (ht : 2≤t) (hmax : t≤x^(1/3:ℝ)/3) :
    0≤R x t := by
  have hden : 1<9*x^(1/3:ℝ)/(2.004*t) := by
    apply (lt_div_iff₀ (by positivity : 0<2.004*t)).mpr
    linarith
  have hlog : 0<log (9*x^(1/3:ℝ)/(2.004*t)) := log_pos hden
  have hlt : 0≤log (4*t) := log_nonneg (by linarith)
  unfold R
  have : 0≤log (1+log (4*t)/(2*log (9*x^(1/3:ℝ)/(2.004*t)))) :=
    log_nonneg (le_add_of_nonneg_right (div_nonneg hlt (by positivity)))
  positivity

theorem pointLow_z_mono {x t z z' : ℝ} (hx : 0<x) (ht : 2≤t)
    (hmax : t≤x^(1/3:ℝ)/3) (hz : z≤z') :
    pointLow x t z≤pointLow x t z' := by
  have hR := R_nonneg hx ht hmax
  have htlog : 0≤log t := log_nonneg (by linarith)
  have ha : 0≤ R x t*log t+0.8764 := by positivity
  have hL : Lz t z≤Lz t z' := by
    unfold Lz
    gcongr
  unfold pointLow
  gcongr

/-- This large-q factor decreases once log x is at least 40. -/
lemma logPower_decay (a b : ℝ) (ha : 1/6≤a) (hb : 0≤b) (hb' : b≤1.5) :
    AntitoneOn (fun L : ℝ => exp (-a*L)*L^b) (Ici 40) := by
  have he (L : ℝ) (hL : 40≤L) : exp (-a*L)*L^b=exp (-a*L+b*log L) := by
    have hLp : 0<L := by linarith
    rw [exp_add,show b*log L=log L*b by ring,←rpow_def_of_pos hLp]
  have hmono : AntitoneOn (fun L : ℝ=> -a*L+b*log L) (Ici 40) := by
    have hd (L : ℝ) (hL : 40≤L) : HasDerivAt (fun L : ℝ=> -a*L+b*log L) (-a+b/L) L := by
      have h := ((hasDerivAt_id' L).const_mul (-a)).add ((hasDerivAt_log (by linarith : L≠0)).const_mul b)
      convert h using 1 <;> simp [div_eq_mul_inv]
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro L hL
      exact (hd L hL).continuousAt.continuousWithinAt
    · intro L hL
      exact (hd L (interior_subset hL)).differentiableAt.differentiableWithinAt
    · intro L hL
      have hL' : 40≤L := interior_subset hL
      rw [(hd L hL').deriv]
      have h1 : b/L≤1.5/40 := (div_le_div_of_nonneg_left hb (by norm_num) hL').trans
        (div_le_div_of_nonneg_right hb' (by norm_num))
      linarith
  intro L hL M hM hLM
  change exp (-a*M)*M^b≤exp (-a*L)*L^b
  rw [he M hM,he L hL]
  exact exp_le_exp.mpr (hmono hL hM hLM)

lemma xPower_decay {x y a b : ℝ} (hx : 0<x) (hl : 40≤log x) (hxy : x≤y)
    (ha : 1/6≤a) (hb : 0≤b) (hb' : b≤1.5) :
    y^(-a)*log y^b≤x^(-a)*log x^b := by
  have hy : 0<y := hx.trans_le hxy
  have hlog := log_le_log hx hxy
  have h := logPower_decay a b ha hb hb' hl (hl.trans hlog) hlog
  change exp (-a*log y)*log y^b≤exp (-a*log x)*log x^b at h
  rw [show -a*log y=log y*(-a) by ring,show -a*log x=log x*(-a) by ring,
    ←rpow_def_of_pos hx,←rpow_def_of_pos hy] at h
  exact h

lemma pointHigh_mono {x y : ℝ} (hx : 0<x) (hl : 40≤log x) (hxy : x≤y) :
    pointHigh y≤pointHigh x := by
  have h1 := xPower_decay hx hl hxy (a:=1/6) (b:=3/2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := xPower_decay hx hl hxy (a:=1/3) (b:=1) (by norm_num) (by norm_num) (by norm_num)
  rw [rpow_one,rpow_one] at h2
  unfold pointHigh
  have hh1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤0.276)
  have hh2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤1234)
  simpa only [mul_assoc] using add_le_add hh1 hh2

lemma pointHigh_eq {x : ℝ} (hx : 0<x) : pointHigh x=G31.hLargeQ x := by
  unfold pointHigh G31.hLargeQ
  dsimp only
  have h : x^(-(1/3):ℝ)=x^(-(1/6):ℝ)*x^(-(1/6):ℝ) := by
    rw [←rpow_add hx]; congr 1; ring
  rw [h]
  ring

#print axioms pointLow_z_mono
#print axioms pointHigh_mono
#print axioms pointHigh_eq
end Kourovka.Analytic.Tool2
