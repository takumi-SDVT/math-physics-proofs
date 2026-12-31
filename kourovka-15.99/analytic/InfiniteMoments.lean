import Tool2BinIntegrate
import Kourovka.Analytic.BadWeightBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MeasureTheory Kourovka.Analytic
set_option maxHeartbeats 600000

def rho (v : ℝ) : ℝ := A17.b v/L1

lemma rho_nonneg (v : ℝ) : 0≤rho v := div_nonneg (grid_b_nonneg _) L1_pos.le
lemma rho_le_sq (v : ℝ) : rho v≤v^2/L1 := div_le_div_of_nonneg_right (gaussian_b_le_sq v) L1_pos.le
lemma rho_integrable : Integrable rho := grid_b_integrable.div_const _
lemma rho_mass : (∫ v in Ioi (0:ℝ),rho v)=1 := by
  unfold rho
  rw [integral_div]
  have hb : (∫ v in Ioi (0:ℝ),A17.b v)=∫ v : ℝ,A17.b v := by
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro v
    by_cases hv : 0<v
    · exact indicator_of_mem hv _
    · rw [indicator_of_notMem (show v∉Ioi (0:ℝ) from hv),A17.b,if_neg hv]
  rw [hb,grid_b_mass,L1,sqrt_div (by positivity : 0≤π),div_self (by positivity)]

lemma L1_lower_exact : (1.253314:ℝ)≤L1 := by
  unfold L1
  rw [le_sqrt (by norm_num) (by positivity)]
  linarith [Real.pi_gt_d6]

lemma pow_integral {p V : ℝ} (hV : 0≤V) (hp : 0≤p) :
    (∫ v in Ioc (0:ℝ) V,v^p)=V^(p+1)/(p+1) := by
  rw [←intervalIntegral.integral_of_le hV,integral_rpow (Or.inl (by linarith))]
  rw [zero_rpow (by linarith : p+1≠0),sub_zero]

lemma pow_integrable {p V : ℝ} (hp : 0≤p) :
    IntegrableOn (fun v : ℝ=>v^p) (Ioc (0:ℝ) V) := by
  exact (continuous_rpow_const hp).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Gaussian small interval moments. The original L1 is retained, and
the numerical certificate may weaken it to its rational lower bound. -/
theorem small_moment {p V : ℝ} (hp0 : 0≤p) (hp : p≤2) (hV : 0≤V) :
    (∫ v in Ioc (0:ℝ) V,v^(-p)*rho v)≤V^(3-p)/((3-p)*L1) := by
  have hi : IntegrableOn (fun v : ℝ=>v^(2-p)/L1) (Ioc (0:ℝ) V) :=
    (pow_integrable (show 0≤2-p by linarith)).div_const _
  have hrp : Measurable (fun v : ℝ=>v^(-p)) :=
    measurable_of_continuousOn_compl_singleton 0 (fun v hv=>
      (continuousAt_rpow_const v (-p) (Or.inl (by simpa using hv))).continuousWithinAt)
  have hmeas : Measurable (fun v : ℝ=>v^(-p)*rho v) :=
    hrp.mul (A18.bm.div_const _)
  have hm : ∀ v ∈ Ioc (0:ℝ) V, v^(-p)*rho v≤v^(2-p)/L1 := by
    intro v hv
    have hvp : 0<v := hv.1
    calc
      _ ≤ v^(-p)*(v^2/L1) := mul_le_mul_of_nonneg_left (rho_le_sq v) (by positivity)
      _ = _ := by rw [←mul_div_assoc,←rpow_natCast,←rpow_add hvp]; congr 2 <;> ring
  have hj : IntegrableOn (fun v : ℝ=>v^(-p)*rho v) (Ioc (0:ℝ) V) := by
    refine Integrable.mono' hi hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg hv.1.le _) (rho_nonneg v))]
    exact hm v hv
  calc
    _ ≤ ∫ v in Ioc (0:ℝ) V,v^(2-p)/L1 := integral_mono_ae hj hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv; exact hm v hv)
    _ = _ := by rw [integral_div,pow_integral hV (by linarith)]
                rw [div_div]
                congr 2 <;> ring

def correction (p v : ℝ) : ℝ :=
  (Ioc (0:ℝ) 1).indicator (fun v => (v^(-p)-1)*rho v) v

lemma rpow_meas (p : ℝ) : Measurable (fun v : ℝ=>v^p) :=
  measurable_of_continuousOn_compl_singleton 0 (fun v hv=>
    (continuousAt_rpow_const v p (Or.inl (by simpa using hv))).continuousWithinAt)

lemma correction_nonneg {p v : ℝ} (hp : 0≤p) (hv : v∈Ioc (0:ℝ) 1) :
    0≤(v^(-p)-1)*rho v := by
  have hh : 1≤v^(-p) := one_le_rpow_of_pos_of_le_one_of_nonpos hv.1 hv.2 (by linarith)
  exact mul_nonneg (sub_nonneg.mpr hh) (rho_nonneg v)

lemma correction_le {p v : ℝ} (hp : 0≤p) (hv : v∈Ioc (0:ℝ) 1) :
    (v^(-p)-1)*rho v≤(v^(2-p)-v^2)/L1 := by
  have hvp : 0<v := hv.1
  have hh : 1≤v^(-p) := one_le_rpow_of_pos_of_le_one_of_nonpos hv.1 hv.2 (by linarith)
  calc
    _ ≤ (v^(-p)-1)*(v^2/L1) := mul_le_mul_of_nonneg_left (rho_le_sq v) (sub_nonneg.mpr hh)
    _ = _ := by
      rw [←mul_div_assoc,sub_mul,one_mul,←rpow_natCast,←rpow_add hvp]
      congr 2 <;> ring

lemma correction_integrableOn {p : ℝ} (hp0 : 0≤p) (hp : p≤2) :
    IntegrableOn (fun v : ℝ=>(v^(-p)-1)*rho v) (Ioc (0:ℝ) 1) := by
  have hi : IntegrableOn (fun v : ℝ=>(v^(2-p)-v^2)/L1) (Ioc (0:ℝ) 1) := by
    have h1 : IntegrableOn (fun v : ℝ=>v^(2-p)) (Ioc (0:ℝ) 1) := pow_integrable (by linarith)
    have h2 : IntegrableOn (fun v : ℝ=>v^2) (Ioc (0:ℝ) 1) :=
      (continuous_id.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    simpa only [Pi.sub_apply,IntegrableOn] using (h1.sub h2).div_const L1
  have hm : Measurable (fun v : ℝ=>(v^(-p)-1)*rho v) := ((rpow_meas (-p)).sub (by fun_prop : Measurable (fun _ : ℝ => (1:ℝ)))).mul (A18.bm.div_const L1)
  refine Integrable.mono' hi hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [Real.norm_eq_abs,abs_of_nonneg (correction_nonneg hp0 hv)]
  exact correction_le hp0 hv

lemma correction_integrable {p : ℝ} (hp0 : 0≤p) (hp : p≤2) :
    Integrable (correction p) := by
  unfold correction
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact correction_integrableOn hp0 hp

lemma correction_mass {p : ℝ} (hp0 : 0≤p) (hp : p≤2) :
    (∫ v in Ioi (0:ℝ),correction p v)≤(1/(3-p)-1/3)/L1 := by
  have he : (∫ v in Ioi (0:ℝ),correction p v)=∫ v in Ioc (0:ℝ) 1,(v^(-p)-1)*rho v := by
    unfold correction
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (fun _ hv=>hv.1)]
  rw [he]
  have hi := correction_integrableOn hp0 hp
  have h1 : IntegrableOn (fun v : ℝ=>v^(2-p)) (Ioc (0:ℝ) 1) := pow_integrable (by linarith)
  have h2 : IntegrableOn (fun v : ℝ=>v^2) (Ioc (0:ℝ) 1) := by
    exact continuous_id.pow 2 |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    _ ≤ ∫ v in Ioc (0:ℝ) 1,(v^(2-p)-v^2)/L1 := integral_mono_ae hi ((h1.sub h2).div_const _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv; exact correction_le hp0 hv)
    _ = _ := by
      rw [integral_div,integral_sub h1 h2,pow_integral (by norm_num) (by linarith),
        show (fun v : ℝ=>v^2)=(fun v=>v^(2:ℝ)) by funext v; norm_cast, pow_integral (by norm_num) (by norm_num)]
      simp
      ring_nf

lemma minpow_rho_eq (p : ℝ) {v : ℝ} (hv : 0<v) :
    (min 1 v)^(-p)*rho v=rho v+correction p v := by
  unfold correction
  by_cases hh : v≤1
  · rw [min_eq_right hh,indicator_of_mem (show v∈Ioc (0:ℝ) 1 from ⟨hv,hh⟩)]
    ring
  · rw [min_eq_left (le_of_not_ge hh),one_rpow,indicator_of_notMem (show v∉Ioc (0:ℝ) 1 from fun h=>hh h.2)]
    ring

theorem min_moment_integrable {p : ℝ} (hp0 : 0≤p) (hp : p≤2) :
    IntegrableOn (fun v : ℝ=>(min 1 v)^(-p)*rho v) (Ioi 0) := by
  apply IntegrableOn.congr_fun ((rho_integrable.add (correction_integrable hp0 hp)).integrableOn)
    (fun v hv=> (minpow_rho_eq p hv).symm) measurableSet_Ioi

theorem min_moment {p : ℝ} (hp0 : 0≤p) (hp : p≤2) :
    (∫ v in Ioi (0:ℝ),(min 1 v)^(-p)*rho v)≤1+(1/(3-p)-1/3)/L1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun v hv=>minpow_rho_eq p hv),
    integral_add rho_integrable.integrableOn (correction_integrable hp0 hp).integrableOn,rho_mass]
  linarith [correction_mass hp0 hp]

theorem min_moment_half :
    (∫ v in Ioi (0:ℝ),(min 1 v)^(-(1/2:ℝ))*rho v)≤1.054 := by
  refine (min_moment (by norm_num) (by norm_num)).trans ?_
  norm_num
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1/15) (by norm_num : (0:ℝ)<1.253314) L1_lower_exact
  linarith

theorem min_moment_one :
    (∫ v in Ioi (0:ℝ),(min 1 v)^(-1:ℝ)*rho v)≤1.134 := by
  refine (min_moment (by norm_num) (by norm_num)).trans ?_
  norm_num
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1/6) (by norm_num : (0:ℝ)<1.253314) L1_lower_exact
  linarith

#print axioms rho_mass
#print axioms small_moment
#print axioms min_moment_half
#print axioms min_moment_one
end Kourovka.Analytic.Tool2
