import JProof.Eta
open Set MeasureTheory Real
noncomputable section
namespace Cert
structure Nice (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ t, 0 ≤ f t
  zero : ∀ t, t ≤ 0 → f t = 0

theorem bn : Nice b := by
  refine ⟨?_, bpos, fun t ht => ite_eq_right (not_lt.mpr ht)⟩
  have eq : b = fun t => (max t 0)^2 * exp (-(t^2)/2) := by
    funext t
    rcases le_total 0 t with h|h
    · rw [beq h,max_eq_left h]
    simp [b,not_lt.mpr h,max_eq_right h]
  rw [eq]
  fun_prop

def clip (u : ℝ) := max (1/4) u
theorem cp (u : ℝ) : 0 < clip u := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
def mass (u : ℝ) := eta2 u / clip u
theorem mc : Continuous mass :=
  etaCont.div (continuous_const.max continuous_id) fun u => (cp u).ne'
theorem mp (u : ℝ) : 0 ≤ mass u := div_nonneg (etaPos u) (cp u).le
def integrand (x u : ℝ) := b (x/clip u) * mass u
theorem ic : Continuous (Function.uncurry integrand) :=
  (bn.cont.comp (continuous_fst.div (continuous_const.max continuous_snd)
    (fun x => (cp x.2).ne'))).mul (mc.comp continuous_snd)
theorem icx (x : ℝ) : Continuous (integrand x) :=
  ic.comp (continuous_const.prodMk continuous_id)
theorem se (x : ℝ) : s x = ∫ u in (1/4:ℝ)..1, integrand x u := by
  have eq : (fun u => b (x/u)*eta2 u/u) = (Icc (1/4:ℝ) 1).indicator (integrand x) := by
    funext u
    by_cases h : u ∈ Icc (1/4:ℝ) 1
    · rw [indicator_of_mem h]
      unfold integrand mass clip
      rw [max_eq_right h.1, mul_div_assoc]
    rw [indicator_of_notMem h, etaZero h]
    ring
  unfold s mellin
  rw [eq,setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ) ≤ 1)]
  exact fun t ht => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) ht.1

theorem sn : Nice s := by
  rw [show s = _ from funext se]
  refine ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ic _ _,?_,?_⟩
  · intro t
    exact intervalIntegral.integral_nonneg (by norm_num)
      fun u _ => mul_nonneg (bpos _) (mp u)
  intro t ht
  simp [integrand,fun u => bn.zero (t/clip u) (div_nonpos_of_nonpos_of_nonneg ht (cp u).le)]

theorem Nice.dens {f : ℝ → ℝ} (hf : Nice f) {w : ℝ} (hw : 0 < w) : Nice (density f w) := by
  refine ⟨(hf.cont.comp (continuous_id.div_const w)).div_const _,
    fun x => div_nonneg (hf.pos _) (mul_pos hw Lpos).le, ?_⟩
  intro x hx
  rw [density,hf.zero _ (div_nonpos_of_nonpos_of_nonneg hx hw.le),zero_div]

variable {f g : ℝ → ℝ}
theorem Nice.prodCont (hf : Nice f) (hg : Nice g) :
    Continuous (Function.uncurry fun x t => f t * g (x-t)) :=
  (hf.cont.comp continuous_snd).mul (hg.cont.comp (continuous_fst.sub continuous_snd))

theorem outside (hf : Nice f) (hg : Nice g) (x t : ℝ) (ht : t ∉ Icc 0 (max x 0)) :
    f t * g (x-t) = 0 := by
  by_cases h : t ≤ 0
  · rw [hf.zero _ h,zero_mul]
  rw [hg.zero _ (by
    have e := not_le.mp (fun k => ht ⟨le_of_not_ge h,k⟩)
    linarith [le_max_left x 0]),mul_zero]

theorem Nice.integrable (hf : Nice f) (hg : Nice g) (x : ℝ) :
    Integrable (fun t => f t * g (x-t)) := by
  have hc : Continuous (fun t => f t * g (x-t)) :=
    (hf.prodCont hg).comp (continuous_const.prodMk continuous_id)
  have h := (integrable_indicator_iff (measurableSet_Icc (a:=(0:ℝ)) (b:=max x 0))).mpr (hc.continuousOn.integrableOn_Icc (μ:=volume))
  rwa [indicator_eq_self.mpr (fun t ht => by
    by_contra h
    exact ht (outside hf hg x t h))] at h

theorem Nice.convN (hf : Nice f) (hg : Nice g) : Nice (conv f g) := by
  constructor
  · have eq : conv f g = fun x => ∫ t in (0:ℝ)..max x 0, f t * g (x-t) := by
      funext x
      rw [intervalIntegral.integral_of_le (le_max_right _ _),← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero (outside hf hg x)]
      rfl
    rw [eq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (hf.prodCont hg) (continuous_id.max continuous_const)
  · exact fun x => integral_nonneg fun t => mul_nonneg (hf.pos _) (hg.pos _)
  intro x hx
  have eq (t : ℝ) : f t * g (x-t) = 0 := by
    rcases le_total t 0 with ht|ht
    · rw [hf.zero _ ht,zero_mul]
    rw [hg.zero _ (by linarith),mul_zero]
  simp [conv,eq]
#print axioms Nice.convN
#print axioms Nice.integrable
#print axioms sn
end Cert
