import InfiniteEnvelopePoint

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MeasureTheory MinorEnvelope ReducedDenominator Kourovka.Analytic
set_option maxHeartbeats 1000000

lemma small_moment_integrable {p V : ℝ} (hp0 : 0≤p) (hp : p≤2) :
    IntegrableOn (fun v : ℝ=>v^(-p)*rho v) (Ioc (0:ℝ) V) := by
  have hi : IntegrableOn (fun v : ℝ=>v^(2-p)/L1) (Ioc (0:ℝ) V) :=
    (pow_integrable (show 0≤2-p by linarith)).div_const _
  have hmeas : Measurable (fun v : ℝ=>v^(-p)*rho v) := (rpow_meas (-p)).mul (A18.bm.div_const _)
  refine Integrable.mono' hi hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hvp : 0<v := hv.1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg hv.1.le _) (rho_nonneg v))]
  calc
    _ ≤ v^(-p)*(v^2/L1) := mul_le_mul_of_nonneg_left (rho_le_sq v) (by positivity)
    _ = _ := by rw [←mul_div_assoc,←rpow_natCast,←rpow_add hvp]; congr 2 <;> ring

lemma rational_moment {p V : ℝ} (hp0 : 0≤p) (hp : p≤2) (hV : 0≤V) :
    (∫ v in Ioc (0:ℝ) V,v^(-p)*rho v)≤V^(3-p)/((3-p)*L1inf) := by
  refine (small_moment hp0 hp hV).trans ?_
  apply div_le_div_of_nonneg_left (rpow_nonneg hV _) (mul_pos (by linarith) (by norm_num [L1inf]))
  exact mul_le_mul_of_nonneg_left L1_lower_exact (by linarith)

lemma large_point_weight_eq (r : ℝ) :
    (fun v : ℝ=>largePoint r v*rho v) =
      fun v => (maxAInf r/√r)*((min 1 v)^(-(1/2):ℝ)*rho v)+
        (maxBInf r/r)*((min 1 v)^(-1:ℝ)*rho v)+(Hinf/max r Rinf0)*rho v := by
  funext v; unfold largePoint; ring

lemma large_point_integrable (r : ℝ) :
    IntegrableOn (fun v=>largePoint r v*rho v) (Ioi 0) := by
  rw [large_point_weight_eq]
  have h1 : IntegrableOn (fun v : ℝ=>(maxAInf r/√r)*((min 1 v)^(-(1/2):ℝ)*rho v)) (Ioi 0) :=
    (min_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h2 : IntegrableOn (fun v : ℝ=>(maxBInf r/r)*((min 1 v)^(-1:ℝ)*rho v)) (Ioi 0) :=
    (min_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h3 : IntegrableOn (fun v : ℝ=>(Hinf/max r Rinf0)*rho v) (Ioi 0) := rho_integrable.integrableOn.const_mul _
  exact (h1.add h2).add h3

lemma large_point_integral {r : ℝ} (hr : 300000≤r) :
    (∫ v in Ioi (0:ℝ),largePoint r v*rho v)≤
      1.054*(maxAInf r/√r)+1.134*(maxBInf r/r)+Hinf/max r Rinf0 := by
  have hp : 0<r := by linarith
  have hA : 0≤maxAInf r/√r := div_nonneg (maxAInf_nonneg hr) (sqrt_nonneg _)
  have hB : 0≤maxBInf r/r := div_nonneg (maxBInf_nonneg hr) hp.le
  rw [large_point_weight_eq]
  have h1 : IntegrableOn (fun v : ℝ=>(maxAInf r/√r)*((min 1 v)^(-(1/2):ℝ)*rho v)) (Ioi 0) :=
    (min_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h2 : IntegrableOn (fun v : ℝ=>(maxBInf r/r)*((min 1 v)^(-1:ℝ)*rho v)) (Ioi 0) :=
    (min_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h3 : IntegrableOn (fun v : ℝ=>(Hinf/max r Rinf0)*rho v) (Ioi 0) := rho_integrable.integrableOn.const_mul _
  have hsum := integral_add (h1.add h2) h3
  simp only [Pi.add_apply] at hsum
  rw [hsum,integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul,rho_mass]
  linarith only [mul_le_mul_of_nonneg_left min_moment_half hA,mul_le_mul_of_nonneg_left min_moment_one hB]

lemma small_weight_eq (r : ℝ) :
    (fun v : ℝ=>smallPoint r v*rho v) =
      fun v => (A r/√r)*(v^(-(1/2):ℝ)*rho v)+(B r/r)*(v^(-1:ℝ)*rho v)+
        (CsmallA/r)*(v^(-(1/6):ℝ)*rho v)+(CsmallB/r)*(v^(-(1/3):ℝ)*rho v) := by
  funext v; unfold smallPoint; ring

lemma small_point_integrableOn (r : ℝ) :
    IntegrableOn (fun v=>smallPoint r v*rho v) (Ioc 0 Vinf) := by
  rw [small_weight_eq]
  have h1 : IntegrableOn (fun v : ℝ=>(A r/√r)*(v^(-(1/2):ℝ)*rho v)) (Ioc 0 Vinf) :=
    (small_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h2 : IntegrableOn (fun v : ℝ=>(B r/r)*(v^(-1:ℝ)*rho v)) (Ioc 0 Vinf) :=
    (small_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h3 : IntegrableOn (fun v : ℝ=>(CsmallA/r)*(v^(-(1/6):ℝ)*rho v)) (Ioc 0 Vinf) :=
    (small_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h4 : IntegrableOn (fun v : ℝ=>(CsmallB/r)*(v^(-(1/3):ℝ)*rho v)) (Ioc 0 Vinf) :=
    (small_moment_integrable (by norm_num) (by norm_num)).const_mul _
  exact ((h1.add h2).add h3).add h4

lemma small_point_integral {r : ℝ} (hr : 300000≤r) :
    (∫ v in Ioc 0 Vinf,smallPoint r v*rho v)≤
      mhalfInf*(A r/√r)+moneInf*(B r/r)+smallHinf/r := by
  have hp : 0<r := by linarith
  have hA : 0≤A r/√r := div_nonneg ((minorEnvelopeCalculus.1 r (by linarith)).2.2.1).le (sqrt_nonneg _)
  have hB : 0≤B r/r := div_nonneg ((minorEnvelopeCalculus.1 r (by linarith)).2.2.2).le hp.le
  have hC : 0≤CsmallA/r := div_nonneg CsmallA_nonneg hp.le
  have hD : 0≤CsmallB/r := div_nonneg CsmallB_nonneg hp.le
  rw [small_weight_eq]
  have h1 : IntegrableOn (fun v : ℝ=>(A r/√r)*(v^(-(1/2):ℝ)*rho v)) (Ioc 0 Vinf) :=
    (small_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h2 : IntegrableOn (fun v : ℝ=>(B r/r)*(v^(-1:ℝ)*rho v)) (Ioc 0 Vinf) :=
    (small_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h3 : IntegrableOn (fun v : ℝ=>(CsmallA/r)*(v^(-(1/6):ℝ)*rho v)) (Ioc 0 Vinf) :=
    (small_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have h4 : IntegrableOn (fun v : ℝ=>(CsmallB/r)*(v^(-(1/3):ℝ)*rho v)) (Ioc 0 Vinf) :=
    (small_moment_integrable (by norm_num) (by norm_num)).const_mul _
  have hsum := integral_add ((h1.add h2).add h3) h4
  have hsum' := integral_add (h1.add h2) h3
  simp only [Pi.add_apply] at hsum hsum'
  rw [hsum,hsum',integral_add h1 h2]
  simp_rw [integral_const_mul]
  have hv : 0≤Vinf := by norm_num [Vinf]
  have hm1 := mul_le_mul_of_nonneg_left (rational_moment (p:=1/2) (by norm_num) (by norm_num) hv) hA
  have hm2 := mul_le_mul_of_nonneg_left (rational_moment (p:=1) (by norm_num) (by norm_num) hv) hB
  have hm3 := mul_le_mul_of_nonneg_left (rational_moment (p:=1/6) (by norm_num) (by norm_num) hv) hC
  have hm4 := mul_le_mul_of_nonneg_left (rational_moment (p:=1/3) (by norm_num) (by norm_num) hv) hD
  rw [show (3-1/2:ℝ)=2.5 by norm_num] at hm1
  rw [show (3-1:ℝ)=2 by norm_num,show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast] at hm2
  unfold mhalfInf moneInf smallHinf CsmallA CsmallB at *
  linarith only [hm1,hm2,hm3,hm4,show
    A r/√r*(Vinf^(2.5:ℝ)/(2.5*L1inf))+
    B r/r*(Vinf^2/(2*L1inf))+
    Rinf0*(0.276*log XinfS^(1.5:ℝ)+3.8)*XinfS^(-(1/6):ℝ)/r*(Vinf^(3-(1/6:ℝ))/((3-1/6)*L1inf))+
    Rinf0*1234*log XinfS*XinfS^(-(1/3):ℝ)/r*(Vinf^(3-(1/3:ℝ))/((3-1/3)*L1inf)) =
    Vinf^(2.5:ℝ)/(2.5*L1inf)*(A r/√r)+Vinf^2/(2*L1inf)*(B r/r)+
    Rinf0*((0.276*log XinfS^(1.5:ℝ)+3.8)*XinfS^(-(1/6):ℝ)*Vinf^(3-(1/6:ℝ))/((3-1/6)*L1inf)+
    1234*log XinfS*XinfS^(-(1/3):ℝ)*Vinf^(3-(1/3:ℝ))/((3-1/3)*L1inf))/r by ring]

#print axioms large_point_integral
#print axioms small_point_integral
lemma indicator_weight_eq (V : ℝ) (f : ℝ→ℝ) :
    (fun v => (Ioc (0:ℝ) V).indicator f v*rho v) =
      (Ioc (0:ℝ) V).indicator (fun v => f v*rho v) := by
  funext v
  by_cases hv : v∈Ioc (0:ℝ) V <;> simp [hv]

lemma indicator_weight_integrable {V : ℝ} {f : ℝ→ℝ}
    (hf : IntegrableOn (fun v=>f v*rho v) (Ioc 0 V)) :
    IntegrableOn (fun v=>(Ioc (0:ℝ) V).indicator f v*rho v) (Ioi 0) := by
  rw [indicator_weight_eq]
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hf).integrableOn

lemma indicator_weight_integral (V : ℝ) (f : ℝ→ℝ) :
    (∫ v in Ioi (0:ℝ),(Ioc (0:ℝ) V).indicator f v*rho v) =
      ∫ v in Ioc (0:ℝ) V,f v*rho v := by
  rw [indicator_weight_eq,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr]
  exact fun v hv=>hv.1

lemma tiny_weight_integral {V : ℝ} (hV : 0≤V) :
    (∫ v in Ioi (0:ℝ),(Ioc (0:ℝ) V).indicator (fun _=>G31.TRIV) v*rho v)≤
      G31.TRIV*(V^3/(3*L1inf)) := by
  rw [indicator_weight_integral,integral_const_mul]
  have hm := rational_moment (p:=0) (by norm_num) (by norm_num) hV
  norm_num [Real.rpow_zero] at hm
  norm_num at hm
  exact mul_le_mul_of_nonneg_left hm triv_nonneg

lemma tiny_sum_integral {N X r : ℝ} (hN : Ninf≤N) (hX : cS*N≤X)
    (hr : 300000≤r) (hr1 : r≤R1inf N) :
    (∫ v in Ioi (0:ℝ),(Ioc (0:ℝ) (tinyV r)).indicator (fun _=>G31.TRIV) v*rho v)+
      (∫ v in Ioi (0:ℝ),(Ioc (0:ℝ) (tinyX X)).indicator (fun _=>G31.TRIV) v*rho v)
        ≤smallCubInf/r^3 := by
  have hXp : 0<X := (by unfold cS; have := Ninf_pos.trans_le hN; positivity : 0<cS*N).trans_le hX
  have hrp : 0<r := by linarith
  have hx0 : 0≤x0 := by norm_num [x0]
  have hv : 0≤tinyV r := by unfold tinyV; positivity
  have hx : 0≤tinyX X := div_nonneg hx0 hXp.le
  have hxl : tinyX X≤(x0*Rinf0/XinfS)/r := by
    have h := mul_le_mul_of_nonneg_left (reciprocal_X_bound hN hX hr hr1) hx0
    convert h using 1 <;> (try unfold tinyX) <;> ring
  have hpow := pow_le_pow_left₀ hx hxl 3
  have hmul := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hpow (by norm_num [L1inf] : 0≤3*L1inf)) triv_nonneg
  have h1 := tiny_weight_integral hv
  have h2 := tiny_weight_integral hx
  unfold tinyV at *
  unfold smallCubInf
  calc
    _ ≤ G31.TRIV*((300/r)^3/(3*L1inf))+G31.TRIV*(((x0*Rinf0/XinfS)/r)^3/(3*L1inf)) := by linarith only [h1,h2,hmul]
    _ = _ := by unfold G31.TRIV; norm_num; ring

#print axioms tiny_sum_integral
end Kourovka.Analytic.Tool2
