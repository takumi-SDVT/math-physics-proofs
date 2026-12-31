import InfiniteAdditive
import InfiniteMoments

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MinorEnvelope ReducedDenominator Kourovka.Analytic
set_option maxHeartbeats 900000

def largePoint (r v : ℝ) : ℝ :=
    (maxAInf r/√r)*(min 1 v)^(-(1/2):ℝ) +
      (maxBInf r/r)*(min 1 v)^(-1:ℝ)+Hinf/max r Rinf0
def smallPoint (r v : ℝ) : ℝ :=
    (A r/√r)*v^(-(1/2):ℝ)+(B r/r)*v^(-1:ℝ)+
      (CsmallA/r)*v^(-(1/6):ℝ)+(CsmallB/r)*v^(-(1/3):ℝ)

def tinyV (r : ℝ) : ℝ := 300/r
def tinyX (X : ℝ) : ℝ := x0/X
def infPointEnvelope (X r v : ℝ) : ℝ :=
    largePoint r v+(Ioc (0:ℝ) Vinf).indicator (smallPoint r) v+
      (Ioc (0:ℝ) (tinyV r)).indicator (fun _=>G31.TRIV) v+
      (Ioc (0:ℝ) (tinyX X)).indicator (fun _=>G31.TRIV) v

lemma largePoint_nonneg {r v : ℝ} (hr : 300000≤r) (hv : 0<v) :
    0≤largePoint r v := by
  unfold largePoint
  have hp : 0<r := by linarith
  have ha := maxAInf_nonneg hr
  have hb := maxBInf_nonneg hr
  have hc := Hinf_nonneg
  have hR := Rinf0_pos
  positivity
lemma smallPoint_nonneg {r v : ℝ} (hr : 300000≤r) (hv : 0<v) :
    0≤smallPoint r v := by
  unfold smallPoint
  have hp : 0<r := by linarith
  have ha := ((minorEnvelopeCalculus.1 r (by linarith)).2.2.1).le
  have hb := ((minorEnvelopeCalculus.1 r (by linarith)).2.2.2).le
  have hc := CsmallA_nonneg
  have hd := CsmallB_nonneg
  positivity
lemma triv_nonneg : 0≤G31.TRIV := by
  unfold G31.TRIV
  have h := log_pos (show (1:ℝ)<2 by norm_num)
  positivity

lemma largePoint_eq (r v : ℝ) (hr : 0<r) (hv : 0<v) :
    largePoint r v =
      maxAInf r/√(min 1 v*r)+maxBInf r/(min 1 v*r)+Hinf/max r Rinf0 := by
  have hm : 0<min 1 v := lt_min (by norm_num) hv
  unfold largePoint
  rw [sqrt_mul hm.le,show (-(1/2):ℝ)=-(1/2:ℝ) by ring,rpow_neg hm.le,←sqrt_eq_rpow,rpow_neg hm.le,rpow_one]
  ring

lemma smallPoint_main {r v : ℝ} (hr : 300000≤r) (hv : 0<v) (hv1 : v≤1)
    (hu : 300≤v*r) :
    A (v*r)/√(v*r)+B (v*r)/(v*r)≤(A r/√r)*v^(-(1/2):ℝ)+(B r/r)*v^(-1:ℝ) := by
  have hp : 0<r := by linarith
  have hur : v*r≤r := mul_le_of_le_one_left hp.le hv1
  have hA := minorEnvelopeCalculus.2.2.2.1 hu (by linarith : 300≤r) hur
  have hB := minorEnvelopeCalculus.2.2.2.2.1 hu (by linarith : 300≤r) hur
  have h1 := div_le_div_of_nonneg_right hA (sqrt_nonneg (v*r))
  have h2 := div_le_div_of_nonneg_right hB (mul_nonneg hv.le hp.le)
  rw [sqrt_mul hv.le] at h1 ⊢
  rw [rpow_neg hv.le,←sqrt_eq_rpow,rpow_neg hv.le,rpow_one]
  linarith only [h1,h2,show A r/(√v*√r)=(A r/√r)*(√v)⁻¹ by ring,
    show B r/(v*r)=(B r/r)*v⁻¹ by ring]

/-- Exact pointwise envelope for all v>0, for any r≤min(R1,rLevel)
and any actual shifted s-row outside Tool1. Tiny-v thresholds remain
separate indicators, so no spurious frozen approximant is used. -/
theorem actual_inf_point (ψ : PsiInput) (pp : PointwiseInput) (tz : TotientInput)
    {N α r v : ℝ} (hN : Ninf≤N) (hr : 300000≤r) (hr1 : r≤R1inf N)
    (hlev : r≤rLevel N α) (hv : 0<v) (i b : Fin 3)
    (hout : outsideTool1 (shiftedPhase α i b) (r12X N (sRow i))) :
    ‖A18.S 1 eta2Local (r12X N (sRow i)*v) (shiftedPhase α i b)‖ /
      (r12X N (sRow i)*v) ≤ infPointEnvelope (r12X N (sRow i)) r v := by
  let X := r12X N (sRow i)
  let θ := shiftedPhase α i b
  let x := X*v
  let F := ‖A18.S 1 eta2Local x θ‖/x
  let u := min 1 v*r
  have hNp := Ninf_pos.trans_le hN
  have hXmin := small_row_scale hNp i
  change cS*N≤X at hXmin
  have hXp : 0<X := (by unfold cS; positivity : 0<cS*N).trans_le hXmin
  have hxp : 0<x := mul_pos hXp hv
  have htriv : F≤G31.TRIV := eta2_trivial ψ hxp θ
  have hlarge := largePoint_nonneg hr hv
  have hsmall := smallPoint_nonneg hr hv
  have hsind : 0≤(Ioc (0:ℝ) Vinf).indicator (smallPoint r) v := by
    exact indicator_nonneg (fun z hz=>smallPoint_nonneg hr hz.1) _
  have hti1 : 0≤(Ioc (0:ℝ) (tinyV r)).indicator (fun _=>G31.TRIV) v := by
    apply indicator_nonneg; intro _ _; exact triv_nonneg
  have hti2 : 0≤(Ioc (0:ℝ) (tinyX X)).indicator (fun _=>G31.TRIV) v := by
    apply indicator_nonneg; intro _ _; exact triv_nonneg
  change F ≤ infPointEnvelope X r v
  unfold infPointEnvelope
  by_cases hbig : Vinf≤v
  · have hV : cMin*N≤x := by
      unfold x
      calc
        _ = Vinf*(cS*N) := by unfold cMin Vinf cS; ring
        _ ≤ v*X := mul_le_mul hbig hXmin (by unfold cS; positivity) hv.le
        _ = _ := by ring
    have hx : x0≤x := by
      have h := mul_le_mul_of_nonneg_left hN cMin_pos.le
      exact ((by norm_num [x0,cMin,Ninf] : x0≤cMin*Ninf).trans h).trans hV
    have hu : 300≤u := by
      unfold u
      have hh : Vinf≤min 1 v := le_min (by norm_num [Vinf]) hbig
      have hp := mul_le_mul hh hr (by norm_num : (0:ℝ)≤300000) (by positivity : 0≤min 1 v)
      norm_num [Vinf] at hp
      linarith
    have hur : u≤r := mul_le_of_le_one_left (by linarith) (min_le_left 1 v)
    obtain ⟨a,ha⟩ := exists_close θ hx
    have hut : u≤t θ x a :=
      (mul_le_mul_of_nonneg_left hlev (by positivity)).trans (rLevel_scaled_lower hNp hv.le i b a hout)
    by_cases hq : (a.den:ℝ)≤x^(1/3:ℝ)/6
    · have hh := actual_capped_at_lower pp tz hN hx (by unfold cMin at hV; convert hV using 1 <;> ring) hr hr1 hu hur ha hq hut
      have had := large_additive hN hV hr hr1
      have hhigh : 0≤pointHigh x := by
        unfold pointHigh
        have hlog : 0≤log x := log_nonneg (by unfold x0 at hx; linarith)
        positivity
      have hh' : F≤largePoint r v := by rw [largePoint_eq r v (by linarith) hv]; linarith
      linarith
    · have hh := actual_pointwise_high pp hx ha (lt_of_not_ge hq)
      have had := large_additive hN hV hr hr1
      have hmain : 0≤maxAInf r/√u+maxBInf r/u := by
        have ha := maxAInf_nonneg hr
        have hb := maxBInf_nonneg hr
        have hp : 0<u := by linarith
        positivity
      have hn : 0≤3.8*x^(-(1/6):ℝ) := by positivity
      have hh' : F≤largePoint r v := by rw [largePoint_eq r v (by linarith) hv]; linarith
      linarith
  · have hvV : v≤Vinf := le_of_not_ge hbig
    have hv1 : v≤1 := hvV.trans (by norm_num [Vinf])
    by_cases hTinyV : v≤tinyV r
    · rw [indicator_of_mem (show v∈Ioc (0:ℝ) (tinyV r) from ⟨hv,hTinyV⟩)]
      linarith
    · by_cases hTinyX : v≤tinyX X
      · rw [indicator_of_mem (show v∈Ioc (0:ℝ) (tinyX X) from ⟨hv,hTinyX⟩)]
        linarith
      · have hx : x0≤x := by
          have hh := (div_lt_iff₀ hXp).mp (lt_of_not_ge hTinyX)
          exact hh.le.trans_eq (by ring)
        have hu : 300≤v*r := by
          have hh := (div_lt_iff₀ (by linarith : 0<r)).mp (lt_of_not_ge hTinyV)
          exact hh.le
        obtain ⟨a,ha⟩ := exists_close θ hx
        have hut : v*r≤t θ x a := by
          have hh := (mul_le_mul_of_nonneg_left hlev (by positivity : 0≤min 1 v)).trans
            (rLevel_scaled_lower hNp hv.le i b a hout)
          rwa [min_eq_right hv1] at hh
        have had := small_additive hN hXmin hv hvV hx hr hr1
        have hsbound : F≤smallPoint r v := by
          unfold smallPoint
          by_cases hq : (a.den:ℝ)≤x^(1/3:ℝ)/6
          · have hh := actual_uncapped_at_lower pp tz hx ha hq hu hut
            have hm := smallPoint_main hr hv hv1 hu
            have hhigh : 0≤pointHigh x := by
              unfold pointHigh
              have hlog : 0≤log x := log_nonneg (by unfold x0 at hx; linarith)
              positivity
            linarith
          · have hh := actual_pointwise_high pp hx ha (lt_of_not_ge hq)
            have hm : 0≤A r/√r*v^(-(1/2):ℝ)+B r/r*v^(-1:ℝ) := by
              have ha := ((minorEnvelopeCalculus.1 r (by linarith)).2.2.1).le
              have hb := ((minorEnvelopeCalculus.1 r (by linarith)).2.2.2).le
              have hp : 0<r := by linarith
              positivity
            have hn : 0≤3.8*x^(-(1/6):ℝ) := by positivity
            linarith
        rw [indicator_of_mem (show v∈Ioc (0:ℝ) Vinf from ⟨hv,hvV⟩)]
        linarith

#print axioms actual_inf_point
end Kourovka.Analytic.Tool2
