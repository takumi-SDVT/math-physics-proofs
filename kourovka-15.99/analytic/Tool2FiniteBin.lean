import Tool2BinGeometry
import G39.PrimorialRatio
import Mathlib.Data.Finset.Fold

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set
set_option maxHeartbeats 1000000

/-- Only the finite scalar maximum over t remains to be provided by G40:
for a point in the interval, either the left endpoint or a primorial jump
between the endpoints dominates the pointBound (also when log x is larger). -/
def PointWindowInput : Prop :=
  ∀ L L' lo hi t : ℝ, L≤L' → 2999≤lo → lo≤t → t≤hi →
    G31.pointBound L' t≤G31.pointBound L lo ∨
      ∃ m : Fin 18, lo≤2*(G31.P m:ℝ) ∧ 2*(G31.P m:ℝ)≤hi ∧
        G31.pointBound L' t≤G31.pointBound L (2*(G31.P m:ℝ))

lemma smallQ_mono {x y : ℝ} (hx : 0<x) (hxy : x≤y) :
    G31.smallQ y≤G31.smallQ x := by
  unfold G31.smallQ
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx hxy (by norm_num)) (by norm_num)

lemma low_actual_le_cert (pp : PointwiseInput) {θ x : ℝ}
    (hx : x0≤x) (hxmax : x≤2e35) {r : ℚ} (hr : close θ x r)
    (hq : (r.den:ℝ)≤x^(1/3:ℝ)/6) :
    ‖A18.S 1 eta2Local x θ‖/x≤G31.pointBound (log x) (t θ x r)+G31.smallQ x := by
  have hxp : 0<x := by unfold x0 at hx; linarith
  have ht : 2*(r.den:ℝ)≤t θ x r := le_max_left _ _
  have hq1 : (1:ℝ)≤r.den := by exact_mod_cast r.den_pos
  have ht2 : 2≤t θ x r := by linarith
  have hmax := small_t_bound hx hr hq
  have hz := G39.primorial_ratio_le_z r.den (t θ x r) r.den_pos ht
    (t_primorial_upper hxp.le hxmax hmax)
  have hh := pointLow_z_mono hxp ht2 hmax hz
  rw [finite_point_eq hxp (by linarith) hmax] at hh
  exact (actual_pointwise_low pp hx hr hq).trans hh

lemma finite_point_high_le {x lx : ℝ} (hxl : lx≤x) (hlx : x0≤lx) :
    pointHigh x≤G31.hLargeQ lx := by
  have hx : 0<lx := by unfold x0 at hlx; linarith
  rw [←pointHigh_eq hx]
  exact pointHigh_mono hx (x0_log40 hlx) hxl

lemma binX_bounds {XL X XH v : ℝ} (hXL : 0≤XL) (hXXL : XL≤X) (hX : X≤XH)
    (j : Fin 1000) (hv : v∈Ioc (G31.vA j) (G31.vB j)) :
    XL*G31.vA j≤X*v ∧ X*v≤XH*G31.vB j := by
  have hv0 := (vA_nonneg j).trans hv.1.le
  have hXH : 0≤XH := hXL.trans (hXXL.trans hX)
  exact ⟨mul_le_mul hXXL hv.1.le (vA_nonneg j) (hXL.trans hXXL),
    mul_le_mul hX hv.2 hv0 hXH⟩

/-- Exact per-bin estimate for the one branch selected uniformly across v.
G39 is consumed, not a hypothesis; G40's point maximum is explicit. -/
theorem actual_finite_bin (ψ : PsiInput) (pp : PointwiseInput) (pw : PointWindowInput)
    {θ XL X XH : ℝ} (hXL : 7e20≤XL) (hXXL : XL≤X) (hX : X≤XH) (hXH : XH≤2e34)
    (i : Fin 3) (j : Fin 1000) {v : ℝ} (hv : v∈Ioc (G31.vA j) (G31.vB j))
    (hc : x0≤X*v → ∃ r : ℚ,close θ (X*v) r ∧ G31.tLower XL j i≤t θ (X*v) r) :
    ‖A18.S 1 eta2Local (X*v) θ‖/(X*v)≤G31.branchBinBound XL XH j i := by
  let a := G31.vA j
  let b := G31.vB j
  let lx := XL*a
  let ux := XH*b
  let x := X*v
  let tlo := G31.tLower XL j i
  let tmax := ux^(1/3:ℝ)/3
  let sm := G31.smallQ lx
  let hvq := G31.hLargeQ lx
  let F := ‖A18.S 1 eta2Local x θ‖/x
  have hXLp : 0<XL := by linarith
  have hXp : 0<X := hXLp.trans_le hXXL
  have hvp : 0<v := (vA_nonneg j).trans_lt hv.1
  have hxp : 0<x := mul_pos hXp hvp
  have hbounds := binX_bounds hXLp.le hXXL hX j hv
  have htriv : F≤G31.TRIV := eta2_trivial ψ hxp θ
  change F ≤ _
  unfold G31.branchBinBound
  change F ≤ if lx<G31.X0 ∨ a<1/100 then G31.TRIV else _
  split
  · exact htriv
  · rename_i hgood
    push Not at hgood
    have hlx : x0≤lx := by
      have he : G31.X0=x0 := by norm_num [G31.X0,x0]
      rw [←he]; exact hgood.1
    have hx : x0≤x := hlx.trans hbounds.1
    have hxmax : x≤2e35 := by
      have hvm : v≤10 := hv.2.trans (vB_le_ten j)
      have hXmax : X≤2e34 := hX.trans hXH
      have hh := mul_le_mul hXmax hvm hvp.le (by norm_num : (0:ℝ)≤2e34)
      norm_num at hh ⊢
      simpa only [x] using hh
    have htl : 2999≤tlo := (by norm_num : (2999:ℝ)≤3000).trans (tLower_ge hXL j hgood.2 i)
    have hlog := log_le_log (by unfold x0 at hlx; linarith : 0<lx) hbounds.1
    obtain ⟨r,hr,htr⟩ := hc hx
    apply le_min _ htriv
    -- The numerical certificate checks the maximum of high-q and all
    -- low-q endpoint candidates.
    by_cases hq : (r.den:ℝ)≤x^(1/3:ℝ)/6
    · have hsmall := small_t_bound hx hr hq
      have htm : t θ x r≤tmax := hsmall.trans (div_le_div_of_nonneg_right
        (rpow_le_rpow hxp.le hbounds.2 (by norm_num)) (by norm_num))
      have hlomax : tlo≤tmax := htr.trans htm
      have hb : F≤G31.pointBound (log x) (t θ x r)+G31.smallQ x := low_actual_le_cert pp hx hxmax hr hq
      have hsm : G31.smallQ x≤sm := smallQ_mono (by unfold x0 at hlx; linarith) hbounds.1
      change F≤ if tlo≤tmax then Finset.univ.fold max
        (if tlo≤tmax then max hvq (G31.pointBound (log lx) tlo+sm) else hvq)
        (fun m : Fin 18=> if tlo≤2*(G31.P m:ℝ) ∧ 2*(G31.P m:ℝ)≤tmax then
          G31.pointBound (log lx) (2*(G31.P m:ℝ))+sm else
          if tlo≤tmax then max hvq (G31.pointBound (log lx) tlo+sm) else hvq)
        else (if tlo≤tmax then max hvq (G31.pointBound (log lx) tlo+sm) else hvq)
      simp only [hlomax,if_true]
      apply (Finset.le_fold_max F).mpr
      rcases pw (log lx) (log x) tlo tmax (t θ x r) hlog htl htr htm with h|⟨m,hm1,hm2,hm⟩
      · exact Or.inl ((hb.trans (add_le_add h hsm)).trans (le_max_right _ _))
      · exact Or.inr ⟨m,Finset.mem_univ _,by rw [if_pos ⟨hm1,hm2⟩]; exact hb.trans (add_le_add hm hsm)⟩
    · have hh : F≤hvq := (actual_pointwise_high pp hx hr (lt_of_not_ge hq)).trans (finite_point_high_le hbounds.1 hlx)
      change F≤ if tlo≤tmax then Finset.univ.fold max
        (if tlo≤tmax then max hvq (G31.pointBound (log lx) tlo+sm) else hvq)
        (fun m : Fin 18=> if tlo≤2*(G31.P m:ℝ) ∧ 2*(G31.P m:ℝ)≤tmax then
          G31.pointBound (log lx) (2*(G31.P m:ℝ))+sm else
          if tlo≤tmax then max hvq (G31.pointBound (log lx) tlo+sm) else hvq)
        else (if tlo≤tmax then max hvq (G31.pointBound (log lx) tlo+sm) else hvq)
      by_cases he : tlo≤tmax
      · simp only [he,if_true]
        exact (Finset.le_fold_max F).mpr (Or.inl (hh.trans (le_max_left _ _)))
      · simp only [he,if_false]
        simpa only [x] using hh

#print axioms low_actual_le_cert
#print axioms actual_finite_bin
end Kourovka.Analytic.Tool2
