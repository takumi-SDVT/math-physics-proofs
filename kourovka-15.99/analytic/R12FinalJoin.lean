import MajorMainGlue
import Kourovka.Analytic.R12BadAdapter

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory ReducedDenominator
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

lemma majorMain_to_full (N : ℕ) (hN : 0<N) :
    ‖majorMain N-singularFull N*Jfull‖/mainLower < 6e-7+1e-12 := by
  rw [majorMain_factor N hN]
  have he : singularCut N*Jcut-singularFull N*Jfull =
      (singularCut N-singularFull N)*Jcut+singularFull N*(Jcut-Jfull) := by ring
  rw [he]
  have h := norm_add_le ((singularCut N-singularFull N)*Jcut) (singularFull N*(Jcut-Jfull))
  rw [norm_mul,norm_mul] at h
  have h1 : ‖(singularCut N-singularFull N)*Jcut+singularFull N*(Jcut-Jfull)‖≤
      ‖singularCut N-singularFull N‖*4+5.3e-14 := h.trans (add_le_add
        (mul_le_mul_of_nonneg_left Jcut_le_four (norm_nonneg _))
        (by
          have hh := mul_le_mul (singularFull_le_one N) Jcut_tail.le (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
          simpa using hh))
  have h2 := div_le_div_of_nonneg_right h1 mainLower_pos.le
  rw [add_div] at h2
  have h3 := singular_cut_tail N
  have h4 : (5.3e-14:ℝ)/mainLower<1e-12 := by norm_num [mainLower]
  linarith only [h2,h3,h4]

lemma full_main_gt {N : ℕ} (hmod : (N:ℤ) ≡ 1499 [ZMOD 12]) :
    mainLower < (singularFull N*Jfull).re := by
  have hs := actual_singular_series_lower (N:ℤ) hmod
  have hJ : Jfull = (Cert.J:ℂ) := J_inversion.symm
  have hj : 1.54<Cert.J := by
    have h := actual_J_lower
    change (1.54:ℝ)<Jfull.re at h
    rw [hJ,Complex.ofReal_re] at h
    exact h
  unfold singularFull
  rw [hs.1,hJ,←Complex.ofReal_mul,Complex.ofReal_re]
  unfold mainLower
  have hS : (0.09264:ℝ)<LocalDensityBridge.actualSpecialFactor (N:ℤ) * ∏' p : SingularProduct.GoodPrime, LocalDensityBridge.actualGoodFactor (N:ℤ) p := by convert hs.2 using 1 <;> norm_num
  exact mul_lt_mul hS hj.le (by norm_num) (by linarith)

theorem actual_major_lower (major : A17.R12Major) {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ))
    (hmod : (N:ℤ) ≡ 1499 [ZMOD 12]) :
    0.9939*mainLower < (N:ℝ)*(∫ α in Kourovka.Analytic.major N,r12Circle N α).re := by
  have hn : 0<N := by
    have hh : (0:ℝ)<N := by linarith [show 0<MajorRaw.Nmin by norm_num [MajorRaw.Nmin]]
    exact_mod_cast hh
  let V := (N:ℂ)*(∫ α in Kourovka.Analytic.major N,r12Circle N α)
  let M := singularFull N*Jfull
  have h1 : ‖V-majorMain N‖/mainLower < 0.006072 :=
    (div_le_div_of_nonneg_right (actual_major_error major hN) mainLower_pos.le).trans_lt majorProductErr_norm
  have h2 := majorMain_to_full N hn
  have h3 := full_main_gt hmod
  have hp : ‖V-M‖/mainLower<0.006072+6e-7+1e-12 := by
    rw [show V-M=(V-majorMain N)+(majorMain N-M) by ring]
    have h := div_le_div_of_nonneg_right (norm_add_le (V-majorMain N) (majorMain N-M)) mainLower_pos.le
    rw [add_div] at h
    have hh := add_lt_add h1 h2
    linarith only [h,hh]
  have h4 := (div_lt_iff₀ mainLower_pos).mp hp
  have hr := Complex.re_le_norm (M-V)
  rw [show M-V=-(V-M) by ring,norm_neg,Complex.neg_re,Complex.sub_re] at hr
  have hv : V.re = (N:ℝ)*(∫ α in Kourovka.Analytic.major N,r12Circle N α).re := by simp [V,Complex.mul_re]
  rw [←hv]
  change mainLower < M.re at h3
  change ‖V-M‖ < _ at h4
  linarith only [hr,h4,h3,show (0.006072+6e-7+1e-12:ℝ)*mainLower<0.0061*mainLower by
    exact mul_lt_mul_of_pos_right (by norm_num) mainLower_pos]

lemma r12N_modEq (k : ℕ) : (r12N k:ℤ) ≡ 1499 [ZMOD 12] := by
  unfold r12N
  rw [Int.modEq_iff_dvd]
  push_cast
  use -((k-9410:ℕ):ℤ)
  ring

/-- The remaining analytic obligation can be the actual minor ratio <0.976
uniformly. Finite and infinite range estimates separately give this. -/
theorem analytic_of_minor (major : A17.R12Major) (hnp : A22.NonprimeCumulative)
    (hminor : ∀ k : ℕ, 2*10^24≤k →
      (r12N k:ℝ)*‖∫ α in minor (r12N k),r12Circle (r12N k) α‖/mainLower < 0.976) :
    Kourovka1599.AnalyticStatement := by
  apply analytic_of_circle_gt_bad
  intro k hk
  let N := r12N k
  have hN := r12N_ge_min hk
  have hn : (0:ℝ)<N := by linarith [show 0<MajorRaw.Nmin by norm_num [MajorRaw.Nmin]]
  have hN' : (10^14:ℝ)≤N := (by norm_num [MajorRaw.Nmin] : (10^14:ℝ)≤MajorRaw.Nmin).trans hN
  have hmaj := actual_major_lower major hN (r12N_modEq k)
  have hmin := (div_lt_iff₀ mainLower_pos).mp (hminor k hk)
  have hm := (neg_le_abs ((∫ α in minor N,r12Circle N α).re)).trans (Complex.abs_re_le_norm _)
  have hminor' := mul_le_mul_of_nonneg_left hm hn.le
  have hbad := actual_bad_count_upper (N:=N) (show A22.Nmin≤r12N k by
    unfold A22.Nmin r12N
    omega) major hnp
  change (N:ℝ)/mainLower*r12BadCount N<0.00004 at hbad
  have hbad' : (N:ℝ)*r12BadCount N<0.00004*mainLower := by
    -- exact rearrangement of normalized count
    have he : (N:ℝ)/mainLower*r12BadCount N=((N:ℝ)*r12BadCount N)/mainLower := by ring
    rw [he] at hbad
    exact (div_lt_iff₀ mainLower_pos).mp hbad
  have hsplit := circle_integral_split hN' (r12Circle N) (r12Circle_periodic N)
    ((r12Circle_cont hN).integrableOn_Icc)
  rw [integral_Icc_eq_integral_Ioc] at hsplit
  rw [hsplit,Complex.add_re]
  apply lt_of_mul_lt_mul_left _ hn.le
  rw [mul_add]
  linarith only [hmaj,hmin,hminor',hbad',show (0.00004:ℝ)*mainLower < (0.9939-0.976)*mainLower by
    exact mul_lt_mul_of_pos_right (by norm_num) mainLower_pos]

#print axioms actual_major_lower
#print axioms analytic_of_minor
end Kourovka.Analytic
