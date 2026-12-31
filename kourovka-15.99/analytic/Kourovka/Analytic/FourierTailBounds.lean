import Kourovka.Analytic.FourierSJoin
import Kourovka.Analytic.PowerTail

namespace Kourovka.Analytic
open MeasureTheory Set Filter Topology FourierTransform

theorem actual_s_integrable : Integrable (fun t => (A18.s t:ℂ)) := by
  apply (A18.li 0).integral_prod_right.congr
  filter_upwards with x
  change (∫ u in A18.I, A18.L 0 u x) = _
  rw [A18.lout]
  simp [A17Local.e]

theorem normHatS_cont : Continuous normHatS := by
  have h : Continuous (𝓕 (fun t => (A18.s t:ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ actual_s_integrable
  unfold normHatS
  exact (h.comp continuous_neg).norm.div_const _

noncomputable def productHat (y : ℝ) :=
  normHatS (0.12*y)*normHatS (0.07*y)*normHatB (0.25*y)*normHatB (0.25*y)*normHatS (0.07*y)

theorem productHat_cont : Continuous productHat := by
  unfold productHat
  exact ((((normHatS_cont.comp (continuous_const.mul continuous_id)).mul
    (normHatS_cont.comp (continuous_const.mul continuous_id))).mul
    (normHatB_cont.comp (continuous_const.mul continuous_id))).mul
    (normHatB_cont.comp (continuous_const.mul continuous_id))).mul
    (normHatS_cont.comp (continuous_const.mul continuous_id))

theorem productHat_nonneg (y : ℝ) : 0≤productHat y := by
  unfold productHat
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (normHatS_nonneg _) (normHatS_nonneg _)) (normHatB_nonneg _)) (normHatB_nonneg _)) (normHatS_nonneg _)

theorem productHat_le_B (y : ℝ) : productHat y ≤ normHatB (0.25*y) := by
  have h1 := mul_le_mul (normHatS_le_one (0.12*y)) (normHatS_le_one (0.07*y))
    (normHatS_nonneg _) (by norm_num : 0≤(1:ℝ))
  have h2 := mul_le_mul_of_nonneg_right h1 (normHatB_nonneg (0.25*y))
  simp only [one_mul] at h2
  have h3 := mul_le_mul h2 (normHatB_le_one (0.25*y)) (normHatB_nonneg _) (normHatB_nonneg _)
  simp only [mul_one] at h3
  have h4 := mul_le_mul h3 (normHatS_le_one (0.07*y)) (normHatS_nonneg _) (normHatB_nonneg _)
  simpa [productHat] using h4

theorem productHat_le_one (y : ℝ) : productHat y≤1 :=
  (productHat_le_B y).trans (normHatB_le_one _)

theorem productHat_cubic (y : ℝ) (hy : y≠0) :
    productHat y ≤ 1.664/|y|^3 := by
  apply (productHat_le_B y).trans
  have h := normHatB_le_cubic (0.25*y) (mul_ne_zero (by norm_num) hy)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.25),mul_pow] at h
  convert h using 1
  field_simp
  <;> norm_num

theorem productHat_tail15 (y : ℝ) (hy : y≠0) :
    productHat y ≤ 175000000/|y|^15 := by
  have hy' := abs_pos.mpr hy
  have h1 := normHatS_le_cubic (0.12*y) (mul_ne_zero (by norm_num) hy)
  have h2 := normHatS_le_cubic (0.07*y) (mul_ne_zero (by norm_num) hy)
  have h3 := normHatB_le_cubic (0.25*y) (mul_ne_zero (by norm_num) hy)
  have h12 := mul_le_mul h1 h2 (normHatS_nonneg _) (by positivity)
  have h123 := mul_le_mul h12 h3 (normHatB_nonneg _) (by positivity)
  have h1234 := mul_le_mul h123 h3 (normHatB_nonneg _) (by positivity)
  have h12345 := mul_le_mul h1234 h2 (normHatS_nonneg _) (by positivity)
  apply h12345.trans
  simp only [abs_mul,mul_pow,abs_of_pos (by norm_num : (0:ℝ)<0.12),
    abs_of_pos (by norm_num : (0:ℝ)<0.07),abs_of_pos (by norm_num : (0:ℝ)<0.25)]
  field_simp
  <;> nlinarith

theorem productHat_tail_bound :
    (∫ y in {y : ℝ | 30 < |y|}, productHat y) < (5.3e-14:ℝ) := by
  have h := (symmetric_tail_le productHat 30 175000000 15 (by norm_num) (by decide)
    productHat_cont.aestronglyMeasurable productHat_nonneg
    (fun y hy => productHat_tail15 y (by intro h; norm_num [h] at hy))).2
  exact h.trans_lt (by norm_num)

theorem productHat_integrable_and_bound :
    Integrable productHat ∧ (∫ y : ℝ, productHat y) < 4 := by
  let s : Set ℝ := {y | 1 < |y|}
  have h := symmetric_tail_le productHat 1 1.664 3 (by norm_num) (by decide)
    productHat_cont.aestronglyMeasurable productHat_nonneg
    (fun y hy => productHat_cubic y (by intro h; norm_num [h] at hy))
  have hs : sᶜ = Icc (-1:ℝ) 1 := by
    ext x
    change (¬ (1 < |x|)) ↔ (-1:ℝ)≤x ∧ x≤1
    rw [not_lt,abs_le]
  have hmid : IntegrableOn productHat (Icc (-1:ℝ) 1) := productHat_cont.integrableOn_Icc
  have ht : IntegrableOn productHat s := h.1
  have hall := ht.union (hs.symm ▸ hmid)
  rw [union_compl_self] at hall
  refine ⟨integrableOn_univ.mp hall,?_⟩
  have hmidval : (∫ x in Icc (-1:ℝ) 1, productHat x) ≤ 2 := by
    calc
      _ ≤ ∫ x in Icc (-1:ℝ) 1, (1:ℝ) :=
        setIntegral_mono_on hmid (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          measurableSet_Icc (fun x _ => productHat_le_one x)
      _ = _ := by norm_num [Real.volume_real_Icc]
  rw [← setIntegral_univ,← union_compl_self s,setIntegral_union (disjoint_compl_right)
    (by rw [hs]; exact measurableSet_Icc) ht (hs.symm ▸ hmid),hs]
  have htval := h.2
  change (∫ y in s,productHat y) ≤ _ at htval
  norm_num at htval
  linarith

theorem B_square_tail :
    (∫ y in {y : ℝ | 7.5 < |y|}, normHatB y ^ 2) ≤ 2*(0.026:ℝ)^2/(5*7.5^5) := by
  have h := (symmetric_tail_le (fun y => normHatB y^2) 7.5 (0.026^2) 6 (by norm_num) (by decide)
    ((normHatB_cont.pow 2).aestronglyMeasurable) (fun y => sq_nonneg _)
    (fun y hy => by
      have hne : y≠0 := by intro h; norm_num [h] at hy
      have h := pow_le_pow_left₀ (normHatB_nonneg y) (normHatB_le_cubic y hne) 2
      convert h using 1
      rw [div_pow,← pow_mul])).2
  norm_num at h ⊢
  exact h

theorem B_square_tail_relative :
    (∫ y in {y : ℝ | 7.5 < |y|}, normHatB y ^ 2)*L1^2/A17.B2 < 3e-8 := by
  have hL : L1^2 ≤ (1.571:ℝ) := by
    unfold L1
    rw [Real.sq_sqrt (by positivity)]
    linarith [Real.pi_lt_d4]
  have hB : (0.6645:ℝ) < A17.B2 := by
    have h := Real.sq_sqrt Real.pi_pos.le
    have hn := Real.sqrt_nonneg Real.pi
    have hs : 1.772 < Real.sqrt Real.pi := by nlinarith [Real.pi_gt_d4]
    unfold A17.B2
    linarith
  have hBpos : 0<A17.B2 := by linarith
  have hTL := mul_le_mul B_square_tail hL (sq_nonneg L1) (by norm_num)
  apply (div_lt_iff₀ hBpos).mpr
  exact hTL.trans_lt (by linarith)

#print axioms B_square_tail_relative
#print axioms productHat_tail_bound
#print axioms productHat_integrable_and_bound
#print axioms B_square_tail
end Kourovka.Analytic
