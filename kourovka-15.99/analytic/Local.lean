import Base
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
-- Local excerpt of calr3/ternary-goldbach, Apache 2.0, see upstream/LICENSE-TG.
-- Imports narrowed, unrelated results omitted, namespace changed.
open Complex MeasureTheory intervalIntegral Finset

namespace A17Local

/-- The additive character `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, ofReal_add, mul_add, Complex.exp_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  simp [Complex.norm_exp]

/-- Orthogonality of additive characters on `[0, 1]`. -/
theorem integral_e_int (k : ℤ) :
    ∫ α in (0:ℝ)..1, e (k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [e_zero]
  · have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, I_ne_zero, this]
    have : (fun α : ℝ => e (k * α)) = fun α : ℝ => Complex.exp ((2 * Real.pi * I * k) * α) := by
      funext α; simp only [e]; push_cast; ring_nf
    rw [this, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * I * k * ((1:ℝ):ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]; push_cast; ring_nf
    simp only [ofReal_one, mul_one] at h1
    simp [h1]

/-- A finite exponential sum `S(α) = ∑_{n ≤ X} a(n) e(nα)`. -/
noncomputable def expSum (X : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ range (X + 1), a n * e (n * α)

theorem continuous_expSum (X : ℕ) (a : ℕ → ℂ) : Continuous (expSum X a) := by
  unfold expSum
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem integral_const_mul_e_int (z : ℂ) (k : ℤ) :
    ∫ α in (0:ℝ)..1, z * e (k * α) = if k = 0 then z else 0 := by
  rw [intervalIntegral.integral_const_mul, integral_e_int]
  split_ifs <;> simp

theorem intervalIntegrable_const_mul_e (z : ℂ) (k : ℤ) :
    IntervalIntegrable (fun α : ℝ => z * e (k * α)) volume 0 1 :=
  (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem integral_sum_e {ι : Type*} (s : Finset ι) (z : ι → ℂ) (k : ι → ℤ) :
    ∫ α in (0:ℝ)..1, ∑ i ∈ s, z i * e (k i * α) = ∑ i ∈ s, if k i = 0 then z i else 0 := by
  rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_const_mul_e (z i) (k i)]
  exact sum_congr rfl fun i _ => integral_const_mul_e_int _ _


theorem conj_e (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  simp only [e, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, map_ofNat, ofReal_neg]
  ring_nf

/-- **Parseval's identity** for finite exponential sums. -/
theorem integral_norm_sq_expSum (X : ℕ) (a : ℕ → ℂ) :
    ∫ α in (0:ℝ)..1, ‖expSum X a α‖ ^ 2 = ∑ n ∈ range (X + 1), ‖a n‖ ^ 2 := by
  set R := range (X + 1)
  have key : ∀ α : ℝ, ((‖expSum X a α‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ R ×ˢ R, a t.1 * (starRingEnd ℂ) (a t.2) * e (((t.1 : ℤ) - t.2 : ℤ) * α) := by
    intro α
    rw [ofReal_pow, ← Complex.mul_conj', expSum, map_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [map_mul, conj_e]
    have : (((m : ℤ) - n : ℤ) : ℝ) * α = m * α + -(n * α) := by push_cast; ring
    rw [this, e_add]
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [key]
  rw [integral_sum_e, sum_product]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single m]
  · simp [Complex.mul_conj']
  · intro n _ hnm
    have : ((m : ℤ) - n) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (Ne.symm hnm)
    simp [this]
  · intro h; exact absurd ‹m ∈ R› h

theorem setIntegral_norm_sq_expSum (X : ℕ) (a : ℕ → ℂ) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X a α‖ ^ 2 = ∑ n ∈ range (X + 1), ‖a n‖ ^ 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_norm_sq_expSum]
noncomputable def expTsum (a : ℕ → ℂ) (α : ℝ) : ℂ := ∑' n, a n * e (n * α)

theorem norm_mul_e (z : ℂ) (t : ℝ) : ‖z * e t‖ = ‖z‖ := by
  rw [norm_mul, norm_e, mul_one]

theorem abs_e (t : ℝ) : ‖e t‖ = 1 := norm_e t

theorem continuous_expTsum {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Continuous (expTsum a) :=
  continuous_tsum (fun _ => continuous_const.mul (continuous_e.comp
    (continuous_const.mul continuous_id))) ha (fun _ _ => (norm_mul_e _ _).le)
end A17Local
open MeasureTheory Filter Topology Finset

namespace A17Local

theorem summable_norm_sq_of_summable_norm {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Summable fun n => ‖a n‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (ha.mul_left (∑' m, ‖a m‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (ha.le_tsum n fun m _ => norm_nonneg (a m)) (norm_nonneg _)

theorem norm_expSum_le (X : ℕ) {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (α : ℝ) :
    ‖expSum X a α‖ ≤ ∑' n, ‖a n‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul_e]
  exact ha.sum_le_tsum _ fun n _ => norm_nonneg _

/-- **Plancherel** for `ℓ¹` coefficients. -/
theorem setIntegral_norm_sq_expTsum {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖expTsum a α‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 := by
  set B := ∑' n, ‖a n‖
  -- pointwise convergence of the partial sums
  have hpt : ∀ α : ℝ, Tendsto (fun X : ℕ => ‖expSum X a α‖ ^ 2) atTop (𝓝 (‖expTsum a α‖ ^ 2)) := by
    intro α
    have hs : Summable fun n => a n * e (n * α) :=
      Summable.of_norm (by simpa only [norm_mul_e] using ha)
    have := (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact ((continuous_norm.pow 2).tendsto _).comp this
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
    (F := fun (X : ℕ) (α : ℝ) => ‖expSum X a α‖ ^ 2) (f := fun α => ‖expTsum a α‖ ^ 2)
    (fun _ => B ^ 2)
    (fun X => ((continuous_expSum X a).norm.pow 2).aestronglyMeasurable)
    (integrable_const _)
    (fun X => Eventually.of_forall fun α => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖expSum X a α‖ ^ 2)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_expSum_le X ha α) 2)
    (Eventually.of_forall hpt)
  have hfun : (fun X : ℕ => ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X a α‖ ^ 2) =
      fun X => ∑ n ∈ range (X + 1), ‖a n‖ ^ 2 := funext fun X => setIntegral_norm_sq_expSum X a
  rw [hfun] at hlim
  have h2 := (summable_norm_sq_of_summable_norm ha).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim h2

end A17Local
#print axioms A17Local.setIntegral_norm_sq_expTsum
