import Kourovka.Analytic.SingularLimit
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.Data.Rat.BigOperators

/-! Absolute convergence of the nonexceptional local-product factors,
given their pointwise loss bound. Positivity of the limiting real product
follows from the previously proved uniform *strictly stronger* rational
lower bound. No claim identifying the additive Fourier series is made. -/
namespace Kourovka.Analytic.SingularProduct
open scoped BigOperators
open Filter Topology

def GoodPrime := {p : ℕ // p.Prime ∧ 5 ≤ p ∧ p ≠ 17 ∧ p ≠ 19}

theorem good_prime_summable_loss :
    Summable (fun p : GoodPrime => (loss p.val : ℝ)) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ)^4) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hi : Function.Injective (fun p : GoodPrime => p.val-1) := by
    intro p q hpq
    change p.val - 1 = q.val - 1 at hpq
    apply Subtype.ext
    change p.val = q.val
    have hp := p.property.2.1
    have hq := q.property.2.1
    omega
  have hh := h.comp_injective hi
  simpa [Function.comp_def, loss] using hh

/-- Absolute summability of displacements from one yields convergence.
This applies to the local factors for five active residue variables,
both at zero and at nonzero target. -/
theorem multipliable_of_local_bound (f : GoodPrime → ℝ)
    (hf : ∀ p, |f p - 1| ≤ (loss p.val : ℝ)) :
    Multipliable f := by
  have hsum : Summable (fun p => ‖f p - 1‖) :=
    good_prime_summable_loss.of_nonneg_of_le
      (fun p => norm_nonneg _) (fun p => by simpa [Real.norm_eq_abs] using hf p)
  have h := multipliable_one_add_of_summable hsum
  have heq : (fun p => 1 + (f p - 1)) = f := by
    funext p
    ring
  rw [heq] at h
  exact h

theorem good_prime_finite_lower (s : Finset GoodPrime) :
    ((core*(1-tailBound) : ℚ) : ℝ) ≤
      (special : ℝ) * ∏ p ∈ s, (1 - (loss p.val : ℝ)) := by
  let e : GoodPrime ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have h := lower_product_uniform (s.map e) (by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact q.property)
  rw [Finset.prod_map] at h
  have hr : ((core*(1-tailBound) : ℚ) : ℝ) ≤
      ((special * ∏ p ∈ s, (1-loss p.val) : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at hr ⊢
  exact hr

theorem actual_factor_limit_lower (c : ℝ) (f : GoodPrime → ℝ)
    (hc : (special : ℝ) ≤ c)
    (hf : ∀ p, |f p - 1| ≤ (loss p.val : ℝ)) :
    Multipliable f ∧ (9264/100000 : ℝ) < c * ∏' p, f p := by
  have hprod := multipliable_of_local_bound f hf
  refine ⟨hprod, ?_⟩
  have hnonneg : ∀ p : GoodPrime, 0 ≤ 1 - (loss p.val : ℝ) := by
    intro p
    have hl : loss p.val ≤ 1 := loss_le_one (by have := p.property.2.1; omega)
    have hr : (loss p.val : ℝ) ≤ 1 := by exact_mod_cast hl
    linarith
  have hpoint : ∀ p : GoodPrime, 1-(loss p.val : ℝ) ≤ f p := by
    intro p
    have h := (abs_le.mp (hf p)).1
    linarith
  have hspecial : 0 ≤ (special : ℝ) := by norm_num [special]
  have hfinite (s : Finset GoodPrime) :
      ((core*(1-tailBound) : ℚ) : ℝ) ≤ c * ∏ p ∈ s, f p := by
    have hcmp : (∏ p ∈ s, (1-(loss p.val : ℝ))) ≤ ∏ p ∈ s, f p :=
      Finset.prod_le_prod₀ (fun p _ => hnonneg p) (fun p _ => hpoint p)
    have hnon : 0 ≤ ∏ p ∈ s, f p :=
      Finset.prod_nonneg (fun p _ => (hnonneg p).trans (hpoint p))
    exact (good_prime_finite_lower s).trans
      ((mul_le_mul_of_nonneg_left hcmp hspecial).trans (mul_le_mul_of_nonneg_right hc hnon))
  have ht := hprod.hasProd
  change Tendsto (fun s : Finset GoodPrime => ∏ p ∈ s, f p) atTop
    (𝓝 (∏' p, f p)) at ht
  have hlim : Tendsto (fun s : Finset GoodPrime => c * ∏ p ∈ s, f p)
      atTop (𝓝 (c * ∏' p, f p)) := tendsto_const_nhds.mul ht
  have hl : ((core*(1-tailBound) : ℚ) : ℝ) ≤ c * ∏' p, f p :=
    ge_of_tendsto' hlim hfinite
  have hr : ((9264/100000 : ℚ) : ℝ) < ((core*(1-tailBound) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr core_strict
  norm_num at hr hl ⊢
  exact hr.trans_le hl

#print axioms good_prime_summable_loss
#print axioms multipliable_of_local_bound
#print axioms good_prime_finite_lower
#print axioms actual_factor_limit_lower
end Kourovka.Analytic.SingularProduct
