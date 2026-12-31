import Kourovka.Analytic.SingularProduct
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-! Uniform rational lower bound passes to any real Euler-product limit.
The existence and identification of that limit must be proved separately. -/
namespace Kourovka.Analytic.SingularProduct
open Filter Topology BigOperators

theorem lower_product_limit {ι : Type*} {F : Filter ι} [F.NeBot]
    (s : ι → Finset ℕ)
    (hs : ∀ i, ∀ p ∈ s i, p.Prime ∧ 5≤p ∧ p≠17 ∧ p≠19)
    {L : ℝ}
    (hlim : Tendsto (fun i => ((special * ∏ p ∈ s i, (1-loss p) : ℚ) : ℝ)) F (𝓝 L)) :
    (9264/100000 : ℝ) < L := by
  have h₁ : ((core*(1-tailBound) : ℚ) : ℝ) ≤ L := by
    apply ge_of_tendsto' hlim
    intro i
    exact_mod_cast lower_product_uniform (s i) (hs i)
  have h₂ : (9264/100000 : ℝ) < ((core*(1-tailBound) : ℚ) : ℝ) := by
    have h : ((9264/100000 : ℚ) : ℝ) < ((core*(1-tailBound) : ℚ) : ℝ) := Rat.cast_lt.mpr core_strict
    norm_num at h ⊢
    exact h
  exact h₂.trans_le h₁

#print axioms lower_product_limit
end Kourovka.Analytic.SingularProduct
