import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Kourovka.Analytic
open scoped BigOperators

/-- A generic finite cutoff avoids kernel normalization of the actual
1484-element denominator finset while checking elementary sum identities. -/
theorem norm_finite_tsum_tail {f : ℕ→ℂ} {m : ℕ→ℝ} (s : Finset ℕ)
    (hf : Summable fun n=>‖f n‖) (hm : Summable m) (hbound : ∀ n,‖f n‖≤m n) :
    ‖(∑ n∈s,f n)-(∑' n,f n)‖≤∑' n, if n∈s then 0 else m n := by
  classical
  let g : ℕ→ℂ := fun n=>if n∈s then 0 else f n
  have hgm (n : ℕ) : ‖g n‖≤‖f n‖ := by unfold g; split_ifs <;> simp
  have hgN : Summable (fun n=>‖g n‖) := hf.of_nonneg_of_le (fun _=>norm_nonneg _) hgm
  let h : ℕ→ℂ := fun n=>if n∈s then f n else 0
  have hh : Summable h := summable_of_ne_finset_zero (s:=s) fun n hn=>by simp [h,hn]
  have hsum : (∑' n,f n)=(∑ n∈s,f n)+∑' n,g n := by
    have he : f=fun n=>h n+g n := by funext n; unfold h g; split_ifs <;> simp
    rw [he,hh.tsum_add hgN.of_norm]
    have hh' : (∑' n,h n)=∑ n∈s,f n := by
      rw [tsum_eq_sum (s:=s) (f:=h) (fun n hn=>by simp [h,hn])]
      apply Finset.sum_congr rfl
      intro n hn
      simp [h,hn]
    rw [hh']
    -- the rewriting of f by h+g also affects the finite sum
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    simp [h,g,hn]
  rw [hsum,sub_add_cancel_left,norm_neg]
  have hpt (n : ℕ) : ‖g n‖≤(if n∈s then 0 else m n) := by
    unfold g
    split_ifs
    · simp
    · exact hbound _
  have hsumM : Summable (fun n=>if n∈s then 0 else m n) := hm.of_nonneg_of_le
    (fun n=>by split_ifs; exact le_rfl; exact (norm_nonneg _).trans (hbound n))
    (fun n=>by split_ifs; exact (norm_nonneg _).trans (hbound n); exact le_rfl)
  exact (norm_tsum_le_tsum_norm hgN).trans (hgN.tsum_le_tsum hpt hsumM)

#print axioms norm_finite_tsum_tail
end Kourovka.Analytic
