import Tool2MellinSum
import G31.Spec

-- Local ordinary eta2 trivial bound, using the exact Chebyshev input
-- from TG Prelim/LambdaMu.lean psiN_le (discharged via r12Platt upstream).
noncomputable section
namespace Kourovka.Analytic.Tool2
open Real MeasureTheory Set A17Local
open scoped ArithmeticFunction.vonMangoldt

def PsiInput : Prop := ∀ n : ℕ, (∑ m ∈ Finset.Icc 1 n, (Λ m:ℝ)) ≤ 1.03883*n

lemma eta2_nonnegative (t : ℝ) : 0≤eta2Local t := by
  rw [←eta_box_exact]
  exact (A18.eta_bounds t).1

lemma eta2_le_four_log (t : ℝ) : eta2Local t≤4*log 2 := by
  unfold eta2Local
  split
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact max_le (sub_le_self _ (abs_nonneg _)) (log_nonneg (by norm_num))
  · positivity

lemma eta2_zero_gt_one {t : ℝ} (ht : 1<t) : eta2Local t=0 := by
  rw [←eta_box_exact,A18.eta_support]
  intro h
  exact (not_le_of_gt ht) h.2

theorem eta2_trivial (hp : PsiInput) {x : ℝ} (hx : 0<x) (α : ℝ) :
    ‖A18.S 1 eta2Local x α‖/x ≤ G31.TRIV := by
  unfold A18.S
  simp_rw [term_one]
  have hs : ∀ n ∉ Finset.range (⌊x⌋₊+1),
      ((Λ n * eta2Local (n/x):ℝ):ℂ)*e (n*α)=0 := by
    intro n hn
    rw [Finset.mem_range,not_lt,Nat.succ_le_iff,Nat.floor_lt hx.le] at hn
    rw [eta2_zero_gt_one ((lt_div_iff₀ hx).2 (by simpa using hn)),mul_zero,Complex.ofReal_zero,zero_mul]
  rw [tsum_eq_sum hs]
  apply (div_le_iff₀ hx).mpr
  refine (norm_sum_le _ _).trans ?_
  have hpt (n : ℕ) : ‖((Λ n*eta2Local (n/x):ℝ):ℂ)*e (n*α)‖≤(4*log 2)*Λ n := by
    rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (eta2_nonnegative _))]
    rw [mul_comm (4*log 2)]
    exact mul_le_mul_of_nonneg_left (eta2_le_four_log _) ArithmeticFunction.vonMangoldt_nonneg
  refine (Finset.sum_le_sum fun n _=>hpt n).trans ?_
  rw [←Finset.mul_sum]
  have hr : Finset.range (⌊x⌋₊+1)=insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [hr,Finset.sum_insert (by simp),ArithmeticFunction.map_zero,zero_add]
  have hψ := (hp ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by norm_num : (0:ℝ)≤1.03883))
  calc
    _ ≤ (4*log 2)*(1.03883*x) := mul_le_mul_of_nonneg_left hψ (by positivity [log_nonneg (show (1:ℝ)≤2 by norm_num)])
    _ = G31.TRIV*x := by unfold G31.TRIV; norm_num; ring

#print axioms eta2_trivial
end Kourovka.Analytic.Tool2
