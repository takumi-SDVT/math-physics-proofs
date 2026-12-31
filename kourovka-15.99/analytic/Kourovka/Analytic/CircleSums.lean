import Kourovka.Analytic.MajorProductJoin
import Mathlib.Analysis.Normed.Group.FunctionSeries
import A18Pinned.A18Final
noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set A17Local
open scoped ArithmeticFunction.vonMangoldt

lemma term_phase (m : ℕ) (f : ℝ→ℝ) (X α : ℝ) (n : ℕ) :
    A18.term m f X α n = A18.term m f X 0 n * e (n*α) := by
  unfold A18.term
  split <;> simp [e_zero]

lemma term_norm_eq (m : ℕ) (f : ℝ→ℝ) (X α : ℝ) (n : ℕ) :
    ‖A18.term m f X α n‖ = ‖A18.term m f X 0 n‖ := by
  rw [term_phase,norm_mul,norm_e,mul_one]

lemma b_norm_sum (m : ℕ) {X : ℝ} (hx : 0<X) :
    Summable fun n => ‖A18.term m A17.b X 0 n‖ :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) (A18.tn hx m 0) (A18.sw hx)

lemma s_norm_sum (m : ℕ) {X : ℝ} (hx : 0<X) :
    Summable fun n => ‖A18.term m A18.s X 0 n‖ := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (A18.absolute m 0 hx)
  intro n
  rw [A18.one_term]
  exact norm_integral_le_integral_norm _

theorem sum_continuous (m : ℕ) (f : ℝ→ℝ) (X : ℝ)
    (h : Summable fun n => ‖A18.term m f X 0 n‖) : Continuous (A18.S m f X) := by
  unfold A18.S
  have hf (n : ℕ) : Continuous (fun α : ℝ => A18.term m f X α n) := by
    rw [show (fun α : ℝ => A18.term m f X α n) = fun α => A18.term m f X 0 n * e (n*α) from funext (fun α => term_phase m f X α n)]
    exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  exact continuous_tsum hf h (fun n α => (term_norm_eq m f X α n).le)

lemma e_nat (n : ℕ) : e n = 1 := by
  rw [e,Complex.ofReal_natCast,mul_comm,Complex.exp_nat_mul_two_pi_mul_I]

theorem scaled_sum_periodic (m c : ℕ) (f : ℝ→ℝ) (X : ℝ) :
    Function.Periodic (fun α : ℝ => A18.S m f X (c*α)) 1 := by
  intro α
  unfold A18.S
  apply tsum_congr
  intro n
  rw [term_phase m f X (c*(α+1)) n,term_phase m f X (c*α) n]
  rw [show (n:ℝ)*(c*(α+1)) = n*(c*α)+((n*c:ℕ):ℝ) by push_cast; ring,e_add,e_nat,mul_one]

#print axioms sum_continuous
#print axioms scaled_sum_periodic
end Kourovka.Analytic
