import Kourovka.Analytic.CircleActual
import Kourovka.Analytic.MajorL2Arcs
import Final

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set Real ReducedDenominator
set_option maxHeartbeats 1000000

/-- Link the actual A18 arithmetic progression sum with the exact
A17 Parseval form. -/
lemma S12_eq_A17 (X β : ℝ) : A18.S 12 A17.b X β=A17.S X β := by
  unfold A18.S A17.S A17Local.expTsum
  apply tsum_congr
  intro n
  have h : (n:ZMod 12)=1 ↔ n%12=1 := by
    simpa only [Nat.cast_one,Nat.reduceMod] using ZMod.natCast_eq_natCast_iff' n 1 12
  unfold A18.term A17.coeff
  rw [if_congr h rfl rfl]
  split <;> simp

lemma period_integral_scale (f : ℝ→ℝ) (hc : Continuous f) (hp : Function.Periodic f 1)
    (c : ℕ) (hcn : 0<c) :
    (∫ α in Icc (0:ℝ) 1,f ((c:ℝ)*α))=∫ α in Ioc (0:ℝ) 1,f α := by
  have hcp : (0:ℝ)<c := by exact_mod_cast hcn
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rw [intervalIntegral.integral_comp_mul_left f hcp.ne']
  simp only [mul_zero,mul_one]
  have hh := hp.intervalIntegral_add_zsmul_eq (c:ℤ) 0 (fun a b => hc.intervalIntegrable a b)
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast,mul_one] at hh
  rw [hh,smul_eq_mul]
  field_simp

lemma ordinary_L2_periodic (X : ℝ) : Function.Periodic (fun α => ‖A17.S X α‖^2) 1 := by
  intro α
  change ‖A17.S X (α+1)‖^2=‖A17.S X α‖^2
  rw [←S12_eq_A17,←S12_eq_A17]
  have h := scaled_sum_periodic 12 1 A17.b X α
  simp only [Nat.cast_one,one_mul] at h
  rw [h]

lemma normalized_b_L2 (major : A17.R12Major) {X : ℝ} (hx : 4e22≤X)
    (c : ℕ) (hc : 0<c) :
    (∫ α in Icc (0:ℝ) 1,‖A18.S 12 A17.b X ((c:ℝ)*α)/(L1*X:ℝ)‖^2)
       ≤ A17.B2/(4*L1^2*X)*(log X+0.4) := by
  have hxp : 0<X := by linarith
  have hp : 0<L1*X := mul_pos L1_pos hxp
  have hcont : Continuous (fun α => ‖A17.S X α‖^2) := by
    simp_rw [←S12_eq_A17]
    exact ((sum_continuous 12 A17.b X (b_norm_sum 12 hxp)).norm).pow 2
  simp_rw [S12_eq_A17,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_pow]
  rw [integral_div,period_integral_scale _ hcont (ordinary_L2_periodic X) c hc]
  have hx' : 4*10^22≤X := by norm_num at *; exact hx
  have hh := div_le_div_of_nonneg_right (A17.L2 major hx') (sq_nonneg (L1*X))
  refine hh.trans_eq ?_
  field_simp [hxp.ne',L1_pos.ne'] <;> ring

#print axioms normalized_b_L2
end Kourovka.Analytic
