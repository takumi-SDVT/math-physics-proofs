import InfiniteLevel
import MinorNUniformity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Kourovka.Analytic
open Real Set ReducedDenominator
set_option maxHeartbeats 600000

def Ninf : ℝ := 12*(2e35-9410)+1499
def R1inf (N : ℝ) : ℝ := (log N)^(3.5:ℝ)
def Q0inf (R : ℝ) : ℝ := 205*R

lemma Ninf_pos : 0<Ninf := by norm_num [Ninf]
lemma log_Ninf_ge : 83≤log Ninf := by
  apply (le_log_iff_exp_le Ninf_pos).2
  rw [show (83:ℝ)=(83:ℕ)*1 by norm_num, exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) 83).trans
    (by norm_num [Ninf] : (2.72:ℝ)^83≤Ninf)

lemma log_410_le : log 410≤6.1 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<410)).2
  rw [show (6.1:ℝ)=6+0.1 by norm_num,exp_add,show (6:ℝ)=(6:ℕ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (410:ℝ)≤2.718^6*1.1).trans
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 6)
      (by linarith [add_one_le_exp (0.1:ℝ)]) (by norm_num) (by positivity))
lemma log_4100000_le : log 4100000≤16 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<4100000)).2
  rw [show (16:ℝ)=(16:ℕ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (4100000:ℝ)≤2.718^16).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 16)
lemma log_15_le : log 15≤3 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<15)).2
  rw [show (3:ℝ)=(3:ℕ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (15:ℝ)≤2.718^3).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 3)
lemma log_60_le : log 60≤5 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<60)).2
  rw [show (5:ℝ)=(5:ℕ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (60:ℝ)≤2.718^5).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 5)
lemma log_1000_le : log 1000≤7 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<1000)).2
  rw [show (7:ℝ)=(7:ℕ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (1000:ℝ)≤2.718^7).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 7)

lemma bScale_lower {N : ℝ} (hN : 0<N) (j : Fin 2) : N/1000≤r12X N (bRow j) := by
  fin_cases j <;> norm_num [r12X,bRow,r12bCoeffs,r12Weights] <;> linarith
lemma bScale_log {N : ℝ} (hN : 0<N) (j : Fin 2) : log N-7≤log (r12X N (bRow j)) := by
  have hh := log_le_log (by positivity : 0<N/1000) (bScale_lower hN j)
  rw [log_div hN.ne' (by norm_num)] at hh
  linarith [log_1000_le]

lemma log_growth (L : ℝ) (hL : 83≤L) :
    log L≤4.5+(L-83)/83 := by
  have hL0 : 0<L := by linarith
  have h := log_le_sub_one_of_pos (show 0<L/83 by positivity)
  rw [log_div hL0.ne' (by norm_num)] at h
  linarith [MinorEnvelope.log83_le]

theorem sieve_conditions {N R : ℝ} (hN : Ninf≤N) (hR0 : 300000≤R)
    (hR1 : R≤R1inf N) (j : Fin 2) :
    1e5≤Q0inf R ∧ (20000*Q0inf R)^2≤r12X N (bRow j)/60 ∧
    2*Q0inf R≤(2*sqrt (r12X N (bRow j)/60))^(0.6:ℝ) := by
  let L := log N
  let X := r12X N (bRow j)
  have hNp : 0<N := Ninf_pos.trans_le hN
  have hXp : 0<X := (by positivity : 0<N/1000).trans_le (bScale_lower hNp j)
  have hL : 83≤L := log_Ninf_ge.trans (log_le_log Ninf_pos hN)
  have hLp : 0<L := by linarith
  have hRp : 0<R := by linarith
  have hlogX : L-7≤log X := bScale_log hNp j
  have hlogR := log_le_log hRp hR1
  change log R≤log (L^(3.5:ℝ)) at hlogR
  rw [log_rpow hLp] at hlogR
  have hg := log_growth L hL
  refine ⟨by unfold Q0inf; linarith,?_,?_⟩
  · unfold Q0inf
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_div hXp.ne' (by norm_num)]
    rw [show (20000*(205*R):ℝ)=4100000*R by ring, log_mul (by norm_num) hRp.ne']
    norm_num
    linarith [log_4100000_le,log_60_le]
  · unfold Q0inf
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow (by positivity), show (2*(205*R):ℝ)=410*R by ring,log_mul (by norm_num) hRp.ne']
    have he : 2*sqrt (X/60)=sqrt (X/15) := by
      calc
        _ = sqrt 4*sqrt (X/60) := by rw [show sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num, sqrt_sq (by norm_num : (0:ℝ)≤2)]]
        _ = _ := by rw [←sqrt_mul (by norm_num : (0:ℝ)≤4)]; congr 1; ring
    change log 410+log R≤0.6*log (2*sqrt (X/60))
    rw [he,log_sqrt (by positivity),log_div hXp.ne' (by norm_num)]
    linarith [log_410_le,log_15_le]

#print axioms sieve_conditions
end Kourovka.Analytic
