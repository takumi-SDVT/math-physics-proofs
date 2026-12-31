import JProof.Model
open Set MeasureTheory Real
noncomputable section
namespace Cert
def left (u : ℝ) := max (1/2) u
def right (u : ℝ) := min 1 (2*u)
theorem leftpos (u : ℝ) : 0 < left u := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem etaIntegral (u : ℝ) :
    eta2 u = ∫ t in Icc (left u) (right u), 4 * t⁻¹ := by
  have e : (fun t => box (u/t) * box t / t) =
      (Icc (left u) (right u)).indicator (fun t => 4*t⁻¹) := by
    funext t
    by_cases h : t ∈ Icc (1/2:ℝ) 1
    · have ht : 0 < t := lt_of_lt_of_le (by norm_num) h.1
      have iff : t ∈ Icc (left u) (right u) ↔ u/t ∈ Icc (1/2:ℝ) 1 := by
        simp only [left,right,mem_Icc,max_le_iff,le_min_iff,le_div_iff₀ ht,div_le_iff₀ ht]
        constructor <;> intro k <;> constructor <;> try constructor
        all_goals linarith [h.1,h.2]
      simp only [box,indicator,iff,h,ite_true]
      split <;> ring
    · have no : t ∉ Icc (left u) (right u) :=
        fun k => h ⟨(le_max_left _ _).trans k.1,k.2.trans (min_le_left _ _)⟩
      rw [show box t = 0 from indicator_of_notMem h _, indicator_of_notMem no]; simp
  unfold eta2 mellin
  rw [e,setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr]
  exact fun t ht => (leftpos u).trans_le ht.1

theorem etaFormula (u : ℝ) :
    eta2 u = 4 * log (max (left u) (right u) / left u) := by
  rw [etaIntegral]
  rcases le_or_gt (left u) (right u) with h|h
  · rw [max_eq_right h,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_const_mul,integral_inv]
    rw [uIcc_of_le h]
    exact fun k => (leftpos u).not_ge k.1
  simp [Icc_eq_empty_of_lt h,max_eq_left h.le,(leftpos u).ne']

theorem etaCont : Continuous eta2 := by
  rw [show eta2 = _ from funext etaFormula]
  have l : Continuous left := continuous_const.max continuous_id
  have r : Continuous right := continuous_const.min (continuous_const.mul continuous_id)
  exact continuous_const.mul (((l.max r).div l (fun u => (leftpos u).ne')).log
    (fun u => (div_pos ((leftpos u).trans_le (le_max_left _ _)) (leftpos u)).ne'))

theorem etaZero {u : ℝ} (hu : u ∉ Icc (1/4:ℝ) 1) : eta2 u = 0 := by
  have h : right u < left u := by
    simp only [mem_Icc,not_and_or,not_le] at hu
    unfold right left
    rcases hu with hu|hu
    · exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hu (le_max_right _ _))
  simp [etaIntegral,Icc_eq_empty_of_lt h]

theorem etaPos (u : ℝ) : 0 ≤ eta2 u := by
  rw [etaFormula]
  exact mul_nonneg (by norm_num) (log_nonneg ((one_le_div (leftpos u)).mpr (le_max_left _ _)))
#print axioms etaFormula
