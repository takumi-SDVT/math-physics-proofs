import MinorEnvelopeCalculus

noncomputable section
namespace MinorEnvelope
open Real Set

def nC : ℝ := log (9/20.04) + log (0.01*0.12/969)/3
def nU (L : ℝ) : ℝ := log 40 + 3.5*log L
def nD (L : ℝ) : ℝ := L/3-3.5*log L+nC
def nRatio (L : ℝ) : ℝ := nU L/(2*nD L)

/-- Explicit rational witnesses for the logarithm bounds; no numerical reals trusted. -/
lemma exp_lower_n (x : ℝ) (hx : 0≤1+x) (n : ℕ) :
    (1+x)^n ≤ exp ((n:ℝ)*x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [add_one_le_exp x]) _

lemma exp13_lower : (2.718:ℝ)^13≤exp 13 := by
  rw [show (13:ℝ)=(13:ℕ)*1 by norm_num, exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _

lemma exp13_upper : exp 13≤(2.72:ℝ)^13 := by
  rw [show (13:ℝ)=(13:ℕ)*1 by norm_num, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _

lemma log83_le : log 83≤4.5 := by
  apply (log_le_iff_le_exp (by norm_num)).2
  rw [show (4.5:ℝ)=4+0.5 by norm_num,exp_add]
  have h4 : (2.718:ℝ)^4≤exp 4 := by
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have hh := exp_lower_n 0.25 (by norm_num) 2
  norm_num at hh
  exact (by norm_num : (83:ℝ)≤(2.718:ℝ)^4*1.25^2).trans
    (mul_le_mul h4 (by convert hh using 1 <;> norm_num) (by positivity) (exp_pos _).le)

lemma log40_le : log 40≤4 := by
  apply (log_le_iff_le_exp (by norm_num)).2
  rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (40:ℝ)≤2.718^4).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

lemma log_small_const :
    0.5≤ log (20.04/9) ∧ log (20.04/9)≤0.9 ∧
    13≤log (969/(0.01*0.12)) ∧ log (969/(0.01*0.12))≤13.8 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (le_log_iff_exp_le (by norm_num)).2
    have he : exp 0.5 * exp 0.5 = exp 1 := by rw [←exp_add]; norm_num
    nlinarith [exp_one_lt_d9, exp_pos (0.5:ℝ)]
  · apply (log_le_iff_le_exp (by norm_num)).2
    have h := exp_lower_n 0.09 (by norm_num) 10
    exact (by norm_num : (20.04/9:ℝ)≤(1+0.09)^10).trans (by convert h using 1 <;> norm_num)
  · apply (le_log_iff_exp_le (by norm_num)).2
    exact exp13_upper.trans (by norm_num)
  · apply (log_le_iff_le_exp (by norm_num)).2
    rw [show (13.8:ℝ)=13+0.8 by norm_num,exp_add]
    have h := exp_lower_n 0.4 (by norm_num) 2
    exact (by norm_num : (969/(0.01*0.12):ℝ)≤2.718^13*1.4^2).trans
      (mul_le_mul exp13_lower (by convert h using 1 <;> norm_num) (by positivity) (exp_pos _).le)

lemma nC_bounds : -5.5≤nC ∧ nC+log 40≤0 := by
  obtain ⟨h1,h2,h3,h4⟩ := log_small_const
  have he1 : log (9/20.04) = -log (20.04/9) := by
    rw [←log_inv]; congr 1; norm_num
  have he2 : log (0.01*0.12/969) = -log (969/(0.01*0.12)) := by
    rw [←log_inv]; congr 1; norm_num
  unfold nC
  rw [he1,he2]
  constructor <;> linarith [log40_le]

lemma nD_anchor : 6≤nD 83 := by
  unfold nD
  linarith [log83_le,nC_bounds.1]

lemma nD_deriv {L : ℝ} (hL : 0<L) :
    HasDerivAt nD (1/3-3.5/L) L := by
  unfold nD
  convert ((((hasDerivAt_id' L).div_const 3).sub
    ((hasDerivAt_log hL.ne').const_mul 3.5)).add_const nC) using 1 <;> ring

lemma nU_deriv {L : ℝ} (hL : 0<L) :
    HasDerivAt nU (3.5/L) L := by
  unfold nU
  convert ((hasDerivAt_log hL.ne').const_mul 3.5).const_add (log 40) using 1 <;> ring

theorem nD_monotone : MonotoneOn nD (Ici 83) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro L hL
    exact (nD_deriv (by linarith [show 83≤L from hL])).continuousAt.continuousWithinAt
  · intro L hL
    exact (nD_deriv (by linarith [show 83≤L from interior_subset hL])).differentiableAt.differentiableWithinAt
  · intro L hL
    have h : 83≤L := interior_subset hL
    have hp : 0<L := by linarith
    rw [(nD_deriv hp).deriv, sub_nonneg, div_le_iff₀ hp]
    linarith

lemma nD_lower {L : ℝ} (hL : 83≤L) : 6≤nD L :=
  nD_anchor.trans (nD_monotone (show (83:ℝ)∈Ici 83 by simp) hL hL)

lemma nU_lower {L : ℝ} (hL : 83≤L) : 3.5≤nU L := by
  have hlog : 1≤log L := (le_log_iff_exp_le (by linarith : 0<L)).2 (by linarith [exp_one_lt_d9])
  unfold nU
  linarith [log_nonneg (by norm_num : (1:ℝ)≤40)]

theorem nRatio_antitone : AntitoneOn nRatio (Ici 83) := by
  have derivAt (L : ℝ) (hL : 83≤L) : HasDerivAt nRatio
      ((3.5/L*(2*nD L)-nU L*(2*(1/3-3.5/L)))/(2*nD L)^2) L := by
    exact (nU_deriv (by linarith)).fun_div ((nD_deriv (by linarith)).const_mul 2)
      (by have := nD_lower hL; positivity)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro L hL
    exact (derivAt L hL).continuousAt.continuousWithinAt
  · intro L hL
    exact (derivAt L (interior_subset hL)).differentiableAt.differentiableWithinAt
  · intro L hL
    have h : 83≤L := interior_subset hL
    rw [(derivAt L h).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hp : 0<L := by linarith
    have he : 3.5/L*(2*nD L)-nU L*(2*(1/3-3.5/L)) =
      2*(7/6 + 3.5/L*(nC+log 40) - nU L/3) := by
      unfold nD nU
      field_simp [hp.ne']
      ring
    rw [he]
    have h0 := mul_nonpos_of_nonneg_of_nonpos (show 0≤3.5/L by positivity) nC_bounds.2
    linarith [nU_lower h]

theorem nUniformity :
    (∀ L : ℝ, 83≤L → 6≤nD L) ∧ AntitoneOn nRatio (Ici 83) :=
  ⟨fun _ => nD_lower,nRatio_antitone⟩

#print axioms nUniformity
end MinorEnvelope
