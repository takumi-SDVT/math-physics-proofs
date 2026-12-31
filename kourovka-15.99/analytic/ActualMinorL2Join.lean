import ActualMinorL2

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set Real ReducedDenominator MajorDenominators
attribute [local irreducible] MajorDenominators.denoms
set_option maxHeartbeats 1000000

def minorDelta (i : Fin 5) : ℝ := if i=2 then 6.6 else 6.2
def minorL2Scale (N : ℝ) (i : Fin 5) : ℝ := (r12bCoeffs i:ℝ)*A17.B2/(L1^2*N)

lemma r12_b_scale_eq {N : ℝ} (i : Fin 5) (hi : i=2 ∨ i=3) :
    4*r12X N i*(r12bCoeffs i:ℝ)=N := by
  rcases hi with h|h <;> subst i <;> norm_num [r12X,r12bCoeffs,r12Weights] <;> ring

lemma r12_b_scale_min {N : ℝ} (hN : MajorRaw.Nmin≤N) (i : Fin 5) (hi : i=2 ∨ i=3) :
    4e22≤r12X N i := by
  rcases hi with h|h <;> subst i <;> norm_num [MajorRaw.Nmin,r12X,r12bCoeffs,r12Weights] at * <;> linarith

lemma r12_b_total (major : A17.R12Major) {N : ℝ} (hN : MajorRaw.Nmin≤N)
    (i : Fin 5) (hi : i=2 ∨ i=3) :
    (∫ α in Icc (0:ℝ) 1,‖r12S N i α‖^2)
      ≤ minorL2Scale N i*(log (r12X N i)+0.4) := by
  have hx := r12_b_scale_min hN i hi
  have hmod : r12bModuli i=12 := by rcases hi with h|h <;> subst i <;> rfl
  have hp : 0<r12bCoeffs i := by fin_cases i <;> decide
  unfold r12S
  rw [hmod,r12Eta,if_pos hi]
  refine (normalized_b_L2 major hx _ hp).trans_eq ?_
  unfold minorL2Scale
  have hn : 0<N := by linarith [show 0<MajorRaw.Nmin by norm_num [MajorRaw.Nmin]]
  have hxp : 0<r12X N i := by linarith
  have hpc : (0:ℝ)<r12bCoeffs i := by exact_mod_cast hp
  have hscale := r12_b_scale_eq (N:=N) i hi
  field_simp [L1_pos.ne',hxp.ne',hpc.ne',hn.ne']
  linear_combination (A17.B2*(log (r12X N i)+0.4))*hscale.symm


lemma actual_major_l2_delta (major : A17.R12Major) {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ))
    (i : Fin 5) (hi : i=2 ∨ i=3) :
    minorDelta i < (L1^2/((r12bCoeffs i:ℝ)*A17.B2))*arcL2 (fun A Q y=>arcActual N A Q y i) := by
  rcases hi with h|h <;> subst i
  · apply arc_major_delta3
    · intro Q hQ A hA
      exact arcActual_cont hN A Q 2
    · intro Q hQ A hA y hy
      have hh := r12S_pointwise major hN hQ A (abs_le.mpr hy) 2
      norm_num [arcActual,arcBMain,r12LocalMain,r12Hat,r12Eta,r12bModuli,r12bCoeffs,r12Weights,
        r12ErrorRat,A18.hat,mul_div_assoc] at hh ⊢
      exact hh
  · apply arc_major_delta4
    · intro Q hQ A hA
      exact arcActual_cont hN A Q 3
    · intro Q hQ A hA y hy
      have hh := r12S_pointwise major hN hQ A (abs_le.mpr hy) 3
      norm_num [arcActual,arcBMain,r12LocalMain,r12Hat,r12Eta,r12bModuli,r12bCoeffs,r12Weights,
        r12ErrorRat,A18.hat,mul_div_assoc] at hh ⊢
      exact hh

lemma actual_minor_l2 (major : A17.R12Major) {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ))
    (i : Fin 5) (hi : i=2 ∨ i=3) :
    (∫ α in minor N,‖r12S N i α‖^2) ≤
      minorL2Scale N i*(log (r12X N i)+0.4-minorDelta i) := by
  have hlarge : (10^14:ℝ)≤N := (show (10^14:ℝ)≤MajorRaw.Nmin by norm_num [MajorRaw.Nmin]).trans hN
  have hn : (0:ℝ)<N := by linarith
  have hb : 0<A17.B2 := by linarith [B2_lower]
  have hc : (0:ℝ)<r12bCoeffs i := by fin_cases i <;> norm_num [r12bCoeffs]
  let f := fun α : ℝ => ‖r12S N i α‖^2
  have hcont : Continuous f := (r12S_cont hN i).norm.pow 2
  have hper : Function.Periodic f 1 := by intro α; unfold f; rw [r12S_periodic N i α]
  have hsplit := circle_integral_split hlarge f hper (hcont.integrableOn_Icc (a:= -30/(N:ℝ)) (b:=1-30/(N:ℝ)))
  have hres := major_integral_rescale hlarge f (fun p _=>hcont.integrableOn_Icc)
  have hres' : (∫ α in Kourovka.Analytic.major N,f α)=(N:ℝ)⁻¹*arcL2 (fun A Q y=>arcActual N A Q y i) := by
    rw [hres,smul_eq_mul]; rfl
  have hd := actual_major_l2_delta major hN i hi
  have hs : 0<minorL2Scale N i := div_pos (mul_pos hc hb) (mul_pos (sq_pos_of_pos L1_pos) hn)
  have heq : minorL2Scale N i*(L1^2/((r12bCoeffs i:ℝ)*A17.B2))=(N:ℝ)⁻¹ := by
    unfold minorL2Scale
    field_simp [L1_pos.ne',hn.ne',hb.ne',hc.ne']
  have hmaj := mul_le_mul_of_nonneg_left hd.le hs.le
  rw [←mul_assoc,heq,←hres'] at hmaj
  have ht := r12_b_total major hN i hi
  change (∫ α in Icc (0:ℝ) 1,f α)≤_ at ht
  rw [hsplit] at ht
  unfold f at hmaj ht
  linarith only [hmaj,ht,show minorL2Scale N i*(log (r12X N i)+0.4-minorDelta i)=
    minorL2Scale N i*(log (r12X N i)+0.4)-minorL2Scale N i*minorDelta i by ring]

#print axioms r12_b_total
#print axioms actual_major_l2_delta
#print axioms actual_minor_l2
end Kourovka.Analytic
