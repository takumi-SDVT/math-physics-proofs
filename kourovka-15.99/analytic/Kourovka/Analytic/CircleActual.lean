import Kourovka.Analytic.CircleSums
import Kourovka.Analytic.MajorPointwise
import Kourovka.Analytic.MajorCircle
import Kourovka.Analytic.JActualLower
import Kourovka.Analytic.MajorIntegralError
import Kourovka.Analytic.MajorL2Arcs

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set ReducedDenominator MajorDenominators FourierTransform A17Local
open scoped BigOperators
attribute [local irreducible] MajorDenominators.denoms
set_option maxRecDepth 5000

theorem r12S_cont {N : ℝ} (hN : MajorRaw.Nmin≤N) (i : Fin 5) :
    Continuous (r12S N i) := by
  have hx : 0<r12X N i := by linarith [r12X_lower hN i]
  have hnorm : Summable fun n => ‖A18.term (r12bModuli i) (r12Eta i) (r12X N i) 0 n‖ := by
    by_cases hi : i=2 ∨ i=3
    · simpa only [r12Eta,hi,if_true] using b_norm_sum (r12bModuli i) hx
    · simpa only [r12Eta,hi,if_false] using s_norm_sum (r12bModuli i) hx
  unfold r12S
  exact ((sum_continuous _ _ _ hnorm).comp (continuous_const.mul continuous_id)).div_const _

theorem r12S_periodic (N : ℝ) (i : Fin 5) : Function.Periodic (r12S N i) 1 := by
  intro α
  unfold r12S
  exact congrArg (fun z : ℂ => z/(L1*r12X N i:ℝ))
    (scaled_sum_periodic (r12bModuli i) (r12bCoeffs i) (r12Eta i) (r12X N i) α)

def r12Circle (N : ℕ) (α : ℝ) : ℂ :=
  e (-(N:ℝ)*α)*∏ i,r12S N i α

theorem r12Circle_cont {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ)) : Continuous (r12Circle N) := by
  unfold r12Circle
  exact (continuous_e.comp (continuous_const.mul continuous_id)).mul
    (continuous_finsetProd _ (fun i _ => r12S_cont hN i))

theorem r12Circle_periodic (N : ℕ) : Function.Periodic (r12Circle N) 1 := by
  intro α
  unfold r12Circle
  have hn : e (-(N:ℝ))=1 := by
    have h := e_add (N:ℝ) (-(N:ℝ))
    simpa [e_nat,e_zero] using h.symm
  rw [show -(N:ℝ)*(α+1) = -(N:ℝ)*α+ -(N:ℝ) by ring,e_add,hn,mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact r12S_periodic N i α

theorem r12Hat_cont (i : Fin 5) : Continuous (r12Hat i) := by
  have h : Integrable (fun t => (r12Eta i t:ℂ)) := by
    by_cases hi : i=2 ∨ i=3
    · simpa only [r12Eta,hi,if_true] using A18.bi
    · simpa only [r12Eta,hi,if_false] using actual_s_integrable
  have hf := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h
  unfold r12Hat
  exact (hf.comp (continuous_const.mul continuous_id).neg).div_const _

theorem r12LocalMain_cont (A Q : ℕ) (i : Fin 5) :
    Continuous (fun y => r12LocalMain A Q y i) :=
  continuous_const.mul (r12Hat_cont i)

def arcActual (N : ℕ) (A Q : ℕ) (y : ℝ) (i : Fin 5) : ℂ :=
  r12S N i ((A:ℝ)/Q+y/N)

def arcTwist (N : ℕ) (A Q : ℕ) (y : ℝ) : ℂ :=
  e (-(N:ℝ)*((A:ℝ)/Q+y/N))

def majorMain (N : ℕ) : ℂ :=
  ∑ Q∈denoms,∑ A∈reducedNumerators Q,∫ y in Icc (-30:ℝ) 30,
    arcTwist N A Q y * ∏ i,r12LocalMain A Q y i

theorem arcActual_cont {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ)) (A Q : ℕ) (i : Fin 5) :
    Continuous (fun y => arcActual N A Q y i) := by
  unfold arcActual
  exact (r12S_cont hN i).comp (continuous_const.add (continuous_id.div_const _))

theorem arcTwist_cont (N A Q : ℕ) : Continuous (arcTwist N A Q) := by
  unfold arcTwist
  exact continuous_e.comp (continuous_const.mul (continuous_const.add (continuous_id.div_const _)))

theorem actual_major_error (majorInput : A17.R12Major) {N : ℕ}
    (hN : MajorRaw.Nmin≤(N:ℝ)) :
    ‖(N:ℂ)*(∫ α in major N,r12Circle N α)-majorMain N‖ ≤ (r12MajorProductErr:ℝ) := by
  have hlarge : (10:ℝ)^14≤N := by
    have h : (10:ℝ)^14≤MajorRaw.Nmin := by norm_num [MajorRaw.Nmin]
    exact h.trans hN
  have hNpos : (0:ℝ)<N := by linarith
  have hint Q (hQ : Q∈denoms) A (hA : A∈reducedNumerators Q) :
      IntegrableOn (fun y => arcTwist N A Q y *
        ((∏ i,arcActual N A Q y i) - ∏ i,r12LocalMain A Q y i)) (Icc (-30:ℝ) 30) :=
    ((arcTwist_cont N A Q).mul ((continuous_finsetProd _ fun i _ => arcActual_cont hN A Q i).sub
      (continuous_finsetProd _ fun i _ => r12LocalMain_cont A Q i))).integrableOn_Icc
  have hf := r12_major_integral_error (arcActual N) (arcTwist N)
    (fun Q hQ A _ y hy i => r12S_pointwise majorInput hN hQ A (abs_le.mpr hy) i)
    (fun A Q y => norm_e _) hint
  have hres := major_integral_rescale hlarge (r12Circle N)
    (fun p _ => (r12Circle_cont hN).integrableOn_Icc)
  rw [hres,Complex.real_smul]
  have hn : (N:ℂ)≠0 := by exact_mod_cast (show 0<N by exact_mod_cast hNpos).ne'
  rw [Complex.ofReal_inv,Complex.ofReal_natCast,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  unfold majorMain
  have hh (Q A : ℕ) :
      (∫ y in Icc (-30:ℝ) 30,r12Circle N ((A:ℝ)/Q+y/N)) -
      (∫ y in Icc (-30:ℝ) 30,arcTwist N A Q y*∏ i,r12LocalMain A Q y i) =
      ∫ y in Icc (-30:ℝ) 30,arcTwist N A Q y *
        ((∏ i,arcActual N A Q y i) - ∏ i,r12LocalMain A Q y i) := by
    have h1 : IntegrableOn (fun y : ℝ => r12Circle N ((A:ℝ)/Q+y/N)) (Icc (-30:ℝ) 30) :=
      ((r12Circle_cont hN).comp (continuous_const.add (continuous_id.div_const _))).integrableOn_Icc
    have h2 : IntegrableOn (fun y : ℝ => arcTwist N A Q y*∏ i,r12LocalMain A Q y i) (Icc (-30:ℝ) 30) :=
      ((arcTwist_cont N A Q).mul (continuous_finsetProd _ fun i _ => r12LocalMain_cont A Q i)).integrableOn_Icc
    rw [← integral_sub h1 h2]
    apply integral_congr_ae
    filter_upwards with y
    simp only [r12Circle,arcTwist,arcActual,mul_sub]
  simp_rw [← Finset.sum_sub_distrib,hh]
  exact hf

#print axioms actual_major_error
#print axioms r12Circle_periodic
end Kourovka.Analytic
