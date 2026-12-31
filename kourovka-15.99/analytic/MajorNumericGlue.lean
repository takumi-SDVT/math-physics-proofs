import MinorRatio
import Kourovka.Analytic.MajorCertBounds
import Kourovka.Analytic.MajorCertJoin

noncomputable section
namespace Kourovka.Analytic
open scoped BigOperators
open ReducedDenominator MajorDenominators MajorCert
attribute [local irreducible] MajorDenominators.denoms
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

lemma absoluteUpper_eq_absup : absoluteUpper 1000=MajorCert.absup := by
  unfold absoluteUpper MajorCert.absup SingularProduct.loss SingularProduct.telescoper MajorCert.tail1000
  have hc : cutoffPrimes 1000=MajorCert.primes1000 := by
    ext p
    simp only [cutoffPrimes,MajorCert.primes1000,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨hr,hp,h5,h17,h19⟩
      exact ⟨⟨h5,by omega⟩,hp,h17,h19⟩
    · rintro ⟨⟨h5,h1000⟩,hp,h17,h19⟩
      exact ⟨by omega,hp,h5,h17,h19⟩
  rw [hc]
  all_goals norm_num

lemma absMass_term_eq {Q : ℕ} (hQ : 0<Q) : absoluteMass Q=MajorCert.absMTerm Q := by
  unfold absoluteMass MajorCert.absMTerm
  have h (i : Fin 5) : normCoeffRat (r12bModuli i) (r12bCoeffs i) Q=
    MajorCert.cj Q (r12bCoeffs i) (r12bModuli i) := normCoeffRat_eq_cj (by fin_cases i <;> decide) hQ
  simp_rw [h]
  simp [Fin.prod_univ_succ,r12bCoeffs,r12bModuli,MajorCert.C0,MajorCert.C1,MajorCert.C2,MajorCert.C3,MajorCert.C4,
    MajorCert.M0,MajorCert.M1,MajorCert.M2,MajorCert.M3,MajorCert.M4]
  simp [hQ.ne']
  ring

lemma sumAbsMass_eq : (∑ Q∈denoms,absoluteMass Q)=MajorCert.absM := by
  unfold MajorCert.absM
  exact Finset.sum_congr rfl (fun Q hQ=>absMass_term_eq (mem_denoms.mp hQ).1)

lemma errorMass_term_eq {Q : ℕ} (hQ : 0<Q) :
    (Q.totient:ℚ)*r12ErrorMass Q=MajorCert.errTerm Q := by
  unfold r12ErrorMass MajorCert.errTerm
  have h (i : Fin 5) : normCoeffRat (r12bModuli i) (r12bCoeffs i) Q=
    MajorCert.cj Q (r12bCoeffs i) (r12bModuli i) := normCoeffRat_eq_cj (by fin_cases i <;> decide) hQ
  simp_rw [h]
  simp [Fin.prod_univ_succ,r12bCoeffs,r12bModuli,r12ErrorRat,MajorCert.C0,MajorCert.C1,MajorCert.C2,MajorCert.C3,MajorCert.C4,
    MajorCert.M0,MajorCert.M1,MajorCert.M2,MajorCert.M3,MajorCert.M4,MajorCert.e0,MajorCert.e1,MajorCert.e2,MajorCert.e3,MajorCert.e4]
  simp [hQ.ne']
  ring

lemma majorProductErr_norm : (r12MajorProductErr:ℝ)/mainLower<0.006072 := by
  have h : (∑ Q∈denoms,Q.totient*r12ErrorMass Q)=errSum := by
    unfold errSum
    exact Finset.sum_congr rfl fun Q hQ=>errorMass_term_eq (mem_denoms.mp hQ).1
  unfold r12MajorProductErr
  rw [h]
  have he : (((errNorm:ℚ):ℝ))=(60*(errSum:ℝ))/mainLower := by
    unfold errNorm Smin Jmin mainLower
    push_cast
    ring
  have hh : (((errNorm:ℚ):ℝ)) < ((6072/1000000:ℚ):ℝ) := Rat.cast_lt.mpr err_norm_lt
  rw [he] at hh
  push_cast at ⊢
  norm_num at hh ⊢
  exact hh

lemma absMass_total_le_one : (∑' Q,(absoluteMass Q:ℝ))≤1 := by
  have h := absoluteMass_tsum_upper 1000 (by norm_num)
  rw [absoluteUpper_eq_absup] at h
  apply h.trans
  have h' := absup_le
  norm_num [K_prod,tail1000] at h'
  exact_mod_cast h'.trans (by norm_num)

lemma absMass_tail_norm :
    (∑' Q,if Q∈denoms then 0 else (absoluteMass Q:ℝ))*4/mainLower<6e-7 := by
  have h := absoluteMass_tail_upper denoms 1000 (by norm_num)
  rw [absoluteUpper_eq_absup,sumAbsMass_eq] at h
  have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤4)) mainLower_pos.le
  refine h'.trans_lt ?_
  have hh : ((((absup-absM)*4/(Smin*Jmin):ℚ):ℝ)) < ((6/10000000:ℚ):ℝ) := Rat.cast_lt.mpr tail_comparison_lt
  convert hh using 1
  all_goals try push_cast
  all_goals try unfold Smin Jmin mainLower
  all_goals norm_num

#print axioms majorProductErr_norm
#print axioms absMass_total_le_one
#print axioms absMass_tail_norm
end Kourovka.Analytic
