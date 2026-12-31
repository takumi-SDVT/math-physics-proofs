import Kourovka.Analytic.MajorRawJoin
import Kourovka.Analytic.MajorProductJoin
import Kourovka.Analytic.MajorCertExtremes

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set Real FourierTransform ReducedDenominator MajorDenominators
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
attribute [local irreducible] MajorDenominators.denoms

def r12X (N : ℝ) (i : Fin 5) : ℝ := N*r12Weights i/(r12bCoeffs i:ℝ)
def r12S (N : ℝ) (i : Fin 5) (α : ℝ) : ℂ :=
  A18.S (r12bModuli i) (r12Eta i) (r12X N i) ((r12bCoeffs i:ℝ)*α) / (L1*r12X N i:ℝ)

lemma r12_dmax {Q : ℕ} (hQ : Q∈denoms) (i : Fin 5) :
    A18.D (r12bModuli i) (r12bCoeffs i) Q ≤ MajorRaw.dmax i := by
  fin_cases i
  · exact (Finset.le_sup (s := denoms) (f := fun q => Nat.lcm MajorCert.M0 (q/q.gcd MajorCert.C0)) hQ).trans_eq MajorCert.max_d0
  · exact (Finset.le_sup (s := denoms) (f := fun q => Nat.lcm MajorCert.M1 (q/q.gcd MajorCert.C1)) hQ).trans_eq MajorCert.max_d1
  · exact (Finset.le_sup (s := denoms) (f := fun q => Nat.lcm MajorCert.M2 (q/q.gcd MajorCert.C2)) hQ).trans_eq MajorCert.max_d2
  · exact (Finset.le_sup (s := denoms) (f := fun q => Nat.lcm MajorCert.M3 (q/q.gcd MajorCert.C3)) hQ).trans_eq MajorCert.max_d3
  · exact (Finset.le_sup (s := denoms) (f := fun q => Nat.lcm MajorCert.M4 (q/q.gcd MajorCert.C4)) hQ).trans_eq MajorCert.max_d4

#print axioms r12_dmax

lemma r12_min_scale (i : Fin 5) :
    7e20 ≤ MajorRaw.Nmin * MajorRaw.w i / ((MajorRaw.c i:ℝ)*MajorRaw.sFactor i) := by
  fin_cases i <;> norm_num [MajorRaw.Nmin, MajorRaw.w, MajorRaw.c, MajorRaw.sFactor]

lemma r12_eps_eq (i : Fin 5) : MajorRaw.eps i = (r12ErrorRat i:ℝ) := by
  fin_cases i <;> norm_num [MajorRaw.eps,r12ErrorRat]

lemma r12X_lower {N : ℝ} (hN : MajorRaw.Nmin≤N) (i : Fin 5) : 7e20≤r12X N i := by
  have h := r12_min_scale i
  have hm : MajorRaw.Nmin*MajorRaw.w i/((MajorRaw.c i:ℝ)*MajorRaw.sFactor i) ≤ r12X N i := by
    have hN0 : 0≤MajorRaw.Nmin := by norm_num [MajorRaw.Nmin]
    fin_cases i <;> norm_num [MajorRaw.w,MajorRaw.c,MajorRaw.sFactor,r12X,r12Weights,r12bCoeffs] at * <;> linarith
  exact h.trans hm

lemma r12_T_bound {y : ℝ} (hy : |y|≤30) (i : Fin 5) :
    max (10*Real.pi*|r12Weights i*y|) 50≤500 := by
  have hw : 0≤r12Weights i ∧ r12Weights i≤0.25 := by fin_cases i <;> norm_num [r12Weights]
  rw [abs_mul,abs_of_nonneg hw.1]
  have hab : r12Weights i*|y|≤7.5 := by nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hy),mul_nonneg (sub_nonneg.mpr hw.2) (abs_nonneg y)]
  have hab0 : 0≤r12Weights i*|y| := mul_nonneg hw.1 (abs_nonneg _)
  have hpi : Real.pi≤4 := Real.pi_lt_four.le
  apply max_le
  · nlinarith [mul_nonneg (sub_nonneg.mpr hpi) hab0]
  · norm_num

theorem major_sE_le_eps {m d : ℕ} [NeZero m] [NeZero d] (h : m∣d)
    (i : Fin 5) (hd : d≤MajorRaw.dmax i) (β X δ : ℝ)
    (hs : MajorRaw.sFactor i=4) (hx : MajorRaw.Nmin*MajorRaw.w i/(MajorRaw.c i:ℝ)≤X)
    (hδ : |δ|≤30*MajorRaw.w i) :
    (∫ u in A18.I,A18.r u*A18.E h β 500 (X*u) (δ*u)) ≤ MajorRaw.eps i*(L1*X) := by
  have hmin := r12_min_scale i
  rw [hs] at hmin
  have hc : 0<(MajorRaw.c i:ℝ) := by fin_cases i <;> norm_num [MajorRaw.c]
  have hh : MajorRaw.Nmin*MajorRaw.w i/((MajorRaw.c i:ℝ)*4) ≤ X/4 := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hx (by norm_num)
  have hX : 0<X := by linarith
  have hInt : IntegrableOn A18.eta A18.I := by
    simpa using eta_moment_integrable 0
  calc
    _ ≤ ∫ u in A18.I,(MajorRaw.eps i*(L1*X))*A18.eta u := by
      apply integral_mono_ae (A18.weighted_int h β 500 δ hX) (hInt.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hu0 := A18.ip hu
      have hxu : X/4≤X*u := by nlinarith [hu.1]
      have hxx : MajorRaw.Nmin*MajorRaw.w i/((MajorRaw.c i:ℝ)*MajorRaw.sFactor i)≤X*u := by
        rw [hs]; exact hh.trans hxu
      have hdelt : |δ*u|≤30*MajorRaw.w i := by
        rw [abs_mul,abs_of_pos hu0]
        exact (mul_le_of_le_one_right (abs_nonneg δ) hu.2).trans hδ
      have hE := major_E_le_eps h i hd β (X*u) (δ*u) hxx (hmin.trans (hh.trans hxu)) hdelt
      calc
        _ ≤ A18.r u*(MajorRaw.eps i*(L1*(X*u))) := mul_le_mul_of_nonneg_left hE (A18.rb hu).1
        _ = _ := by unfold A18.r; field_simp <;> ring
    _ = _ := by rw [integral_const_mul,eta_mass,mul_one]

theorem r12S_pointwise (major : A17.R12Major) {N : ℝ} (hN : MajorRaw.Nmin≤N)
    {Q : ℕ} (hQ : Q∈denoms) (A : ℕ) {y : ℝ} (hy : |y|≤30) (i : Fin 5) :
    ‖r12S N i ((A:ℝ)/Q+y/N)-r12LocalMain A Q y i‖ ≤ (r12ErrorRat i:ℝ) := by
  have hq := (mem_denoms.mp hQ).1
  have hm : 0<r12bModuli i := by fin_cases i <;> decide
  have hc : 0<(r12bCoeffs i:ℝ) := by fin_cases i <;> norm_num [r12bCoeffs]
  have hw : 0<r12Weights i := by fin_cases i <;> norm_num [r12Weights]
  have hNmin : 0<MajorRaw.Nmin := by norm_num [MajorRaw.Nmin]
  have hN0 : 0<N := hNmin.trans_le hN
  have hx' := r12X_lower hN i
  have hx : 0<r12X N i := by linarith
  have hδ : |r12Weights i*y|≤30*MajorRaw.w i := by
    change |r12Weights i*y|≤30*r12Weights i
    rw [abs_mul, abs_of_pos hw]
    linarith [mul_le_mul_of_nonneg_left hy hw.le]
  have ht := r12_T_bound hy i
  have hd := r12_dmax hQ i
  have hX : MajorRaw.Nmin*MajorRaw.w i/(MajorRaw.c i:ℝ)≤r12X N i := by
    change MajorRaw.Nmin*r12Weights i/(r12bCoeffs i:ℝ)≤_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN hw.le) hc.le
  have hphase : (r12bCoeffs i:ℝ)*((A:ℝ)/Q+y/N) =
      (r12bCoeffs i:ℝ)*A/Q+(r12Weights i*y)/r12X N i := by
    unfold r12X
    field_simp
    <;> ring
  letI : NeZero (r12bModuli i) := ⟨hm.ne'⟩
  letI := A18.dpos (r12bModuli i) (r12bCoeffs i) Q hq
  let h : r12bModuli i∣A18.D (r12bModuli i) (r12bCoeffs i) Q := Nat.dvd_lcm_left _ _
  let β := (r12bCoeffs i:ℝ)*A/Q
  have hLX : 0<L1*r12X N i := mul_pos L1_pos hx
  rw [← r12_eps_eq]
  unfold r12S r12LocalMain r12Hat
  rw [hphase]
  by_cases hi : i=2 ∨ i=3
  · simp only [r12Eta,hi,if_true]
    have he := MajorActual.rationalB_normalized (m:=r12bModuli i) (c:=r12bCoeffs i) (A:=A) hm hq major
      (X:=r12X N i) (δ:=r12Weights i*y) (T:=500) (by linarith) ht
    have hs : MajorRaw.sFactor i=1 := by rcases hi with h|h <;> subst i <;> rfl
    have hxx : MajorRaw.Nmin*MajorRaw.w i/((MajorRaw.c i:ℝ)*MajorRaw.sFactor i)≤r12X N i := by
      simpa only [hs,mul_one] using hX
    have hE := major_E_le_eps h i hd β (r12X N i) (r12Weights i*y) hxx hx' hδ
    have hh := (div_le_iff₀ hLX).2 hE
    simpa only [A18.hat, mul_div_assoc] using he.trans hh
  · simp only [r12Eta,hi,if_false]
    have he := MajorActual.rationalS_normalized (m:=r12bModuli i) (c:=r12bCoeffs i) (A:=A) hm hq major
      (X:=r12X N i) (δ:=r12Weights i*y) (T:=500) (by linarith) ht
    have hs : MajorRaw.sFactor i=4 := by fin_cases i <;> simp_all [MajorRaw.sFactor]
    have hE := major_sE_le_eps h i hd β (r12X N i) (r12Weights i*y) hs hX hδ
    have hh := (div_le_iff₀ hLX).2 hE
    simpa only [mul_div_assoc] using he.trans hh

#print axioms major_sE_le_eps
#print axioms r12S_pointwise
end Kourovka.Analytic
