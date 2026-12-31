import Tool1Cap
import BadPowerMass

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory A17 A18 Real FourierTransform Finset
open scoped ArithmeticFunction.vonMangoldt

lemma b_total_at_zero (major : A17.R12Major) {X : ℝ} (hx : Tool1Raw.Xmin≤X) :
    ‖A18.S 1 A17.b X 0‖≤1.01*L1*X := by
  letI : NeZero (1:ℕ) := ⟨by decide⟩
  have hp : 0<Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
  have xp := hp.trans_le hx
  have he := actual_b_tool1_error (q:=1) (δ:=0) major (by decide) 0 (by decide) hx (by norm_num)
  let M : ℂ := X*A18.C (one_dvd 1) 0*A18.hat 0
  have hh := normHatB_le_one 0
  have hF : ‖A18.hat 0‖≤L1 := by
    unfold normHatB at hh
    simpa [A18.hat] using (div_le_iff₀ L1_pos).mp hh
  have hc := G34.norm_C_phase_le (q:=1) (one_dvd 1) (a:=0) (by decide)
  have hc1 : ‖A18.C (one_dvd 1) 0‖≤1 := by norm_num at hc ⊢; exact hc
  have hm : ‖M‖≤L1*X := by
    unfold M
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp]
    calc
      _ ≤ X*1*L1 := mul_le_mul (mul_le_mul_of_nonneg_left hc1 xp.le) hF (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have he' : ‖A18.S 1 A17.b X 0-M‖≤0.000099*L1*X := by simpa [M,L1] using he
  calc
    _ = ‖(A18.S 1 A17.b X 0-M)+M‖ := by congr 1; ring
    _ ≤ ‖A18.S 1 A17.b X 0-M‖+‖M‖ := norm_add_le _ _
    _ ≤ _ := by have h := add_le_add he' hm; nlinarith [mul_nonneg L1_pos.le xp.le]

lemma s_total_at_zero (major : A17.R12Major) {X : ℝ} (hx : 4*Tool1Raw.Xmin≤X) :
    ‖A18.S 1 A18.s X 0‖≤1.01*L1*X := by
  letI : NeZero (1:ℕ) := ⟨by decide⟩
  have hp : 0<Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
  have xp : 0<X := by linarith
  have he := actual_s_tool1_error (q:=1) (δ:=0) major (by decide) 0 (by decide) hx (by norm_num)
  let M : ℂ := X*A18.C (one_dvd 1) 0*𝓕 (fun t=>(A18.s t:ℂ)) 0
  have hh := normHatS_le_one 0
  have hF : ‖𝓕 (fun t=>(A18.s t:ℂ)) 0‖≤L1 := by
    unfold normHatS at hh
    simpa using (div_le_iff₀ L1_pos).mp hh
  have hc := G34.norm_C_phase_le (q:=1) (one_dvd 1) (a:=0) (by decide)
  have hc1 : ‖A18.C (one_dvd 1) 0‖≤1 := by norm_num at hc ⊢; exact hc
  have hm : ‖M‖≤L1*X := by
    unfold M
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp]
    calc
      _ ≤ X*1*L1 := mul_le_mul (mul_le_mul_of_nonneg_left hc1 xp.le) hF (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have he' : ‖A18.S 1 A18.s X 0-M‖≤0.000099*L1*X := by simpa [M,L1] using he
  calc
    _ = ‖(A18.S 1 A18.s X 0-M)+M‖ := by congr 1; ring
    _ ≤ ‖A18.S 1 A18.s X 0-M‖+‖M‖ := norm_add_le _ _
    _ ≤ _ := by have h := add_le_add he' hm; nlinarith [mul_nonneg L1_pos.le xp.le]

lemma term_one_zero (f : ℝ→ℝ) (X : ℝ) (n : ℕ) :
    A18.term 1 f X 0 n=((Λ n*f (n/X):ℝ):ℂ) := by
  have hz : (n:ZMod 1)=1 := Subsingleton.elim _ _
  simp [A18.term,hz,A17Local.e]

lemma finite_total_le (R : Finset ℕ) (f : ℝ→ℝ) (X : ℝ)
    (hf : ∀ t,0≤f t) (hs : Summable (A18.term 1 f X 0)) :
    (∑ n∈R,Λ n*f (n/X))≤‖A18.S 1 f X 0‖ := by
  have hnn (n : ℕ) : 0≤Λ n*f (n/X) := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hf _)
  have he (n : ℕ) : ‖A18.term 1 f X 0 n‖=Λ n*f (n/X) := by
    rw [term_one_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnn n)]
  have hr : Summable (fun n : ℕ=>Λ n*f (n/X)) := by
    have hsn := hs.norm
    simpa only [he] using hsn
  have hS : A18.S 1 f X 0=((∑' n : ℕ,Λ n*f (n/X):ℝ):ℂ) := by
    unfold A18.S
    simp_rw [term_one_zero]
    exact (Complex.ofReal_tsum _).symm
  rw [hS,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg hnn)]
  exact hr.sum_le_tsum R (fun n _=>hnn n)

theorem finite_b_total (major : A17.R12Major) (R : Finset ℕ) {X : ℝ}
    (hx : Tool1Raw.Xmin≤X) : (∑ n∈R,Λ n*A17.b (n/X))≤1.01*L1*X := by
  have hp : 0<Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
  have xp := hp.trans_le hx
  exact (finite_total_le R _ X grid_b_nonneg
    ((A18.sw xp).of_norm_bounded (A18.tn xp 1 0))).trans (b_total_at_zero major hx)

theorem finite_s_total (major : A17.R12Major) (R : Finset ℕ) {X : ℝ}
    (hx : 4*Tool1Raw.Xmin≤X) : (∑ n∈R,Λ n*A18.s (n/X))≤1.01*L1*X := by
  have hp : 0<Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
  have xp : 0<X := by linarith
  have hs (v : ℝ) : 0≤A18.s v := by
    rw [A18.s_eq]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact mul_nonneg (A18.rb hu).1 (grid_b_nonneg _)
  exact (finite_total_le R _ X hs (A18.absS 1 0 xp)).trans (s_total_at_zero major hx)
#print axioms finite_b_total
#print axioms finite_s_total
end Kourovka.Analytic

namespace A22
open Real Finset Kourovka.Analytic
open scoped ArithmeticFunction.vonMangoldt

theorem actual_total_estimate {N : ℕ} {W : Weights} (hn : Nmin≤N)
    (hW : RowFormula N W) (major : A17.R12Major) (i : I) :
    (∑ n∈R N,W i n)≤1.01 := by
  obtain ⟨t,hs⟩ := scale_exists (by exact_mod_cast hn : (Nmin:ℝ)≤N)
  have hx := hs.xpI i
  have hd := mul_pos Lpos hx
  have hX (i : I) : 4*Tool1Raw.Xmin≤X N i := by
    have hr : (Nmin:ℝ)≤N := by exact_mod_cast hn
    have hmin : 4*Tool1Raw.Xmin≤X Nmin i := by
      fin_cases i <;> norm_num [X,w,c,Nmin,Tool1Raw.Xmin]
    have hmon : X Nmin i≤X N i := by
      unfold X
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (data i).2.1.le) (data i).1.le
    exact hmin.trans hmon
  calc
    _ ≤ ∑ n∈R N,Λ n*rowEta i (n/X N i)/(L*X N i) := by
      apply sum_le_sum
      intro n hn
      rw [hW i n]
      split
      · rfl
      · exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (rowEta_nonneg _ _)) hd.le
    _ = (∑ n∈R N,Λ n*rowEta i (n/X N i))/(L*X N i) := by rw [sum_div]
    _ ≤ (1.01*L*X N i)/(L*X N i) := by
      apply div_le_div_of_nonneg_right _ hd.le
      have hd' : Tool1Raw.Xmin≤X N i := by
        have hp : 0<Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
        linarith [hX i]
      fin_cases i
      · exact finite_s_total major (R N) (hX _)
      · exact finite_s_total major (R N) (hX _)
      · exact finite_b_total major (R N) hd'
      · exact finite_b_total major (R N) hd'
      · exact finite_s_total major (R N) (hX _)
    _ = _ := by field_simp [hd.ne',Lpos.ne',hx.ne']
#print axioms actual_total_estimate
end A22
