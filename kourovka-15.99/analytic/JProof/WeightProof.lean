import JProof.LogProof
import JProof.Mass
open Real MeasureTheory
noncomputable section
namespace Cert
theorem arg_left (j : ℕ) (h : j ≤ 100) : arg j = 4*U j := by
  simp only [arg,numer,denom,h,ite_true,U]
  push_cast; ring
theorem arg_right (j : ℕ) (h : 100 < j) : arg j = (U j)⁻¹ := by
  simp only [arg,numer,denom,not_le.mpr h,ite_false,U]
  push_cast
  rw [inv_div]
theorem arg100 : arg 100 = 2 := by rw [arg_left _ le_rfl]; norm_num [U]

theorem log_sq (j : ℕ) (h : j ≤ 300) :
    (digit LL j : ℝ)^2 / T^2 ≤ log (arg j)^2 ∧
    log (arg j)^2 ≤ (digit UU j : ℝ)^2/T^2 := by
  obtain ⟨l,r⟩ := log_bounds j h
  have z : 0 ≤ (digit LL j : ℝ)/T := by positivity
  rw [← div_pow,← div_pow]
  exact ⟨pow_le_pow_left₀ z l _,pow_le_pow_left₀ (z.trans l) r _⟩

theorem f_nonneg (j : ℕ) (h : j ≤ 300) : 0 ≤ F (U j) := by
  induction j with
  | zero => rw [F_left (Umid.mpr (by decide)),F1]; positivity
  | succ j ih =>
    have q := intervalIntegral.integral_nonneg (μ:=volume) (f:=mass) (Uinc j) (fun u _ => mp u)
    rw [mass_exact _ h] at q
    exact (ih (by omega)).trans (sub_nonneg.mp q)

theorem f_bounds (j : ℕ) (h : j ≤ 300) :
    (fl j : ℝ)/T^2 ≤ F (U j) ∧ F (U j) ≤ (fh j : ℝ)/T^2 := by
  obtain ⟨l,r⟩ := log_sq j h
  by_cases hj : j ≤ 100
  · rw [arg_left j hj] at l r
    rw [F_left (Umid.mpr hj),F1,fl,fh,ite_eq_left hj,ite_eq_left hj]
    push_cast
    rw [mul_div_assoc,mul_div_assoc]
    constructor <;> linarith
  have hm := log_sq 100 (by decide)
  rw [arg100] at hm
  rw [arg_right j (by omega), log_inv,neg_sq] at l r
  have he : F (U j) = 4 * log 2 ^ 2 - 2 * log (arg j) ^ 2 := by
    rw [F_right (le_of_not_ge (mt Umid.mp hj)),arg_right j (by omega),log_inv,neg_sq,F2]
  rw [arg_right j (by omega), log_inv,neg_sq] at he
  constructor
  · rw [fl,ite_eq_right hj]
    by_cases e : 2 * digit UU j ^ 2 ≤ 4 * digit LL 100 ^ 2
    · rw [Nat.cast_sub e,he]
      push_cast
      rw [sub_div,mul_div_assoc,mul_div_assoc]
      linarith [hm.1]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge e),Nat.cast_zero,zero_div]
    exact f_nonneg j h
  rw [fh,ite_eq_right hj,he]
  have cast (a b : ℕ) : (a:ℝ)-b ≤ ((a-b : ℕ):ℝ) := by
    rcases le_total b a with e|e
    · rw [Nat.cast_sub e]
    exact le_trans (sub_nonpos.mpr (by exact_mod_cast e)) (by positivity)
  apply le_trans _ (div_le_div_of_nonneg_right (cast _ _) (sq_nonneg _))
  push_cast
  rw [sub_div,mul_div_assoc,mul_div_assoc]
  linarith [hm.2]

theorem mass_lower (j : ℕ) (hj : j < 300) :
    (digit W j : ℝ)/P ≤ ∫ u in U j..U (j+1), mass u := by
  rw [mass_exact _ hj]
  have e := batch_spec weightsOK (Nat.zero_le j) (by omega)
  rw [weightTest,decide_eq_true_eq] at e
  have e' : (digit W j:ℝ) * T^2 + P * (fh j:ℝ) ≤ (P:ℝ) * fl (j+1) := by exact_mod_cast e
  have h : (digit W j:ℝ)/P ≤ (fl (j+1):ℝ)/T^2 - (fh j:ℝ)/T^2 := by
    have a := tp
    have b := Ppos
    rw [← sub_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact le_trans h (sub_le_sub (f_bounds _ hj).1 (f_bounds _ hj.le).2)
#print axioms mass_lower
end Cert
