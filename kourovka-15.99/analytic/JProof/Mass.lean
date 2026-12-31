import JProof.Regular
open Real MeasureTheory Set
noncomputable section
namespace Cert
def U (j : ℕ) : ℝ := (100+j:ℝ)/400
def F1 (u : ℝ) := 2 * log (4*u)^2
def F2 (u : ℝ) := 4 * log 2 ^ 2 - 2 * log u ^ 2
def F (u : ℝ) := if u ≤ 1/2 then F1 u else F2 u

theorem f1deriv (u : ℝ) (hu : u ∈ Icc (1/4:ℝ) (1/2)) :
    HasDerivAt F1 (mass u) u := by
  obtain ⟨a,b⟩ := hu
  have up : 0 < u := by linarith
  have hm : mass u = 4 * log (4*u) / u := by
    rw [mass,clip,max_eq_right a,etaFormula,left,right,max_eq_left b,
      min_eq_right (by linarith),max_eq_right (by linarith)]
    ring_nf
  rw [hm]
  have h := ((((hasDerivAt_id' u).const_mul (4:ℝ)).log (by positivity)).pow 2).const_mul (2:ℝ)
  convert h using 1 <;> first | rfl | (field_simp; ring)

theorem f2deriv (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) 1) :
    HasDerivAt F2 (mass u) u := by
  obtain ⟨a,b⟩ := hu
  have up : 0 < u := by linarith
  have hm : mass u = 4 * (-log u) / u := by
    rw [mass,clip,max_eq_right (by linarith),etaFormula,left,right,max_eq_right a,
      min_eq_left (by linarith),max_eq_right b,one_div,log_inv]
  rw [hm]
  have h := (((hasDerivAt_log up.ne').pow 2).const_mul (2:ℝ)).const_sub (4*log 2^2)
  convert h using 1 <;> first | rfl | (field_simp; ring)
theorem F_left {u : ℝ} (h : u ≤ 1/2) : F u = F1 u := ite_eq_left h
theorem F_right {u : ℝ} (h : 1/2 ≤ u) : F u = F2 u := by
  rcases h.eq_or_lt with e|e
  · rw [← e, F_left le_rfl,F1,F2,show (4:ℝ)*(1/2)=2 by norm_num,one_div,log_inv]
    ring
  exact ite_eq_right (not_le.mpr e)

theorem Upos (j : ℕ) : 0 < U j := by unfold U; positivity
theorem Uinc (j : ℕ) : U j ≤ U (j+1) := by unfold U; push_cast; linarith
theorem Ulo (j : ℕ) : 1/4 ≤ U j := by unfold U; linarith [Nat.cast_nonneg (α:=ℝ) j]
theorem Uhi {j : ℕ} (h : j ≤ 300) : U j ≤ 1 := by
  have : (j:ℝ) ≤ 300 := by exact_mod_cast h
  unfold U; linarith
theorem Umid {j : ℕ} : U j ≤ 1/2 ↔ j ≤ 100 := by
  rw [show j ≤ 100 ↔ (j:ℝ) ≤ 100 by norm_cast]
  unfold U
  constructor <;> intro <;> linarith

theorem mass_exact (j : ℕ) (hj : j < 300) :
    (∫ u in U j..U (j+1), mass u) = F (U (j+1)) - F (U j) := by
  by_cases h : j < 100
  · have a := Umid.mpr (show j+1 ≤ 100 by omega)
    rw [F_left a,F_left ((Uinc j).trans a)]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (mc.intervalIntegrable _ _)
    intro u hu
    rw [uIcc_of_le (Uinc j)] at hu
    exact f1deriv u ⟨(Ulo j).trans hu.1,hu.2.trans a⟩
  have a : 1/2 ≤ U j := by
    have : (100:ℝ) ≤ j := by exact_mod_cast le_of_not_gt h
    unfold U; linarith
  rw [F_right (a.trans (Uinc j)),F_right a]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (mc.intervalIntegrable _ _)
  intro u hu
  rw [uIcc_of_le (Uinc j)] at hu
  exact f2deriv u ⟨a.trans hu.1,hu.2.trans (Uhi hj)⟩
#print axioms mass_exact
end Cert
