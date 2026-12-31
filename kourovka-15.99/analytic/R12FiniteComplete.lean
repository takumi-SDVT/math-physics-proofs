import R12FinalJoin
import FiniteG40

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory ReducedDenominator
set_option maxHeartbeats 1600000

theorem circle_gt_bad_of_minor_at (major : A17.R12Major) (hnp : A22.NonprimeCumulative)
    {k : ℕ} (hk : 2*10^24≤k)
    (hminor : (r12N k:ℝ)*‖∫ α in minor (r12N k),r12Circle (r12N k) α‖/mainLower < 0.976) :
    r12BadCount (r12N k) < (∫ α in Ioc (0:ℝ) 1,r12Circle (r12N k) α).re := by
  let N := r12N k
  have hN := r12N_ge_min hk
  have hn : (0:ℝ)<N := by linarith [show 0<MajorRaw.Nmin by norm_num [MajorRaw.Nmin]]
  have hN' : (10^14:ℝ)≤N := (by norm_num [MajorRaw.Nmin] : (10^14:ℝ)≤MajorRaw.Nmin).trans hN
  have hmaj := actual_major_lower major hN (r12N_modEq k)
  have hmin := (div_lt_iff₀ mainLower_pos).mp hminor
  have hm := (neg_le_abs ((∫ α in minor N,r12Circle N α).re)).trans (Complex.abs_re_le_norm _)
  have hminor' := mul_le_mul_of_nonneg_left hm hn.le
  have hbad := actual_bad_count_upper (N:=N) (show A22.Nmin≤r12N k by
    unfold A22.Nmin r12N
    omega) major hnp
  change (N:ℝ)/mainLower*r12BadCount N<0.00004 at hbad
  have hbad' : (N:ℝ)*r12BadCount N<0.00004*mainLower := by
    -- exact rearrangement of normalized count
    have he : (N:ℝ)/mainLower*r12BadCount N=((N:ℝ)*r12BadCount N)/mainLower := by ring
    rw [he] at hbad
    exact (div_lt_iff₀ mainLower_pos).mp hbad
  have hsplit := circle_integral_split hN' (r12Circle N) (r12Circle_periodic N)
    ((r12Circle_cont hN).integrableOn_Icc)
  rw [integral_Icc_eq_integral_Ioc] at hsplit
  rw [hsplit,Complex.add_re]
  apply lt_of_mul_lt_mul_left _ hn.le
  rw [mul_add]
  linarith only [hmaj,hmin,hminor',hbad',show (0.00004:ℝ)*mainLower < (0.9939-0.976)*mainLower by
    exact mul_lt_mul_of_pos_right (by norm_num) mainLower_pos]


/-- The actual finite analytic branch, using the exact original F5 inputs.
Only the verified-upstream-theorem adapters remain as explicit inputs. -/
theorem finite_analytic_statement (major : A17.R12Major) (hnp : A22.NonprimeCumulative)
    (ψ : Tool2.PsiInput) (pp : Tool2.PointwiseInput)
    {k : ℕ} (hk : 2*10^24≤k) (hkhi : k≤3*10^35) :
    ∃ a₁ a₂ a₃ a₄ a₅ : ℕ, Kourovka1599.F5Inputs a₁ a₂ a₃ a₄ a₅ ∧
    969*(4*a₁+1) + 152*(6*a₂+1) + 38*(12*a₃+1) +
    136*(12*a₄+1) + 204*(4*a₅+1) = 12*(k-9410)+1499 := by
  have hmin := finite_actual_minor_closed major ψ pp hk hkhi
  have hgt := circle_gt_bad_of_minor_at major hnp hk (hmin.trans (by norm_num))
  rw [actual_circle_count (r12N_ge_min hk),Complex.ofReal_re] at hgt
  obtain ⟨p,hv,hp⟩ := r12_good_of_count_gt_bad hgt
  exact r12Good_to_F5 hp hv

#print axioms circle_gt_bad_of_minor_at
#print axioms finite_analytic_statement
end Kourovka.Analytic
