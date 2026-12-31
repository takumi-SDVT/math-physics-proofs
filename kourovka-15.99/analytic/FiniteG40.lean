import G40.PointBoundMono
import Tool2FiniteJoin
open Kourovka.Analytic.Tool2 Kourovka.Analytic Real Set MeasureTheory ReducedDenominator
theorem point_window : PointWindowInput := by
  intro L L' lo hi t hL hlo hlt hth
  have h := G40.pointBound_antitone_logXlo hL (hlo.trans hlt)
  rcases G40.pointBound_le_tlo_or_jump hlo hlt hth (logXlo:=L) with p | ⟨m,hm1,hm2,p⟩
  · exact Or.inl (h.trans p)
  · exact Or.inr ⟨m,hm1,hm2,h.trans p⟩
theorem finite_actual_minor_closed (major : A17.R12Major) (ψ : PsiInput) (pp : PointwiseInput)
    {k : ℕ} (hk : 2*10^24≤k) (hkhi : k≤3*10^35) :
    (r12N k:ℝ)*‖∫ α in minor (r12N k),r12Circle (r12N k) α‖/mainLower < 0.962411 :=
  finite_actual_minor major ψ pp point_window hk hkhi
#print axioms point_window
#print axioms finite_actual_minor_closed
#print axioms G40.pointBound_eq_constZ
#print axioms G40.DFLOOR_gt_26
#print axioms G40.u_gt_939
#print axioms G40.r12b_logderiv_lt_0323
#print axioms G40.mainTerm_clamped_antitoneOn
#print axioms G40.mainTerm_unclamped_antitoneOn
#print axioms G40.mainTerm_full_antitoneOn
#print axioms G40.L_div_t_antitoneOn
#print axioms G40.pointBoundConstZ_antitoneOn_t
#print axioms G40.pointBoundConstZ_antitone_logXlo
#print axioms G40.pointBound_antitone_logXlo
#print axioms G40.pointBoundConstZ_mono_z
#print axioms G40.one_le_z
#print axioms G40.z_eq_of_no_jump
#print axioms G40.pointBound_le_tlo_or_jump
#print axioms G40.pointBound_add_le_fold_max
#print axioms G40.tLower_ge_2999
#print axioms G40.min_pointBound_le_branchBinBound
#print axioms G40.min_pointBoundConstZ_le_branchBinBound