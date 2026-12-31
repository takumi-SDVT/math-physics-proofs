import R12UpstreamJoin
import Tool2Pointwise
import Tool2Trivial

-- Candidate exact adapter for the already completed TG/GRH closure.
-- It must be checked in that fixed environment; not a local proof claim.
open scoped ArithmeticFunction.vonMangoldt
open Kourovka.Analytic
open Kourovka.Analytic.Tool2

theorem r12_eta2_eq : eta2Local = TernaryGoldbach.Helfgott.eta2 := rfl

theorem r12_ordinary_S_eq (f : ℝ→ℝ) (x α : ℝ) :
    A18.S 1 f x α = TernaryGoldbach.Helfgott.S f x α := by
  unfold A18.S TernaryGoldbach.Helfgott.S
  simp_rw [term_one,r12_e_eq]

theorem r12_approx2_eq : Tool2.Approx2 = TernaryGoldbach.MinorArcs.Approx2 := rfl

theorem r12_R_eq : Tool2.R = TernaryGoldbach.MinorArcs.R := rfl
theorem r12_L_eq : Tool2.L = TernaryGoldbach.MinorArcs.L := rfl

theorem r12_pointwise_local : Tool2.PointwiseInput := by
  unfold Tool2.PointwiseInput
  intro α x δ a q hx h
  rw [r12_approx2_eq] at h
  simp only [r12_R_eq,r12_L_eq,r12_ordinary_S_eq,r12_eta2_eq]
  exact TernaryGoldbach.MinorArcs.r12Pointwise hx h

theorem r12_psi_local : Tool2.PsiInput := by
  intro n
  letI : Fact TernaryGoldbach.PlattGRH := ⟨TernaryGoldbach.r12Platt⟩
  exact TernaryGoldbach.Prelim.psiN_le n

#print axioms r12_eta2_eq
#print axioms r12_ordinary_S_eq
#print axioms r12_approx2_eq
#print axioms r12_R_eq
#print axioms r12_L_eq
#print axioms r12_pointwise_local
#print axioms r12_psi_local
