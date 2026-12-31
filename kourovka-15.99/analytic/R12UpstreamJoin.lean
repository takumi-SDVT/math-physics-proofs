import Final
import R12Discharge
import TernaryGoldbach.Prelim.LambdaMu

open Real
open scoped ArithmeticFunction.vonMangoldt

/-- Exact definition-equality checks for the local transcribed A17 interface. -/
theorem r12_phi_eq : A17.phi = TernaryGoldbach.Helfgott.phi := rfl
theorem r12_b_eq : A17.b = TernaryGoldbach.MajorArcs.phiPos := rfl
theorem r12_e_eq : A17Local.e = TernaryGoldbach.e := rfl
theorem r12_raw_eq : A17.Raw.err932N = TernaryGoldbach.MajorArcs.err932N := rfl

theorem r12_schar_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ→ℂ) (β : ℝ) :
    A17.Schar χ a β = TernaryGoldbach.Schar χ a β := rfl

theorem r12_major_local : A17.R12Major := by
  exact TernaryGoldbach.MajorArcs.r12Major

theorem r12_nonprime_cumulative : ∀ y : ℝ, 0<y →
    (∑ n∈Finset.Icc 1 ⌊y⌋₊, if n.Prime then 0 else (Λ n:ℝ))≤1.4262*√y := by
  intro y hy
  letI : Fact TernaryGoldbach.PlattGRH := ⟨TernaryGoldbach.r12Platt⟩
  exact (TernaryGoldbach.Prelim.sum_vonMangoldt_nonprime_lt hy).le

#print axioms r12_phi_eq
#print axioms r12_b_eq
#print axioms r12_e_eq
#print axioms r12_raw_eq
#print axioms r12_schar_eq
#print axioms r12_major_local
#print axioms r12_nonprime_cumulative
