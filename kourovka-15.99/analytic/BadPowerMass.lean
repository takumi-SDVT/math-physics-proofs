import PrimePowerMellin
import BadProgressionGrid

noncomputable section
namespace A22
open Real Finset Set Kourovka.Analytic
open scoped ArithmeticFunction.vonMangoldt

/-- Exact interface of TG `sum_vonMangoldt_nonprime_lt` (weakened to ≤). -/
def NonprimeCumulative : Prop :=
  ∀ y : ℝ,0<y →
    (∑ n∈Finset.Icc 1 ⌊y⌋₊,if n.Prime then 0 else (Λ n:ℝ))≤1.4262*√y

def nzWeight (n : ℕ) : ℝ := if n.Prime then 0 else Λ n
lemma nzWeight_nonneg (n : ℕ) : 0≤nzWeight n := by
  unfold nzWeight
  split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

lemma nonprime_finite (h : NonprimeCumulative) (R : Finset ℕ) {y : ℝ} (hy : 0<y) :
    (∑ n∈R.filter (fun n : ℕ=>(n:ℝ)≤y),nzWeight n)≤1.4262*√y := by
  classical
  let B := R.filter (fun n : ℕ=>(n:ℝ)≤y)
  have hsub : B.erase 0⊆Finset.Icc 1 ⌊y⌋₊ := by
    intro n hn
    obtain ⟨hn0,hnB⟩ := mem_erase.mp hn
    refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0,?_⟩
    exact (Nat.le_floor_iff hy.le).mpr (mem_filter.mp hnB).2
  have he : (∑ n∈B,nzWeight n)=∑ n∈B.erase 0,nzWeight n := by
    by_cases h0 : 0∈B
    · rw [←sum_erase_add _ _ h0]
      simp [nzWeight]
    · rw [erase_eq_of_notMem h0]
  rw [he]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _=>nzWeight_nonneg n)).trans (h y hy)

theorem powerMass_b (h : NonprimeCumulative) (R : Finset ℕ) {X : ℝ} (hX : 0<X) :
    (∑ n∈R,nzWeight n*A17.b (n/X))≤1.4262*10*√X := by
  refine (dyadic_b_mass R nzWeight (by norm_num) hX nzWeight_nonneg
    (fun y hy=>nonprime_finite h R hy)).trans ?_
  nlinarith [sqrt_nonneg X]

theorem powerMass_s (h : NonprimeCumulative) (R : Finset ℕ) {X : ℝ} (hX : 0<X) :
    (∑ n∈R,nzWeight n*A18.s (n/X))≤1.4262*10*√X := by
  have hh := dyadic_s_mass R nzWeight (by norm_num) hX nzWeight_nonneg
    (fun y hy=>nonprime_finite h R hy)
  convert hh using 1 <;> ring

theorem powerMass_row (h : NonprimeCumulative) (R : Finset ℕ) (i : I) {X' : ℝ} (hX : 0<X') :
    (∑ n∈R,nzWeight n*rowEta i (n/X'))≤1.4262*10*√X' := by
  fin_cases i
  · exact powerMass_s h R hX
  · exact powerMass_s h R hX
  · exact powerMass_b h R hX
  · exact powerMass_b h R hX
  · exact powerMass_s h R hX

theorem actual_power_estimate {N : ℕ} {W : Weights} (hn : Nmin≤N)
    (hW : RowFormula N W) (h : NonprimeCumulative) (i : I) :
    single N (W i) powerBad≤pp N i := by
  classical
  obtain ⟨t,hs⟩ := scale_exists (by exact_mod_cast hn : (Nmin:ℝ)≤N)
  have hx := hs.xpI i
  have hd := mul_pos Lpos hx
  unfold single
  calc
    _ ≤ ∑ n∈R N,nzWeight n*rowEta i (n/X N i)/(L*X N i) := by
      apply sum_le_sum
      intro n hn
      by_cases hb : powerBad n
      · rw [if_pos hb,hW i n]
        have hp : ¬n.Prime := hb.2
        rw [nzWeight,if_neg hp]
        split
        · exact le_rfl
        · exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (rowEta_nonneg _ _)) hd.le
      · rw [if_neg hb]
        exact div_nonneg (mul_nonneg (nzWeight_nonneg _) (rowEta_nonneg _ _)) hd.le
    _ = (∑ n∈R N,nzWeight n*rowEta i (n/X N i))/(L*X N i) := by rw [sum_div]
    _ ≤ pp N i := by
      unfold pp
      exact div_le_div_of_nonneg_right (powerMass_row h (R N) i hx) hd.le

#print axioms nonprime_finite
#print axioms powerMass_b
#print axioms powerMass_s
#print axioms actual_power_estimate
end A22
