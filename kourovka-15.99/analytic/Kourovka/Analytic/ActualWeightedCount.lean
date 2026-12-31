import Kourovka.Analytic.WeightedOrthogonality
import Kourovka.Analytic.CircleActual
import Kourovka.Statement

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set A17Local ReducedDenominator
open scoped ArithmeticFunction.vonMangoldt BigOperators

def r12N (k : ℕ) : ℕ := 12*(k-9410)+1499

def r12Weight (N : ℝ) (i : Fin 5) (n : ℕ) : ℝ :=
  if n % r12bModuli i = 1 then Λ n * r12Eta i (n/r12X N i)/(L1*r12X N i) else 0

lemma r12_modulus_gt_one (i : Fin 5) : 1<r12bModuli i := by fin_cases i <;> decide

lemma r12_coeff_pos (i : Fin 5) : 0<r12bCoeffs i := by fin_cases i <;> decide

lemma r12_mod_eq (i : Fin 5) (n : ℕ) :
    ((n:ZMod (r12bModuli i))=1) ↔ n%r12bModuli i=1 := by
  have h := (ZMod.natCast_eq_natCast_iff' n 1 (r12bModuli i))
  simpa only [Nat.cast_one,Nat.mod_eq_of_lt (r12_modulus_gt_one i)] using h

lemma r12Eta_nonneg (i : Fin 5) (x : ℝ) : 0≤r12Eta i x := by
  by_cases hi : i=2 ∨ i=3
  · simp only [r12Eta,hi,if_true,A17.b]
    split <;> positivity
  · simp only [r12Eta,hi,if_false,← J_s_eq]
    exact Cert.sn.pos x

lemma r12Weight_nonneg {N : ℝ} (hN : MajorRaw.Nmin≤N) (i : Fin 5) (n : ℕ) :
    0≤r12Weight N i n := by
  unfold r12Weight
  split
  · have hX : 0<r12X N i := by linarith [r12X_lower hN i]
    exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (r12Eta_nonneg i _))
      (mul_nonneg L1_pos.le hX.le)
  · exact le_rfl

lemma r12Weight_cast (N : ℝ) (i : Fin 5) (n : ℕ) :
    (r12Weight N i n:ℂ) =
      A18.term (r12bModuli i) (r12Eta i) (r12X N i) 0 n/(L1*r12X N i:ℝ) := by
  unfold r12Weight A18.term
  rw [if_congr (r12_mod_eq i n) rfl rfl]
  split <;> simp [e_zero,Complex.ofReal_div]

lemma r12Weight_norm_sum {N : ℝ} (hN : MajorRaw.Nmin≤N) (i : Fin 5) :
    Summable fun n => ‖(r12Weight N i n:ℂ)‖ := by
  have hX : 0<r12X N i := by linarith [r12X_lower hN i]
  have hterm : Summable fun n => ‖A18.term (r12bModuli i) (r12Eta i) (r12X N i) 0 n‖ := by
    by_cases hi : i=2 ∨ i=3
    · simpa only [r12Eta,hi,if_true] using b_norm_sum (r12bModuli i) hX
    · simpa only [r12Eta,hi,if_false] using s_norm_sum (r12bModuli i) hX
  simp_rw [r12Weight_cast,norm_div]
  exact hterm.div_const _

lemma r12S_weighted_eq (N : ℝ) (i : Fin 5) (α : ℝ) :
    r12S N i α = ∑' n, (r12Weight N i n:ℂ)*e ((r12bCoeffs i:ℝ)*n*α) := by
  unfold r12S A18.S
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  rw [term_phase,r12Weight_cast]
  rw [show (n:ℝ)*((r12bCoeffs i:ℝ)*α)=(r12bCoeffs i:ℝ)*n*α by ring]
  ring

theorem r12Circle_weighted_eq (N : ℕ) :
    r12Circle N = infiniteWeightedProduct r12bCoeffs (fun i n => (r12Weight N i n:ℂ)) N := by
  funext α
  unfold r12Circle infiniteWeightedProduct
  simp_rw [r12S_weighted_eq]

def r12Count (N : ℕ) : ℝ :=
  ∑ n∈weightedBox N, if weightedValue r12bCoeffs n=N then ∏ i,r12Weight N i (n i) else 0

theorem actual_circle_count {N : ℕ} (hN : MajorRaw.Nmin≤(N:ℝ)) :
    (∫ α in Ioc (0:ℝ) 1,r12Circle N α)=(r12Count N:ℂ) := by
  rw [r12Circle_weighted_eq,
    infiniteWeightedProduct_integral r12bCoeffs _ N r12_coeff_pos (r12Weight_norm_sum hN)]
  unfold weightedCount r12Count
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  split <;> simp

def r12Good (n : Fin 5→ℕ) : Prop :=
  (∀ i, Kourovka1599.primeOK (n i) ∧ n i % r12bModuli i=1) ∧
  (∀ i j, i≠j → Kourovka1599.actorOK (n i) (n j))

def r12BadCount (N : ℕ) : ℝ := by
  classical
  exact ∑ n∈weightedBox N,
    if weightedValue r12bCoeffs n=N ∧ ¬r12Good n then ∏ i,r12Weight N i (n i) else 0

theorem r12_good_of_count_gt_bad {N : ℕ} (hlt : r12BadCount N<r12Count N) :
    ∃ n : Fin 5→ℕ, weightedValue r12bCoeffs n=N ∧ r12Good n := by
  classical
  by_contra! h
  have he : r12BadCount N=r12Count N := by
    unfold r12BadCount r12Count
    apply Finset.sum_congr rfl
    intro n _
    by_cases hv : weightedValue r12bCoeffs n=N
    · simp [hv,h n hv]
    · simp [hv]
  linarith

theorem r12Good_to_F5 {N : ℕ} {p : Fin 5→ℕ} (hp : r12Good p)
    (hval : weightedValue r12bCoeffs p=N) :
    ∃ a₁ a₂ a₃ a₄ a₅ : ℕ, Kourovka1599.F5Inputs a₁ a₂ a₃ a₄ a₅ ∧
      969*(4*a₁+1)+152*(6*a₂+1)+38*(12*a₃+1)+136*(12*a₄+1)+204*(4*a₅+1)=N := by
  have h0 : p 0 = 4*(p 0/4)+1 := by
    have h : p 0%4=1 := (hp.1 0).2
    omega
  have h1 : p 1 = 6*(p 1/6)+1 := by
    have h : p 1%6=1 := (hp.1 1).2
    omega
  have h2 : p 2 = 12*(p 2/12)+1 := by
    have h : p 2%12=1 := (hp.1 2).2
    omega
  have h3 : p 3 = 12*(p 3/12)+1 := by
    have h : p 3%12=1 := (hp.1 3).2
    omega
  have h4 : p 4 = 4*(p 4/4)+1 := by
    have h : p 4%4=1 := (hp.1 4).2
    omega
  refine ⟨p 0/4,p 1/6,p 2/12,p 3/12,p 4/4,?_,?_⟩
  · unfold Kourovka1599.F5Inputs
    dsimp only
    rw [← h0,← h1,← h2,← h3,← h4]
    exact ⟨(hp.1 0).1,(hp.1 1).1,(hp.1 2).1,(hp.1 3).1,(hp.1 4).1,
       hp.2 0 1 (by decide),hp.2 0 2 (by decide),hp.2 0 3 (by decide),hp.2 0 4 (by decide),
       hp.2 1 2 (by decide),hp.2 1 3 (by decide),hp.2 1 4 (by decide),
       hp.2 2 3 (by decide),hp.2 2 4 (by decide),hp.2 3 4 (by decide)⟩
  · rw [← h0,← h1,← h2,← h3,← h4]
    unfold weightedValue at hval
    rw [Fin.sum_univ_five] at hval
    exact hval

theorem r12N_ge_min {k : ℕ} (hk : 2*10^24≤k) : MajorRaw.Nmin≤(r12N k:ℝ) := by
  have hk' : (2:ℝ)*10^24≤k := by exact_mod_cast hk
  unfold r12N MajorRaw.Nmin
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 9410≤k by omega)]
  norm_num
  linarith

theorem analytic_of_circle_gt_bad
    (h : ∀ k : ℕ, 2*10^24≤k → r12BadCount (r12N k) <
      (∫ α in Ioc (0:ℝ) 1,r12Circle (r12N k) α).re) :
    Kourovka1599.AnalyticStatement := by
  intro k hk
  have hgt := h k hk
  rw [actual_circle_count (r12N_ge_min hk),Complex.ofReal_re] at hgt
  obtain ⟨p,hv,hp⟩ := r12_good_of_count_gt_bad hgt
  exact r12Good_to_F5 hp hv

#print axioms actual_circle_count
#print axioms analytic_of_circle_gt_bad
end Kourovka.Analytic
