import A18Powers
import A18Phase
open A17 A17Local
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace A18
variable {m d : ℕ} [NeZero m] [NeZero d] {X : ℝ}
def term (m : ℕ) (f : ℝ → ℝ) (X α : ℝ) (n : ℕ) : ℂ :=
  if (n : ZMod m) = 1 then ((Λ n * f (n/X) : ℝ) : ℂ) * e (n*α) else 0
def S (m : ℕ) (f : ℝ → ℝ) (X α : ℝ) := ∑' n, term m f X α n
def tw (χ : Ch d) (X γ : ℝ) (n : ℕ) := (w X n : ℂ) * χ (n : ZMod d) * e (n*γ)
def exc (m d : ℕ) (X α : ℝ) (n : ℕ) := if n.Coprime d then 0 else term m b X α n
lemma wb (hx : 0 < X) (n : ℕ) : Λ n * b (n/X) = w X n := by
  by_cases hn : n = 0
  · simp [hn,w,W]
  rw [b, if_pos (by positivity), w,W,K]
  ring_nf
lemma tn (hx : 0 < X) (m : ℕ) (α : ℝ) (n : ℕ) : ‖term m b X α n‖ ≤ w X n := by
  unfold term
  split
  · rw [wb hx, norm_mul_e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wn _ _)]
  · simpa using wn X n
lemma twn (χ : Ch d) (X γ : ℝ) (n : ℕ) : ‖tw χ X γ n‖ ≤ w X n := by
  rw [tw, norm_mul_e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wn _ _)]
  exact mul_le_of_le_one_right (wn _ _) (χ.norm_le_one _)
lemma stw (hx : 0 < X) (χ : Ch d) (γ : ℝ) : Summable (tw χ X γ) :=
  (sw hx).of_norm_bounded (twn χ X γ)
lemma en (hx : 0 < X) (m d : ℕ) (α : ℝ) (n : ℕ) : ‖exc m d X α n‖ ≤ loss d X n := by
  unfold exc loss
  split
  · simp
  · exact tn hx m α n
lemma bound {f : ℕ → ℂ} (hx : 0 < X) (h : ∀ n, ‖f n‖ ≤ loss d X n) :
    ‖∑' n, f n‖ ≤ B d := by
  have s := ((loss_sum hx d).of_norm_bounded h).norm
  exact (norm_tsum_le_tsum_norm s).trans ((s.tsum_le_tsum h (loss_sum hx d)).trans (loss_bound hx d))
theorem diff (χ : Ch d) (X γ : ℝ) (n : ℕ) :
    tw χ X γ n - tw χ.primitiveCharacter X γ n =
      if n.Coprime d then 0 else -tw χ.primitiveCharacter X γ n := by
  split
  · rename_i hn
    have q := χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
    push_cast at q
    unfold tw
    rw [q, sub_self]
  · rename_i hn
    simp [tw, χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n d).mp hn)]
theorem correction (hx : 0 < X) (χ : Ch d) (γ : ℝ) :
    ‖(∑' n, tw χ X γ n) - ∑' n, tw χ.primitiveCharacter X γ n‖ ≤ B d := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [← (stw hx χ γ).tsum_sub (stw hx χ.primitiveCharacter γ)]
  apply bound (d:=d) hx
  intro n
  rw [diff,loss]
  split
  · simp
  · rw [norm_neg]
    exact twn _ _ _ _
theorem expansion (h : m ∣ d) (hx : 0 < X) {β : ℝ} (hp : ∃ k : ℕ, (d:ℝ)*β = k) (γ : ℝ) :
    S m b X (β+γ) = (∑ χ : Ch d, coef h (phase h β) χ * ∑' n, tw χ X γ n) +
      ∑' n, exc m d X (β+γ) n := by
  let F := fun χ n => coef h (phase h β) χ * tw χ X γ n
  have sf (χ : Ch d) (_ : χ ∈ Finset.univ) : Summable (F χ) :=
    (stw hx χ γ).mul_left _
  have se := (loss_sum hx d).of_norm_bounded (en hx m d (β+γ))
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f:=F) sf, ← (summable_sum (f:=F) sf).tsum_add se]
  apply tsum_congr
  intro n
  have eq (χ : Ch d) : F χ n = (w X n : ℂ)*e (n*γ)*(coef h (phase h β) χ * χ (n : ZMod d)) := by
    unfold F tw
    ring
  simp only [eq, ← Finset.mul_sum, project h hp, exc, term, wb hx, mul_add, e_add]
  split_ifs <;> first | tauto | ring
#print axioms correction
#print axioms diff
#print axioms expansion
end A18
