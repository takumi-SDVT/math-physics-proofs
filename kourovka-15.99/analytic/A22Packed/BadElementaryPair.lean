import A22Packed.BadDirectedElementary
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
namespace A22
open Finset Real

lemma recip_sum_R (N : ℕ) :
    (∑ a∈R N, ((a:ℝ)⁻¹))≤1+log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  have e : (∑ a∈R N, ((a:ℝ)⁻¹))=∑ a∈Finset.Icc 1 N, ((a:ℝ)⁻¹) := by
    unfold R
    rw [Finset.range_eq_Ico,← Finset.sum_erase_add _ _ (by simp : 0∈Finset.Ico 0 (N+1))]
    simp only [Nat.cast_zero,inv_zero,add_zero]
    have he : (Finset.Ico 0 (N+1)).erase 0=Finset.Icc 1 N := by ext a; simp; omega
    rw [he]
  rwa [e]

lemma equality_pair_bound {N : ℕ} {W : Weights} (hw : NN N W) (i j : I)
    (hb : ∀ a∈R N,W j a≤cap N j) (ht : ∑ a∈R N,W i a≤1.01)
    (hn : Nmin≤N) : pair N (W i) (W j) (eqP i j)≤equal N i j := by
  classical
  obtain ⟨t,h⟩ := scale_exists (by exact_mod_cast hn : (Nmin:ℝ)≤N)
  have hp := h.cap0 j
  have hs (a : ℕ) (ha : a∈R N) : single N (W j) (eqP i j a)≤cap N j := by
    unfold single
    have he : (∑ b∈R N, if eqP i j a b then W j b else 0)≤
      ∑ b∈R N,if a=b then W j b else 0 := by
      apply sum_le_sum
      intro b hb'
      by_cases ht : eqP i j a b
      · rw [if_pos ht,if_pos ht.2.2]
      · rw [if_neg ht]
        split <;> first | exact hw j b hb' | exact le_rfl
    have ee : (∑ b∈R N,if a=b then W j b else 0)=W j a := by
      rw [sum_eq_single_of_mem a ha]
      · simp
      · intro b hbb hba
        simp [Ne.symm hba]
    exact he.trans (ee ▸ hb a ha)
  unfold pair
  calc
    _ ≤ ∑ a∈R N,W i a*cap N j := sum_le_sum fun a ha=>mul_le_mul_of_nonneg_left (hs a ha) (hw i a ha)
    _ = (∑ a∈R N,W i a)*cap N j := by rw [sum_mul]
    _ ≤ 1.01*cap N j := mul_le_mul_of_nonneg_right ht hp
    _ = equal N i j := by unfold equal U cap; field_simp [(h.xpI i).ne',(h.xpI j).ne',Lpos.ne']

/-- Only the progression sampling estimate remains as a hypothesis; the
harmonic bound is Mathlib's elementary harmonic theorem, not theta. -/
theorem directed_pair_elementary {N : ℕ} {W : Weights} (hw : NN N W) (i j : I)
    (hb : ∀ a∈R N,W i a≤cap N i) (ht : ∑ a∈R N,W i a≤1.01)
    (hn : Nmin≤N)
    (row : ∀ a∈R N,good i a →
      single N (W j) (crossP i j a) ≤ log N*((a:ℝ)⁻¹+2*S j/(L*X N j))) :
    pair N (W i) (W j) (crossP i j)≤directedElementary N i j := by
  obtain ⟨t,h⟩ := scale_exists (by exact_mod_cast hn : (Nmin:ℝ)≤N)
  have hp := h.cap0 i
  have hs (a : ℕ) (ha : a∈R N) :
      single N (W j) (crossP i j a)≤log N*((a:ℝ)⁻¹+2*S j/(L*X N j)) := by
    by_cases hgood : good i a
    · exact row a ha hgood
    · simp [single,crossP,hgood]
      exact mul_nonneg h.lp (add_nonneg (by positivity)
        (div_nonneg (mul_nonneg (by norm_num) (sp j)) (mul_nonneg Lpos.le (h.xpI j).le)))
  have hrec : (∑ a∈R N,W i a*(a:ℝ)⁻¹)≤cap N i*(1+log N) := by
    calc
      _ ≤ ∑ a∈R N,cap N i*(a:ℝ)⁻¹ := sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_right (hb a ha) (by positivity)
      _ = cap N i*(∑ a∈R N,(a:ℝ)⁻¹) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (recip_sum_R N) hp
  unfold pair
  calc
    _ ≤ ∑ a∈R N,W i a*(log N*((a:ℝ)⁻¹+2*S j/(L*X N j))) :=
      sum_le_sum fun a ha=>mul_le_mul_of_nonneg_left (hs a ha) (hw i a ha)
    _ = log N*((∑ a∈R N,W i a*(a:ℝ)⁻¹)+(∑ a∈R N,W i a)*(2*S j/(L*X N j))) := by
      rw [mul_add, mul_sum, sum_mul, mul_sum, ←sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      ring
    _ ≤ log N*(cap N i*(1+log N)+1.01*(2*S j/(L*X N j))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hrec (mul_le_mul_of_nonneg_right ht
        (div_nonneg (mul_nonneg (by norm_num) (sp j)) (mul_nonneg Lpos.le (h.xpI j).le)))) h.lp
    _ = directedElementary N i j := by unfold directedElementary cap; ring

#print axioms equality_pair_bound
#print axioms directed_pair_elementary
end A22
