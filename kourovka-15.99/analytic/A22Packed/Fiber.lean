import A22Packed.Base
noncomputable section
namespace A22
open Finset
open scoped Classical
abbrev R (N : ℕ) := range (N+1)
def mass (W : Weights) (s : Finset T) := ∑ n ∈ s, ∏ i, W i (n i)
def NN (N : ℕ) (W : Weights) := ∀ i a, a ∈ R N → 0 ≤ W i a
lemma coord {N : ℕ} {n : T} (h : n ∈ weightedBox N) (k : I) : n k ∈ R N :=
  Fintype.mem_piFinset.mp h k

theorem fiber {N : ℕ} {d : T} {s : Finset T} {W : Weights}
    (hs : ∀ n ∈ s, n ∈ weightedBox N ∧ weightedValue d n = N)
    (hw : NN N W) (e : I) (hd : 0 < d e) {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ a ∈ R N, W e a ≤ B) :
    mass W s ≤ (∏ k ∈ univ.erase e, ∑ a ∈ R N, W k a) * B := by
  let f : T → T := fun n => Function.update n e 0
  let V : Weights := fun k a => if k = e then (if a = 0 then B else 0) else W k a
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy he
    have off : ∀ k, k ≠ e → x k = y k := by
      intro k hk
      simpa [f,hk] using congrFun he k
    have H := (hs x hx).2.trans (hs y hy).2.symm
    unfold weightedValue at H
    rw [← sum_erase_add _ _ (mem_univ e), ← sum_erase_add univ (fun i => d i*y i) (mem_univ e)] at H
    have hsum : ∑ k ∈ univ.erase e, d k*x k = ∑ k ∈ univ.erase e, d k*y k :=
      sum_congr rfl fun k hk => by rw [off k (mem_erase.mp hk).1]
    rw [hsum] at H
    funext k
    by_cases h : k = e
    · subst k
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel H)
    exact off k h
  have sub : s.image f ⊆ weightedBox N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply Fintype.mem_piFinset.mpr
    intro k
    by_cases h : k = e
    · simp [f,h]
    simpa [f,h] using coord (hs x hx).1 k
  calc
    mass W s ≤ ∑ y ∈ s.image f, ∏ k, V k (y k) := by
      rw [sum_image inj]
      apply sum_le_sum
      intro x hx
      apply prod_le_prod₀ (fun k _ => hw k _ (coord (hs x hx).1 k))
      intro k _
      by_cases h : k = e
      · subst k
        simpa [V,f] using hB _ (coord (hs x hx).1 e)
      simp [V,f,h]
    _ ≤ ∑ y ∈ weightedBox N, ∏ k, V k (y k) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro y hy _
      apply prod_nonneg
      intro k _
      dsimp [V]
      split
      · split <;> first | exact hb | exact le_rfl
      exact hw k _ (coord hy k)
    _ = _ := by
      unfold weightedBox
      rw [sum_prod_piFinset _ V, ← prod_erase_mul _ _ (mem_univ e)]
      congr 1
      · exact prod_congr rfl fun k hk => by simp [V,(mem_erase.mp hk).1,R]
      simp [V]
end A22
