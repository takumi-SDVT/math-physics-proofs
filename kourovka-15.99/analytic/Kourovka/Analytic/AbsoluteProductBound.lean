import Kourovka.Analytic.SingularProduct

namespace Kourovka.Analytic.SingularProduct
open scoped BigOperators

theorem tail_range_from (K N : ℕ) (hK : 3≤K) :
    ∑ i∈Finset.range N,loss (K+1+i) ≤ telescoper (K-1)-telescoper (K-1+N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := telescoping_step (K+N) (by omega)
    have h1 : ((K+1+N-1:ℕ):ℚ) = (K+N:ℕ) := by congr 1; omega
    have h2 : ((K+N:ℕ):ℚ)-1 = ((K-1+N:ℕ):ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1≤K)]
      ring
    have he : K-1+(N+1)=K+N := by omega
    rw [he]
    unfold loss at *
    rw [h1]
    rw [h2] at hstep
    unfold telescoper at *
    linarith

theorem tail_finset_from {s : Finset ℕ} (K : ℕ) (hK : 3≤K)
    (hs : ∀ p∈s,K<p) :
    ∑ p∈s,loss p ≤ telescoper (K-1) := by
  classical
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.Ico (K+1) (K+1+N) := by
    intro p hp
    have hle : p≤s.sup id := Finset.le_sup (f:=id) hp
    exact Finset.mem_Ico.mpr ⟨by have := hs p hp; omega,by dsimp [N]; omega⟩
  calc
    _ ≤ ∑ p∈Finset.Ico (K+1) (K+1+N),loss p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>loss_nonneg p)
    _ = ∑ i∈Finset.range N,loss (K+1+i) := by rw [Finset.sum_Ico_eq_sum_range]; simp [Nat.add_comm]
    _ ≤ telescoper (K-1)-telescoper (K-1+N) := tail_range_from K N hK
    _ ≤ telescoper (K-1) := by
      have hn : 0≤telescoper (K-1+N) := by unfold telescoper; positivity
      linarith

theorem prod_one_add_le_inv {s : Finset ℕ} (x : ℕ→ℚ)
    (h : ∀ p∈s,0≤x p) (hs : ∑ p∈s,x p < 1) :
    ∏ p∈s,(1+x p) ≤ (1-∑ p∈s,x p)⁻¹ := by
  have hx (p : ℕ) (hp : p∈s) : x p < 1 :=
    (Finset.single_le_sum h hp).trans_lt hs
  have hl := prod_one_sub_ge x (s:=s) (fun p hp => ⟨h p hp,(hx p hp).le⟩)
  have hpos : 0<∏ p∈s,(1-x p) := by
    exact Finset.prod_pos (fun p hp => sub_pos.mpr (hx p hp))
  have hmul : (∏ p∈s,(1+x p))*(∏ p∈s,(1-x p)) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    calc
      _ ≤ ∏ _p∈s,(1:ℚ) := by
        apply Finset.prod_le_prod₀
        · intro p hp; exact mul_nonneg (by linarith [h p hp]) (by linarith [hx p hp])
        · intro p hp; nlinarith [sq_nonneg (x p)]
      _ = 1 := by simp
  have hnon : 0≤∏ p∈s,(1+x p) :=
    Finset.prod_nonneg (fun p hp => by linarith [h p hp])
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
  exact (mul_le_mul_of_nonneg_left hl hnon).trans hmul

#print axioms tail_finset_from
#print axioms prod_one_add_le_inv
end Kourovka.Analytic.SingularProduct
