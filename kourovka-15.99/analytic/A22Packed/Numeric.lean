import A22Packed.Union
import A22Packed.Bounds
noncomputable section
namespace A22
open Finset
def cert (x : ℝ) := combined (cap x) (fun i => pp x i + small x i) (equal x) (directed x)
def unitCost (i : I) := (1.01:ℝ)^3 * (12/r i + eps) * F (fix i i)
def pairCost := (1.01:ℝ)^2 * eps * 600000
lemma rational_check :
    (∑ i, unitCost i) + ((∑ _i : I, ∑ _j : I, pairCost) +
      (∑ _i : I, ∑ _j : I, pairCost)) < 0.00004*M := by
  norm_num [I,Fin.sum_univ_succ,unitCost,pairCost,eps,F,fix,r,M]
lemma term {x t v K A : ℝ} (h : Scale x t) (e : I)
    (ha : 0 ≤ A) (hk : 0 ≤ K) (hv : t*v ≤ K) :
    x*(A*v*cap x e) ≤ A*K*F e := by
  apply le_of_mul_le_mul_left _ h.tp
  calc
    _ = A*(t*v)*(x*cap x e) := by ring
    _ ≤ A*K*(F e*t) := mul_le_mul (mul_le_mul_of_nonneg_left hv ha) (h.capU e)
      (mul_nonneg h.xp.le (h.cap0 e)) (mul_nonneg ha hk)
    _ = _ := by ring
lemma pair_term {x t v : ℝ} (h : Scale x t) (e : I)
    (p : Prop) [Decidable p] (hv : t*v ≤ eps) :
    x*(if p then 1.01^2*v*cap x e else 0) ≤ pairCost := by
  split
  · exact (term h e (by norm_num) (by norm_num [eps]) hv).trans
      (mul_le_mul_of_nonneg_left (data e).2.2.2.2.2.2.1 (by norm_num [eps]))
  norm_num [pairCost,eps]
theorem numerical {x : ℝ} (hx : (Nmin:ℝ) ≤ x) :
    x/M * cert x < 0.00004 := by
  obtain ⟨t,h⟩ := scale_exists hx
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num [M] : 0 < M)]
  refine lt_of_le_of_lt ?_ rational_check
  unfold cert combined
  rw [mul_add, mul_add x (∑ i, ∑ j, if i < j then (1.01:ℝ)^2 * equal x i j * cap x (fix i j) else 0)]
  simp only [mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    have hr := rp i
    exact term (K := 12/r i + eps) (v := pp x i + small x i) (A := 1.01^3) h (fix i i) (by norm_num) (by unfold eps; positivity)
      (by rw [mul_add]; exact add_le_add (h.ppU i) (h.smallU i))
  exact add_le_add
    (sum_le_sum fun i _ => sum_le_sum fun j _ => pair_term h _ _ (h.eqU i j))
    (sum_le_sum fun i _ => sum_le_sum fun j _ => pair_term h _ _ (h.dirU i j))
end A22
