import Twist
open Real Set A17 Filter
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace A18
def w (X : ℝ) := W X (1/2)
lemma wn (X : ℝ) (n : ℕ) : 0 ≤ w X n := by unfold w W K; positivity
lemma sw {X : ℝ} (hx : 0 < X) : Summable (w X) := sumW hx (by norm_num)
def B (d : ℕ) := ∑ p ∈ d.primeFactors, 8/3 * log (p:ℝ)
def sparse (p : ℕ) (X : ℝ) := (Set.range (fun k : ℕ => p^k)).indicator (w X)
theorem step (x p : ℝ) (hp : 2 ≤ p) :
    K (1/2) ((x*p)^2) ≤ 8/3 * (exp (-(x^2)/2) - exp (-((x*p)^2)/2)) := by
  let y := (x*p)^2
  have e : 3/8*y + 1 ≤ exp (-(x^2)/2 - -y/2) := by
    refine (add_le_add_left ?_ 1).trans (add_one_le_exp _)
    unfold y
    nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ p^2 by nlinarith) (sq_nonneg x)]
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at e
  unfold K
  change y * exp (-(1/2)*y) ≤ 8/3 * (exp (-(x^2)/2) - exp (-y/2))
  rw [show -(1/2)*y = -y/2 by ring]
  linarith
theorem prime_bound {p : ℕ} (hp : p.Prime) {X : ℝ} (hx : 0 < X) :
    ∑' n, sparse p X n ≤ 8/3 * log (p:ℝ) := by
  have hi := (pow_right_strictMono₀ hp.one_lt).injective
  have ss := (sw hx).comp_injective hi
  unfold sparse
  rw [← hi.tsum_eq (Set.support_indicator_subset ..)]
  simp only [indicator_of_mem (mem_range_self _)]
  let g := fun k : ℕ => exp (-(((p:ℝ)^k / X)^2)/2)
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl := log_nonneg (show (1:ℝ) ≤ p by linarith)
  have z (N : ℕ) : ∑ k ∈ Finset.range (N+1), w X (p^k) ≤
      8/3 * log (p:ℝ) * (g 0 - g N) := by
    induction N with
    | zero => simp [w,W]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add ih (show w X (p^(N+1)) ≤
        8/3 * log (p:ℝ) * (g N - g (N+1)) from ?_)).trans_eq (by ring)
      rw [w,W, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow]
      unfold g
      rw [pow_succ _ N, mul_div_right_comm]
      convert mul_le_mul_of_nonneg_left (step ((p:ℝ)^N / X) p hp2) hl using 1 <;> ring
  apply le_of_tendsto ss.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  apply (z n).trans
  apply mul_le_of_le_one_right (by positivity)
  exact (sub_le_self _ (exp_pos _).le).trans (exp_le_one_iff.mpr (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
def loss (d : ℕ) (X : ℝ) (n : ℕ) := if n.Coprime d then 0 else w X n
lemma loss_sum {X : ℝ} (hx : 0 < X) (d : ℕ) : Summable (loss d X) :=
  Summable.of_nonneg_of_le (fun n => by unfold loss; split <;> simp [wn])
    (fun n => by unfold loss; split <;> simp [wn]) (sw hx)
theorem support {d n : ℕ} [NeZero d] (hn : ¬ n.Coprime d) (hl : Λ n ≠ 0) :
    ∃ p ∈ d.primeFactors, ∃ k : ℕ, 0 < k ∧ p^k = n := by
  obtain ⟨p,k,hp,hk,rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hl
  have pr := Nat.prime_iff.mpr hp
  have dvd : p ∣ d := by
    by_contra h
    exact hn (((pr.coprime_iff_not_dvd).mpr h).pow_left k)
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨pr,dvd,NeZero.ne d⟩,k,hk,rfl⟩
theorem loss_bound {X : ℝ} (hx : 0 < X) (d : ℕ) [NeZero d] :
    ∑' n, loss d X n ≤ B d := by
  have sa (p : ℕ) (_ : p ∈ d.primeFactors) : Summable (sparse p X) := (sw hx).indicator _
  have sn (p n : ℕ) : 0 ≤ sparse p X n := Set.indicator_nonneg (fun _ _ => wn _ _) _
  refine ((loss_sum hx d).tsum_le_tsum ?_ (summable_sum (f := fun p => sparse p X) sa)).trans ?_
  · intro n
    have nn := Finset.sum_nonneg (s:=d.primeFactors) (fun p _ => sn p n)
    unfold loss
    split
    · exact nn
    · rename_i h
      by_cases l : Λ n = 0
      · simpa [w,W,l] using nn
      obtain ⟨p,hp,k,_,rfl⟩ := support h l
      exact (show w X (p^k) = sparse p X (p^k) by simp [sparse, Set.mem_range_self]).le.trans
        (Finset.single_le_sum (fun a _ => sn a _) hp)
  · rw [Summable.tsum_finsetSum (f := fun p => sparse p X) sa]
    exact Finset.sum_le_sum fun p hp => prime_bound (Nat.mem_primeFactors.mp hp).1 hx
#print axioms prime_bound
#print axioms support
#print axioms loss_bound
end A18
