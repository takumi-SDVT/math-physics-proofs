import A22Packed.Numeric
noncomputable section
namespace A22
open Finset
open scoped Classical
def powerBad (a : ℕ) := IsPrimePow a ∧ ¬Nat.Prime a
def tiny (a : ℕ) := Nat.Prime a ∧ a ≤ 19
structure Estimates (N : ℕ) (W : Weights) : Prop where
  nn : NN N W
  tot : ∀ i, ∑ a ∈ R N, W i a ≤ 1.01
  peak : ∀ i a, a ∈ R N → W i a ≤ cap N i
  powers : ∀ i, single N (W i) powerBad ≤ pp N i
  primes : ∀ i, single N (W i) tiny ≤ small N i
  wrong : ∀ i a, a ∈ R N → a % m i ≠ 1 → W i a = 0
  low : ∀ i a, a ∈ R N → a ≤ 1 → W i a = 0
  eq : ∀ i j, i < j → pair N (W i) (W j) (eqP i j) ≤ equal N i j
  cross : ∀ i j, i ≠ j → pair N (W i) (W j) (crossP i j) ≤ directed N i j

-- The additional support needed when the powers estimate is literal.
def Support (N : ℕ) (W : Weights) : Prop :=
  ∀ i a, a ∈ R N → 1 < a → ¬Nat.Prime a → ¬IsPrimePow a → W i a = 0

variable {N : ℕ} {W : Weights}
lemma unary_of_support (H : Estimates N W) (hs : Support N W) (i : I) :
    single N (W i) (fun a => ¬good i a) ≤ pp N i + small N i := by
  refine le_trans ?_ (add_le_add (H.powers i) (H.primes i))
  unfold single
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have hw := H.nn i a ha
  by_cases hm : a % m i = 1
  · by_cases hp : Nat.Prime a
    · by_cases ht : 19 < a
      · simp [good,primeOK,hp,hm,ht,powerBad,tiny,not_le.mpr ht]
      simp [good,primeOK,hp,hm,ht,powerBad,tiny,le_of_not_gt ht]
    by_cases hpp : IsPrimePow a
    · simp [powerBad,tiny,good,primeOK,hp,hpp]
    have z := if hl : a ≤ 1 then H.low i a ha hl else hs i a ha (lt_of_not_ge hl) hp hpp
    simp [z]
  simp [H.wrong i a ha hm]
theorem actual_bound (H : Estimates N W) (hs : Support N W) :
    r12BadCount N W ≤ cert N :=
  finiteGlue H.nn H.tot H.peak (unary_of_support H hs) H.eq H.cross

theorem normalized_of_unary (hn : Nmin ≤ N) (hw : NN N W)
    (tot : ∀ i, ∑ a ∈ R N, W i a ≤ 1.01)
    (peak : ∀ i a, a ∈ R N → W i a ≤ cap N i)
    (unary : ∀ i, single N (W i) (fun a => ¬good i a) ≤ pp N i + small N i)
    (eq : ∀ i j, i < j → pair N (W i) (W j) (eqP i j) ≤ equal N i j)
    (cross : ∀ i j, i ≠ j → pair N (W i) (W j) (crossP i j) ≤ directed N i j) :
    (N:ℝ)/M * r12BadCount N W < 0.00004 := by
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (finiteGlue hw tot peak unary eq cross)
    (by unfold M; positivity)) (numerical (by exact_mod_cast hn))
theorem normalized (hn : Nmin ≤ N) (H : Estimates N W) (hs : Support N W) :
    (N:ℝ)/M * r12BadCount N W < 0.00004 :=
  normalized_of_unary hn H.nn H.tot H.peak (unary_of_support H hs) H.eq H.cross
end A22
