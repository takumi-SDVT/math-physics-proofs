import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! R12b §1 singular-series lower product. The finite local product and
all finite tails are bounded by exact rational kernel reasoning.
The separate analytic identification of the singular series with the
Euler product is deliberately not assumed here. -/
namespace Kourovka.Analytic.SingularProduct
open scoped BigOperators

def corePrimes : Finset ℕ :=
  {5,7,11,13,23,29}

def loss (p : ℕ) : ℚ := 1/((p-1 : ℕ) : ℚ)^4

def special : ℚ := (3/32)*(255/256)*(323/324)

def core : ℚ := special * ∏ p∈corePrimes, (1-loss p)

def tailBound : ℚ := 1/(3*(28:ℚ)^3)

set_option maxHeartbeats 4000000 in
theorem core_strict : core*(1-tailBound) > (9264/100000 : ℚ) := by
  norm_num [core,corePrimes,special,tailBound,loss,Finset.prod_insert]

theorem prod_one_sub_ge {s : Finset ℕ} (x : ℕ→ℚ)
    (h : ∀ p∈s,0≤x p ∧ x p≤1) :
    1-∑ p∈s,x p ≤ ∏ p∈s,(1-x p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hxp := h p (Finset.mem_insert_self _ _)
    have hxs : ∀ a∈s,0≤x a ∧ x a≤1 := fun a ha=>h a (Finset.mem_insert_of_mem ha)
    have hh := ih hxs
    have hsum : 0≤∑ a∈s,x a := Finset.sum_nonneg (fun a ha=>(hxs a ha).1)
    rw [Finset.sum_insert hp,Finset.prod_insert hp]
    nlinarith [mul_nonneg hxp.1 hsum,
      mul_nonneg (sub_nonneg.mpr hxp.2) (sub_nonneg.mpr hh)]

theorem loss_nonneg (p : ℕ) : 0≤loss p := by
  unfold loss
  positivity

theorem loss_le_one {p : ℕ} (hp : 2≤p) : loss p≤1 := by
  have hp1 : 1≤((p-1:ℕ):ℚ) := by exact_mod_cast (show 1≤p-1 by omega)
  unfold loss
  have hd : 0<((p-1:ℕ):ℚ)^4 := pow_pos (by linarith) _
  apply (div_le_iff₀ hd).mpr
  simp only [one_mul]
  exact one_le_pow₀ hp1

/-- For n≥2 the decreasing-integral comparison can be replaced by an
exact rational telescoping inequality. -/
theorem telescoping_step (n : ℕ) (hn : 2≤n) :
    (1/(n:ℚ)^4) ≤ 1/(3*((n:ℚ)-1)^3)-1/(3*(n:ℚ)^3) := by
  have hx : 2≤(n:ℚ) := by exact_mod_cast hn
  have hy : 0<(n:ℚ)-1 := by linarith
  have hz : 0<(n:ℚ) := by linarith
  field_simp [ne_of_gt hz,ne_of_gt hy]
  nlinarith [sq_nonneg ((n:ℚ)-1), mul_nonneg (sq_nonneg ((n:ℚ)-1)) (show 0≤(n:ℚ)-1 by linarith)]

def telescoper (n : ℕ) : ℚ := 1/(3*(n:ℚ)^3)

theorem tail_range (N : ℕ) :
    ∑ i∈Finset.range N,loss (30+i) ≤ telescoper 28-telescoper (28+N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := telescoping_step (29+N) (by omega)
    have h1 : ((30+N-1:ℕ):ℚ) = (29+N:ℕ) := by congr 1; omega
    have h2 : ((29+N:ℕ):ℚ)-1 = (28+N:ℕ) := by push_cast; ring
    have he : 28+(N+1)=29+N := by omega
    rw [he]
    unfold loss at *
    rw [h1]
    rw [h2] at hstep
    unfold telescoper at *
    linarith

theorem tail_finset {s : Finset ℕ} (hs : ∀ p∈s,30≤p) :
    ∑ p∈s,loss p ≤ tailBound := by
  classical
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.Ico 30 (30+N) := by
    intro p hp
    have hle : p≤s.sup id := Finset.le_sup (f:=id) hp
    exact Finset.mem_Ico.mpr ⟨hs p hp,by dsimp [N]; omega⟩
  calc
    ∑ p∈s,loss p ≤ ∑ p∈Finset.Ico 30 (30+N),loss p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>loss_nonneg p)
    _ = ∑ i∈Finset.range N,loss (30+i) := by rw [Finset.sum_Ico_eq_sum_range]; simp [Nat.add_comm]
    _ ≤ telescoper 28-telescoper (28+N) := tail_range N
    _ ≤ tailBound := by
      change telescoper 28-telescoper (28+N) ≤ telescoper 28
      have hn : 0≤telescoper (28+N) := by unfold telescoper; positivity
      linarith

theorem lower_product_uniform (s : Finset ℕ) (hs : ∀ p∈s,p.Prime ∧ 5≤p ∧ p≠17 ∧ p≠19) :
    core*(1-tailBound) ≤ special * ∏ p∈s,(1-loss p) := by
  classical
  let a := s.filter (fun p=>p≤29)
  let b := s.filter (fun p=>¬p≤29)
  have hab : a∪b=s := by
    ext p
    simp only [a,b,Finset.mem_union,Finset.mem_filter]
    by_cases h : p≤29 <;> simp [h]
  have hdis : Disjoint a b := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2
  have ha : a⊆corePrimes := by
    intro p hp
    obtain ⟨hps,hp29⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hp5,hp17,hp19⟩ := hs p hps
    have hsmall : ∀ p : Fin 30, p.val.Prime → 5 ≤ p.val →
        p.val ≠ 17 → p.val ≠ 19 → p.val ∈ corePrimes := by decide
    exact hsmall ⟨p,by omega⟩ hpp hp5 hp17 hp19
  have hb : ∀ p∈b,30≤p := fun p hp=>by have := (Finset.mem_filter.mp hp).2; omega
  have hprod_a : (∏ p∈corePrimes,(1-loss p)) ≤ ∏ p∈a,(1-loss p) := by
    apply Finset.prod_le_prod_of_subset_of_le_one₀ ha
    · intro p hp
      have hp2 : 2≤p := by simp [corePrimes] at hp; omega
      linarith [loss_le_one hp2]
    · intro p hp hpa
      linarith [loss_nonneg p]
  have hprod_b : 1-tailBound ≤ ∏ p∈b,(1-loss p) := by
    have h := prod_one_sub_ge loss (s:=b) (fun p hp=>⟨loss_nonneg p,loss_le_one (by have := hb p hp; omega)⟩)
    linarith [tail_finset (s:=b) hb]
  have hcore : 0≤∏ p∈corePrimes,(1-loss p) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : 2≤p := by
      simp [corePrimes] at hp
      omega
    linarith [loss_le_one hp2]
  have htail : 0≤1-tailBound := by norm_num [tailBound]
  have hprod := mul_le_mul hprod_a hprod_b htail (hcore.trans hprod_a)
  have hspecial : 0≤special := by norm_num [special]
  have hprod' := mul_le_mul_of_nonneg_left hprod hspecial
  have hsplit : ∏ p∈s,(1-loss p)=(∏ p∈a,(1-loss p))*(∏ p∈b,(1-loss p)) := by
    rw [← hab,Finset.prod_union hdis]
  rw [hsplit]
  unfold core
  simpa [mul_assoc] using hprod'

theorem lower_product_all_finite (s : Finset ℕ)
    (hs : ∀ p∈s,p.Prime ∧ 5≤p ∧ p≠17 ∧ p≠19) :
    (9264/100000 : ℚ) < special * ∏ p∈s,(1-loss p) :=
  core_strict.trans_le (lower_product_uniform s hs)

#print axioms lower_product_uniform

#print axioms tail_range
#print axioms tail_finset
#print axioms lower_product_all_finite
#print axioms core_strict
#print axioms prod_one_sub_ge
#print axioms telescoping_step
end Kourovka.Analytic.SingularProduct
