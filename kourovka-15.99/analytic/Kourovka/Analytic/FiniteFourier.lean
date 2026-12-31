import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-! Finite additive Fourier orthogonality for the actual tuple count.
This is the finite-modulus bridge prior to splitting frequencies by reduced
denominator; no Euler-product identity is assumed. -/
namespace Kourovka.Analytic.FiniteFourier
open scoped BigOperators

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem char_sum_to_product (s : Finset ι) (g : ι → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, g i) = ∏ i ∈ s, ZMod.stdAddChar (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

abbrev Allowed (S : ι → Finset (ZMod q)) (i : ι) := {r : ZMod q // r ∈ S i}

noncomputable def tupleCount (S : ι → Finset (ZMod q)) (c : ι → ZMod q) (N : ZMod q) : ℕ := by
  classical
  exact (Finset.univ.filter (fun r : ∀ i, Allowed S i => (∑ i, c i * (r i).val) = N)).card

theorem count_eq_fiber_card (S : ι → Finset (ZMod q)) (c : ι → ZMod q) (N : ZMod q) :
    tupleCount S c N = Nat.card {r : ∀ i, Allowed S i // (∑ i, c i * (r i).val) = N} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Summing over all additive frequencies counts the actual residue tuples.
The product of sums is over the actual per-coordinate residue types. -/
theorem full_fourier_count (S : ι → Finset (ZMod q)) (c : ι → ZMod q) (N : ZMod q) :
    (∑ a : ZMod q, ZMod.stdAddChar (-(a*N)) *
      ∏ i, ∑ r : Allowed S i, ZMod.stdAddChar (a*(c i*r.val))) =
      (q : ℂ) * (tupleCount S c N : ℂ) := by
  classical
  calc
    _ = ∑ r : ∀ i, Allowed S i, ∑ a : ZMod q,
          ZMod.stdAddChar (a*((∑ i, c i*(r i).val)-N)) := by
      simp_rw [Fintype.prod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro a ha
      rw [← char_sum_to_product, ← AddChar.map_add_eq_mul]
      congr 1
      rw [mul_sub, Finset.mul_sum]
      ring
    _ = ∑ r : ∀ i, Allowed S i, if (∑ i, c i*(r i).val)=N then (q:ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
      simp [sub_eq_zero]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [tupleCount, mul_comm]

/-- Version with a common normalizing denominator (e.g. phi(q)). -/
theorem normalized_fourier_count (S : ι → Finset (ZMod q)) (c : ι → ZMod q)
    (N : ZMod q) (d : ℂ) :
    (∑ a : ZMod q, ZMod.stdAddChar (-(a*N)) *
      ∏ i, ((∑ r : Allowed S i, ZMod.stdAddChar (a*(c i*r.val))) / d)) =
      ((q : ℂ) * (tupleCount S c N : ℂ)) / d^(Fintype.card ι) := by
  classical
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← mul_div_assoc]
  rw [← Finset.sum_div, full_fourier_count]

#print axioms char_sum_to_product
#print axioms count_eq_fiber_card
#print axioms full_fourier_count
#print axioms normalized_fourier_count
end Kourovka.Analytic.FiniteFourier
