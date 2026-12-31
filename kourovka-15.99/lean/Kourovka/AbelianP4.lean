import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
Duet (local fact L1, abelian part). Every finite abelian group of order `p^4` is isomorphic to
`AbModel p c` for one of five count vectors `c`, where `c v` is the number of cyclic factors of
order `p^(v+1)`: `(1,1,1,1) ↔ ![4,0,0,0]`, `(2,1,1) ↔ ![2,1,0,0]`, `(2,2) ↔ ![0,2,0,0]`,
`(3,1) ↔ ![1,0,1,0]`, `(4) ↔ ![0,0,0,1]`.
-/

namespace Kourovka1599

/-- The abelian `p`-group with `c v` cyclic factors of order `p^(v+1)`. -/
abbrev AbModel (p : ℕ) (c : Fin 4 → ℕ) :=
  (x : Σ v : Fin 4, Fin (c v)) → ZMod (p ^ (x.1.val + 1))

theorem abelian_p4_exists {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ 4) :
    ∃ c : Fin 4 → ℕ, (c = ![4, 0, 0, 0] ∨ c = ![2, 1, 0, 0] ∨ c = ![0, 2, 0, 0] ∨
      c = ![1, 0, 1, 0] ∨ c = ![0, 0, 0, 1]) ∧ Nonempty (G ≃+ AbModel p c) := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let e1 : G ≃+ ((i : ι) → ZMod (n i)) := e.trans (DirectSum.addEquivProd _)
  have hcard : ∏ i, n i = p ^ 4 := by
    rw [← hG, Nat.card_congr e1.toEquiv, Nat.card_pi]
    simp [Nat.card_zmod]
  have hfac : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ n i = p ^ k := by
    intro i
    have hd : n i ∣ p ^ 4 := hcard ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    obtain ⟨k, hk, hki⟩ := (Nat.dvd_prime_pow hp).mp hd
    refine ⟨k, ?_, hk, hki⟩
    rcases Nat.eq_zero_or_pos k with rfl | h
    · have := hn i; rw [hki, pow_zero] at this; omega
    · exact h
  choose f hf1 hf4 hfn using hfac
  have hsum : ∑ i, f i = 4 := by
    have : p ^ (∑ i, f i) = p ^ 4 := by
      rw [← Finset.prod_pow_eq_pow_sum, ← hcard]
      exact Finset.prod_congr rfl (fun i _ => (hfn i).symm)
    exact Nat.pow_right_injective hp.two_le this
  let g : ι → Fin 4 := fun i => ⟨f i - 1, by have := hf4 i; omega⟩
  have hg : ∀ i, (g i).val + 1 = f i := fun i => by
    show f i - 1 + 1 = f i
    have := hf1 i; omega
  let cnt : Fin 4 → ℕ := fun v => Fintype.card {i // g i = v}
  let σ : ι ≃ Σ v : Fin 4, Fin (cnt v) :=
    (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight fun v => Fintype.equivFin _)
  have hσ : ∀ i, (σ i).1 = g i := fun i => rfl
  -- the isomorphism
  let e2 : ((i : ι) → ZMod (n i)) ≃+ ((i : ι) → ZMod (p ^ ((σ i).1.val + 1))) :=
    AddEquiv.piCongrRight fun i =>
      (ZMod.ringEquivCongr (by rw [hσ, hg, hfn])).toAddEquiv
  let e3 : ((i : ι) → ZMod (p ^ ((σ i).1.val + 1))) ≃+ AbModel p cnt :=
    (RingEquiv.piCongrLeft (fun x : Σ v : Fin 4, Fin (cnt v) => ZMod (p ^ (x.1.val + 1))) σ).toAddEquiv
  refine ⟨cnt, ?_, ⟨e1.trans (e2.trans e3)⟩⟩
  -- the counting equation
  have hcnt' : ∑ v : Fin 4, (v.val + 1) * cnt v = ∑ i, f i := by
    rw [← Finset.sum_fiberwise Finset.univ g f]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : ∀ i ∈ Finset.univ.filter (fun i => g i = v), f i = v.val + 1 := by
      intro i hi
      rw [← hg i, (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    show Fintype.card {i // g i = v} = _
    rw [Fintype.card_subtype]
  have hcnt := hcnt'.trans hsum
  rw [Fin.sum_univ_four] at hcnt
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hcnt
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3] at hcnt
  have e0 : cnt = ![cnt 0, cnt 1, cnt 2, cnt 3] := by
    funext v; fin_cases v <;> rfl
  rw [e0]
  generalize cnt 0 = c0 at hcnt ⊢
  generalize cnt 1 = c1 at hcnt ⊢
  generalize cnt 2 = c2 at hcnt ⊢
  generalize cnt 3 = c3 at hcnt ⊢
  have : (c0 = 4 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) ∨ (c0 = 2 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 0) ∨
      (c0 = 0 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = 0) ∨ (c0 = 1 ∧ c1 = 0 ∧ c2 = 1 ∧ c3 = 0) ∨
      (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 1) := by
    norm_num at hcnt
    have b3 : c3 ≤ 1 := by omega
    have b2 : c2 ≤ 1 := by omega
    have b1 : c1 ≤ 2 := by omega
    interval_cases c3 <;> interval_cases c2 <;> interval_cases c1 <;> omega
  rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp

#print axioms abelian_p4_exists

end Kourovka1599
