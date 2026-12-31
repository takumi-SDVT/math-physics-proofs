import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Abel

/-!
# Nilpotent powers and norms

The endomorphism ring uses addition pointwise and multiplication by composition.
-/

open scoped BigOperators

namespace Kourovka.A5.ChainNorm

variable {D : Type*} [AddCommGroup D]

/-- The endomorphism obtained by adding the identity to `N`. -/
def T (N : AddMonoid.End D) : AddMonoid.End D := 1 + N

/-- The binomial expansion truncates after its quadratic term. -/
theorem pow_eq (N : AddMonoid.End D) (hN : N ^ 3 = 0) (i : ℕ) :
    (T N) ^ i = 1 + i • N + i.choose 2 • N ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hchoose : (i + 1).choose 2 = i + i.choose 2 := by
      rw [Nat.choose_succ_succ i 1, Nat.choose_one_right]
    rw [pow_succ, ih, T, hchoose, add_smul, add_smul, one_nsmul]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, ← pow_two N,
      ← pow_succ N 2, hN, smul_zero, add_zero]
    abel

private theorem nsmul_eq_zero_of_dvd {p k : ℕ} (X : AddMonoid.End D)
    (hX : p • X = 0) (h : p ∣ k) : k • X = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [mul_nsmul, hX, smul_zero]

private theorem nsmul_sq_eq_zero (N : AddMonoid.End D) {p : ℕ} (hpN : p • N = 0) :
    p • N ^ 2 = 0 := by
  rw [pow_two, ← smul_mul_assoc, hpN, zero_mul]

/-- For a prime `p > 3` annihilating `N`, the endomorphism `T N` has `p`th power one. -/
theorem pow_prime_eq_one (N : AddMonoid.End D) (hN : N ^ 3 = 0) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hpN : p • N = 0) :
    (T N) ^ p = 1 := by
  have hchoose := hp.dvd_choose_self (k := 2) (by decide) (Nat.lt_trans (by decide) hp3)
  rw [pow_eq N hN, hpN,
    nsmul_eq_zero_of_dvd (N ^ 2) (nsmul_sq_eq_zero N hpN) hchoose, add_zero, add_zero]

/-- The order relation implies that `T N` is invertible under composition. -/
theorem isUnit_T (N : AddMonoid.End D) (hN : N ^ 3 = 0) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hpN : p • N = 0) :
    IsUnit (T N) := by
  apply (isUnit_pow_iff (a := T N) hp.ne_zero).mp
  rw [pow_prime_eq_one N hN hp hp3 hpN]
  exact isUnit_one

/-- The change of generator replaces the nilpotent increment by a quadratic polynomial. -/
theorem pow_sub_one (N : AddMonoid.End D) (hN : N ^ 3 = 0) (u : ℕ) :
    (T N) ^ u - 1 = u • N + u.choose 2 • N ^ 2 := by
  rw [pow_eq N hN]
  abel

private theorem pow_four_eq_zero (N : AddMonoid.End D) (hN : N ^ 3 = 0) :
    N ^ 4 = 0 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hN, zero_mul]

/-- The square of the new increment depends only on its linear term. -/
theorem pow_sub_one_sq (N : AddMonoid.End D) (hN : N ^ 3 = 0) (u : ℕ) :
    ((T N) ^ u - 1) ^ 2 = u ^ 2 • N ^ 2 := by
  rw [pow_sub_one N hN, pow_two (u • N + u.choose 2 • N ^ 2)]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two N,
    ← pow_succ N 2, ← pow_succ' N 2, ← pow_add N 2 2, hN, pow_four_eq_zero N hN, smul_zero,
    add_zero, pow_two u]

private theorem sum_range_choose (n k : ℕ) :
    (∑ i ∈ Finset.range n, i.choose k) = n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private theorem sum_range_nsmul (f : ℕ → ℕ) (n : ℕ) (X : AddMonoid.End D) :
    (∑ i ∈ Finset.range n, f i • X) = (∑ i ∈ Finset.range n, f i) • X := by
  simp only [nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]

/-- The norm at `T N` is multiplication by `p`. -/
theorem norm_one (N : AddMonoid.End D) (hN : N ^ 3 = 0) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hpN : p • N = 0) (v : D) :
    (∑ i ∈ Finset.range p, ((T N) ^ i) v) = p • v := by
  have hchoose2 := hp.dvd_choose_self (k := 2) (by decide) (Nat.lt_trans (by decide) hp3)
  have hchoose3 := hp.dvd_choose_self (k := 3) (by decide) hp3
  have hN2 := nsmul_sq_eq_zero N hpN
  have hlinear : (∑ i ∈ Finset.range p, i) = p.choose 2 := by
    simpa only [Nat.choose_one_right] using (sum_range_choose p 1)
  have hsum : (∑ i ∈ Finset.range p, (T N) ^ i) = p • 1 := by
    simp only [pow_eq N hN, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      sum_range_nsmul, hlinear, sum_range_choose,
      nsmul_eq_zero_of_dvd N hpN hchoose2, nsmul_eq_zero_of_dvd (N ^ 2) hN2 hchoose3,
      add_zero]
  calc
    (∑ i ∈ Finset.range p, ((T N) ^ i) v) = (∑ i ∈ Finset.range p, (T N) ^ i) v :=
      (AddMonoidHom.finsetSum_apply (fun i : ℕ => (T N) ^ i) (Finset.range p) v).symm
    _ = p • v := by
      rw [hsum]
      rfl

/-- The norm stays the same after replacing `T N` by any natural power. -/
theorem norm_pow (N : AddMonoid.End D) (hN : N ^ 3 = 0) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hpN : p • N = 0) (u : ℕ) (v : D) :
    (∑ i ∈ Finset.range p, ((T N) ^ (i * u)) v) = p • v := by
  let M := (T N) ^ u - 1
  have hM : T M = (T N) ^ u := by
    change 1 + ((T N) ^ u - 1) = (T N) ^ u
    abel
  have hM3 : M ^ 3 = 0 := by
    change ((T N) ^ u - 1) ^ 3 = 0
    rw [pow_succ _ 2, pow_sub_one_sq N hN, pow_sub_one N hN]
    simp only [mul_add, smul_mul_assoc, mul_smul_comm, ← pow_succ N 2, ← pow_add N 2 2,
      hN, pow_four_eq_zero N hN, smul_zero, add_zero]
  have hpM : p • M = 0 := by
    change p • ((T N) ^ u - 1) = 0
    have hscaled (k : ℕ) (X : AddMonoid.End D) (hX : p • X = 0) : p • (k • X) = 0 := by
      rw [← mul_nsmul, Nat.mul_comm k p, mul_nsmul, hX, smul_zero]
    rw [pow_sub_one N hN, smul_add, hscaled u N hpN,
      hscaled (u.choose 2) (N ^ 2) (nsmul_sq_eq_zero N hpN), add_zero]
  simpa only [hM, ← pow_mul, Nat.mul_comm u] using norm_one M hM3 hp hp3 hpM v

/-- The Branch II.4 norm for an exponent coprime to the prime `p`. -/
theorem norm (N : AddMonoid.End D) (hN : N ^ 3 = 0) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hpN : p • N = 0) (u : ℕ) (_hu : ¬ p ∣ u) (v : D) :
    (∑ i ∈ Finset.range p, ((T N) ^ (i * u)) v) = p • v :=
  norm_pow N hN hp hp3 hpN u v

end Kourovka.A5.ChainNorm
