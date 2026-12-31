import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Strengthened auxiliary-prime selection for F5

The actor primes are a finset, with product `A`. The three residue functions
can be any representatives of the prescribed nonzero actor residues.
The final two conjuncts of `exists_f5_auxiliary_primes` are `hc1` and `hc2`
from `Kourovka1599.f5_structure`.
-/

namespace Kourovka1599

open scoped BigOperators

private theorem crt_coprime {m n x y : ℕ} (hmn : m.Coprime n)
    (hx : x.Coprime m) (hy : y.Coprime n) :
    ∃ z : ℕ, z.Coprime (m * n) ∧ z ≡ x [MOD m] ∧ z ≡ y [MOD n] := by
  obtain ⟨z, hzx, hzy⟩ := Nat.chineseRemainder hmn x y
  refine ⟨z, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩, hzx, hzy⟩
  · change z.gcd m = 1
    rw [hzx.gcd_eq]
    exact hx
  · change z.gcd n = 1
    rw [hzy.gcd_eq]
    exact hy

/-- Combine the reduced residue classes at the distinct actor primes. -/
theorem exists_f5_actor_residue (S : Finset ℕ) (r : ℕ → ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hr : ∀ p ∈ S, ¬ p ∣ r p) :
    ∃ z : ℕ, z.Coprime (∏ p ∈ S, p) ∧ ∀ p ∈ S, z ≡ r p [MOD p] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert p S hp ih =>
    have hp' := hprime p (Finset.mem_insert_self _ _)
    obtain ⟨x, hx, hxres⟩ := ih
      (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
      (fun q hq => hr q (Finset.mem_insert_of_mem hq))
    have hcop : p.Coprime (∏ q ∈ S, q) := hp'.coprime_iff_not_dvd.mpr (by
      intro hd
      obtain ⟨q, hq, hdq⟩ := (hp'.prime.dvd_finsetProd_iff _).mp hd
      have hq' := hprime q (Finset.mem_insert_of_mem hq)
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp' hq').mp hdq
      exact hp (hpq ▸ hq))
    have hres : (r p).Coprime p :=
      (hp'.coprime_iff_not_dvd.mpr (hr p (Finset.mem_insert_self _ _))).symm
    obtain ⟨z, hz, hzp, hzx⟩ := crt_coprime hcop hres hx
    rw [Finset.prod_insert hp]
    refine ⟨z, hz, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hzp
    · exact (hzx.of_dvd (Finset.dvd_prod_of_mem _ hq)).trans (hxres q hq)

/-- Dirichlet lifting of two coprime reduced residue classes beyond a common bound. -/
theorem exists_f5_prime_crt (B : ℕ) {m n x y : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n)
    (hx : x.Coprime m) (hy : y.Coprime n) :
    ∃ R > B, R.Prime ∧ R ≡ x [MOD m] ∧ R ≡ y [MOD n] := by
  obtain ⟨z, hz, hzx, hzy⟩ := crt_coprime hmn hx hy
  obtain ⟨R, hR, hprime, hRz⟩ := Nat.forall_exists_prime_gt_and_modEq B (mul_ne_zero hm hn) hz
  exact ⟨R, hR, hprime, (hRz.of_dvd (dvd_mul_right _ _)).trans hzx,
    (hRz.of_dvd (dvd_mul_left _ _)).trans hzy⟩

/-- The twenty root sets have total cardinality at most
`5 * (1 + 2 + 3 + 4) = 50`, so a nonzero element avoids all of them. -/
theorem exists_f5_avoiding_residue {F : Type*} [Field F] [Fintype F] {c : F}
    (hc : c ≠ 0) (hF : 50 < Fintype.card F - 1) :
    ∃ t : F, t ≠ 0 ∧ ∀ a b : ℕ, a ≤ 4 → 1 ≤ b → b ≤ 4 → c ^ a * t ^ b ≠ 1 := by
  classical
  let roots (i : Fin 5 × Fin 4) : Finset F :=
    (Polynomial.nthRoots (i.2.val + 1) (c ^ i.1.val)⁻¹).toFinset
  let bad : Finset F := Finset.univ.biUnion roots
  have hbad : bad.card ≤ 50 := calc
    bad.card ≤ ∑ i : Fin 5 × Fin 4, (roots i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin 5 × Fin 4, (i.2.val + 1) := by
      apply Finset.sum_le_sum
      intro i _
      exact (Multiset.toFinset_card_le _).trans
        (Polynomial.card_roots_X_pow_sub_C (Nat.succ_pos _) _)
    _ = 50 := by
      rw [Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_succ]
  have hlt : bad.card < (Finset.univ.erase (0 : F)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    exact hbad.trans_lt hF
  obtain ⟨t, ht, htbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, (Finset.mem_erase.mp ht).1, ?_⟩
  intro a b ha hb hb4 he
  have hpow : t ^ b = (c ^ a)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero a hc)
    rw [he, mul_inv_cancel₀ (pow_ne_zero a hc)]
  let i : Fin 5 × Fin 4 := (⟨a, by omega⟩, ⟨b - 1, by omega⟩)
  have hi : i.2.val + 1 = b := by dsimp [i]; omega
  apply htbad
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
  change t ∈ (Polynomial.nthRoots (i.2.val + 1) (c ^ i.1.val)⁻¹).toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.succ_pos _)]
  change t ^ (i.2.val + 1) = (c ^ a)⁻¹
  rw [hi]
  exact hpow

private theorem prime_coprime_of_lt {a p : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) :
    a.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun hd => (Nat.le_of_dvd ha hd).not_gt hlt).symm

/-- Choose the auxiliary primes with the original actor residues and the strengthened
CRT conditions. The witness `g` represents a primitive root modulo `R1`. -/
theorem exists_f5_auxiliary_primes (S : Finset ℕ) (r1 r2 r3 : ℕ → ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (hr1 : ∀ p ∈ S, ¬ p ∣ r1 p) (hr2 : ∀ p ∈ S, ¬ p ∣ r2 p)
    (hr3 : ∀ p ∈ S, ¬ p ∣ r3 p) :
    let A := ∏ p ∈ S, p
    ∃ R1 R2 R3 g t : ℕ,
      R1.Prime ∧ R2.Prime ∧ R3.Prime ∧
      A < R1 ∧ A * R1 ^ 4 < R2 ∧ A * R1 ^ 4 * R2 ^ 4 < R3 ∧
      (∀ p ∈ S, R1 ≡ r1 p [MOD p] ∧ R2 ≡ r2 p [MOD p] ∧ R3 ≡ r3 p [MOD p]) ∧
      orderOf (g : ZMod R1) = R1 - 1 ∧
      R2 ≡ g [MOD R1] ∧ R3 ≡ g ^ 5 [MOD R1] ∧ R3 ≡ t [MOD R2] ∧
      ¬ R2 ∣ t ∧
      (∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1]) ∧
      (∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2]) := by
  let A := ∏ p ∈ S, p
  change ∃ R1 R2 R3 g t : ℕ, _
  have hA : 0 < A := Finset.prod_pos fun p hp => (hprime p hp).pos
  obtain ⟨x1, hx1, hres1⟩ := exists_f5_actor_residue S r1 hprime hr1
  obtain ⟨x2, hx2, hres2⟩ := exists_f5_actor_residue S r2 hprime hr2
  obtain ⟨x3, hx3, hres3⟩ := exists_f5_actor_residue S r3 hprime hr3
  obtain ⟨R1, hR1, hP1, hR1x⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max A 25) hA.ne' hx1
  have h1 : A < R1 := (le_max_left _ _).trans_lt hR1
  have h25 : 25 < R1 := (le_max_right _ _).trans_lt hR1
  have hcA1 : A.Coprime R1 := prime_coprime_of_lt hP1 hA h1
  let _ : Fact R1.Prime := ⟨hP1⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod R1)ˣ)
  let g := (u : ZMod R1).val
  have hg : (g : ZMod R1) = (u : ZMod R1) := ZMod.natCast_zmod_val _
  have hgord : orderOf (g : ZMod R1) = R1 - 1 := by
    rw [hg, orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      ZMod.card_units]
  have hgc : g.Coprime R1 := (ZMod.isUnit_iff_coprime _ _).mp (hg ▸ u.isUnit)
  obtain ⟨R2, hR2, hP2, hR2x, hR2g⟩ := exists_f5_prime_crt (max (A * R1 ^ 4) 51)
    hA.ne' hP1.ne_zero hcA1 hx2 hgc
  have h2 : A * R1 ^ 4 < R2 := (le_max_left _ _).trans_lt hR2
  have h51 : 51 < R2 := (le_max_right _ _).trans_lt hR2
  have hpow : R1 ^ 4 < R2 := (Nat.le_mul_of_pos_left _ hA).trans_lt h2
  have h12 : R1 < R2 := (Nat.le_self_pow (by decide : 4 ≠ 0) R1).trans_lt hpow
  have hcA2 : A.Coprime R2 := prime_coprime_of_lt hP2 hA (h1.trans h12)
  have hc12 : R1.Coprime R2 := prime_coprime_of_lt hP2 hP1.pos h12
  let _ : Fact R2.Prime := ⟨hP2⟩
  have hR1nz : (R1 : ZMod R2) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (fun hd => (Nat.le_of_dvd hP1.pos hd).not_gt h12)
  obtain ⟨v, hv, havoid⟩ := exists_f5_avoiding_residue hR1nz (by rw [ZMod.card]; omega)
  let t := v.val
  have ht : (t : ZMod R2) = v := ZMod.natCast_zmod_val _
  have htc : t.Coprime R2 :=
    (ZMod.isUnit_iff_coprime _ _).mp (ht.symm ▸ isUnit_iff_ne_zero.mpr hv)
  have hg5 : (g ^ 5).Coprime R1 := (Nat.coprime_pow_left_iff (by decide) _ _).mpr hgc
  obtain ⟨x31, hx31, hx31x, hx31g⟩ := crt_coprime hcA1 hx3 hg5
  obtain ⟨R3, h3, hP3, hR3x31, hR3t⟩ := exists_f5_prime_crt (A * R1 ^ 4 * R2 ^ 4)
    (mul_ne_zero hA.ne' hP1.ne_zero) hP2.ne_zero (Nat.coprime_mul_iff_left.mpr ⟨hcA2, hc12⟩)
    hx31 htc
  have hR3g := (hR3x31.of_dvd (dvd_mul_left _ _)).trans hx31g
  have hR3x := (hR3x31.of_dvd (dvd_mul_right _ _)).trans hx31x
  refine ⟨R1, R2, R3, g, t, hP1, hP2, hP3, h1, h2, h3, ?_, hgord, hR2g, hR3g,
    hR3t, (hP2.coprime_iff_not_dvd.mp htc.symm), ?_, ?_⟩
  · intro p hp
    have hd : p ∣ A := Finset.dvd_prod_of_mem _ hp
    exact ⟨(hR1x.of_dvd hd).trans (hres1 p hp), (hR2x.of_dvd hd).trans (hres2 p hp),
      (hR3x.of_dvd hd).trans (hres3 p hp)⟩
  · intro a b ha hb hab h
    have h2g := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hR2g
    have h3g := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hR3g
    have he : (R2 : ZMod R1)^a * (R3 : ZMod R1)^b = 1 := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    rw [h2g, h3g, Nat.cast_pow, ← pow_mul, ← pow_add] at he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [hgord] at hd
    have hpos : 0 < a + 5 * b := by omega
    have hle := Nat.le_of_dvd hpos hd
    omega
  · intro a b ha hb hab h
    by_cases hb0 : b = 0
    · subst b
      simp only [pow_zero, mul_one] at h
      have hlt : R1 ^ a < R2 := (Nat.pow_le_pow_right hP1.pos ha).trans_lt hpow
      have hgt : 1 < R1 ^ a := one_lt_pow₀ hP1.one_lt (by omega)
      have he := h
      change R1 ^ a % R2 = 1 % R2 at he
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hP2.one_lt] at he
      omega
    · have h3t := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hR3t
      have he : (R1 : ZMod R2)^a * (R3 : ZMod R2)^b = 1 := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rw [h3t, ht] at he
      exact havoid a b ha (by omega) hb he

#print axioms crt_coprime
#print axioms prime_coprime_of_lt
#print axioms exists_f5_actor_residue
#print axioms exists_f5_prime_crt
#print axioms exists_f5_avoiding_residue
#print axioms exists_f5_auxiliary_primes

end Kourovka1599
