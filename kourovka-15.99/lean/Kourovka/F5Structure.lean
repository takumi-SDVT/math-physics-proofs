import Kourovka.F5NormalHall
import Kourovka.F5SylowNormalInK
import Mathlib.GroupTheory.SemidirectProduct

/-!
Duet draft. F5 structure theorem: every group of order `A·R1^4·R2^4·R3^4` (under the F5 size,
squarefree and Sylow-counting conditions) is a semidirect product `K ⋊ H` with `H` cyclic of
order `A`, and every Sylow subgroup of `K` (orders `R1^4, R2^4, R3^4`) is normal in `K`.
-/

namespace Kourovka1599

open Subgroup

theorem f5_structure {G : Type*} [Group G] [Finite G] {A R1 R2 R3 : ℕ}
    (hR1 : R1.Prime) (hR2 : R2.Prime) (hR3 : R3.Prime)
    (hcard : Nat.card G = A * R1 ^ 4 * R2 ^ 4 * R3 ^ 4)
    (h1 : A < R1) (h2 : A * R1 ^ 4 < R2) (h3 : A * R1 ^ 4 * R2 ^ 4 < R3)
    (hsq : Squarefree A) (hcop : A.Coprime A.totient)
    (hc1 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R2 ^ a * R3 ^ b ≡ 1 [MOD R1])
    (hc2 : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a + b ≠ 0 → ¬ R1 ^ a * R3 ^ b ≡ 1 [MOD R2]) :
    ∃ (K H : Subgroup G) (_ : K.Normal), Nat.card K = R3 ^ 4 * R2 ^ 4 * R1 ^ 4 ∧
      Nat.card H = A ∧ IsCyclic H ∧ IsComplement' K H ∧
      Nonempty (K ⋊[(K.normalizerMonoidHom).comp
        (inclusion (K.normalizer_eq_top ▸ le_top))] H ≃* G) ∧
      (∀ (P : Sylow R1 K), (P : Subgroup K).Normal) ∧
      (∀ (P : Sylow R2 K), (P : Subgroup K).Normal) ∧
      (∀ (P : Sylow R3 K), (P : Subgroup K).Normal) := by
  obtain ⟨K, H, hKn, hK, hH, hc, hcyc⟩ := f5_normal_hall hR1 hR2 hR3 hcard h1 h2 h3 hsq hcop
  have p1 := pow_pos hR1.pos 4
  have p2 := pow_pos hR2.pos 4
  have hA : 0 < A := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
  have r12 : R1 < R2 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow (by norm_num) R1) (Nat.le_mul_of_pos_left _ hA)) h2
  have r23 : R2 < R3 := lt_of_le_of_lt
    (le_trans (Nat.le_self_pow (by norm_num) R2) (Nat.le_mul_of_pos_left _ (by positivity))) h3
  refine ⟨K, H, hKn, hK, hH, hcyc, hc, ⟨SemidirectProduct.mulEquivSubgroup hc⟩, ?_, ?_, ?_⟩
  · have : Fact R1.Prime := ⟨hR1⟩
    intro P
    exact sylow_normal_three_primes hR2 hR3 (by rw [hK]; ring) (by omega) (by omega) hc1 P
  · have : Fact R2.Prime := ⟨hR2⟩
    intro P
    exact sylow_normal_three_primes hR1 hR3 (by rw [hK]; ring) (by omega) (by omega) hc2 P
  · have : Fact R3.Prime := ⟨hR3⟩
    intro P
    have hlt : R1 ^ 4 * R2 ^ 4 < R3 := by
      have : R1 ^ 4 * R2 ^ 4 ≤ A * R1 ^ 4 * R2 ^ 4 := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hA
      omega
    exact sylow_normal_three_primes hR1 hR2 (by rw [hK]; ring) (by omega) (by omega)
      (cong_condition_of_large hR1 hR2 hlt) P

#print axioms f5_structure

end Kourovka1599
