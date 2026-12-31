import Project
open scoped ArithmeticFunction.vonMangoldt
namespace A17
theorem support (X a : ℝ) (χ : Ch) (n : ℕ)
    (hn : twist X a χ n ≠ twist X a χ.primitiveCharacter n) :
    n ∈ Set.range (fun k : ℕ => 2^k : ℕ → ℕ) ∨ n ∈ Set.range (fun k : ℕ => 3^k : ℕ → ℕ) := by
  have h : Λ n ≠ 0 := by
    intro h
    exact hn (by simp [twist,W,h])
  have nc : ¬n.Coprime 12 := by
    intro hc
    have e := χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime
    push_cast at e
    exact hn (by unfold twist; rw [e])
  obtain ⟨p,k,hp,_,rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h
  have pr := Nat.prime_iff.mpr hp
  have dvd : p ∣ 12 := by
    by_contra h
    exact nc (((pr.coprime_iff_not_dvd).mpr h).pow_left k)
  rw [show 12 = 2*(2*3) by decide, pr.dvd_mul, pr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq pr Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq pr Nat.prime_three] at dvd
  rcases dvd with rfl|rfl|rfl
  · exact Or.inl ⟨k,rfl⟩
  · exact Or.inl ⟨k,rfl⟩
  · exact Or.inr ⟨k,rfl⟩
#print axioms support
end A17
