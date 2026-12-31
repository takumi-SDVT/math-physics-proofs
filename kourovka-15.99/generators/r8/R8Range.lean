import R8DAG
namespace R8DAG
abbrev CertifiedValue := { n : Nat // ValueReach n }

/-- A dense interval checked against the actual list of proof-carrying witnesses. -/
theorem certifiedRange (lo len : Nat) (cs : List CertifiedValue)
    (h : cs.map Subtype.val = List.range' lo len) :
    ∀ k, lo ≤ k → k < lo + len → ValueReach k := by
  intro k hklo hkhi
  have hm : k ∈ List.range' lo len := by
    apply List.mem_range'.mpr
    refine ⟨k-lo, by omega, ?_⟩
    simp only [Nat.one_mul]
    omega
  rw [← h] at hm
  rcases List.mem_map.mp hm with ⟨c, _, rfl⟩
  exact c.property

/-- Half-open interval composition, so no missing endpoint can pass a final join. -/
theorem rangeJoin (lo a b : Nat)
    (h₁ : ∀ k, lo ≤ k → k < lo+a → ValueReach k)
    (h₂ : ∀ k, lo+a ≤ k → k < lo+a+b → ValueReach k) :
    ∀ k, lo ≤ k → k < lo+(a+b) → ValueReach k := by
  intro k hk h
  by_cases hb : k < lo+a
  · exact h₁ k hk hb
  · exact h₂ k (by omega) (by omega)
#print axioms certifiedRange
#print axioms rangeJoin
end R8DAG
