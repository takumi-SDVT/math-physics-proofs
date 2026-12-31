import Kourovka.SeedPackedEntries
namespace Kourovka1599.Bridge

/-- A contiguous half-open range with seven genuinely distinct base pairs at each point. -/
def SeedRange (X U W : Nat) : Prop :=
  ∀ R : Nat, U ≤ R → R < U+W →
    ∃ pairs : List (Nat × Nat), pairs.Nodup ∧ 7 ≤ pairs.length ∧
      ∀ ab ∈ pairs, BaseCandidate X R ab

theorem seedRange_join {X U W V : Nat}
    (h₁ : SeedRange X U W) (h₂ : SeedRange X (U+W) V) :
    SeedRange X U (W+V) := by
  intro R hL hH
  by_cases h : R < U+W
  · exact h₁ R hL h
  · exact h₂ R (by omega) (by omega)

theorem seedData_of_ranges {X U V N W : Nat} (hW : 0<W)
    (hend : V < U+N*W)
    (h : ∀ i : Fin N, SeedRange X (U+i.val*W) W) :
    SeedData X U V := by
  intro R hL hH
  let i := (R-U)/W
  have hi : i<N := by
    exact (Nat.div_lt_iff_lt_mul hW).2 (by omega)
  have himul : i*W ≤ R-U := Nat.div_mul_le_self _ _
  have hrem := Nat.mod_lt (R-U) hW
  have he := Nat.mod_add_div (R-U) W
  have hiL : U+i*W ≤ R := by omega
  have hiH : R < U+i*W+W := by
    change (R-U)%W+W*i=R-U at he
    rw [Nat.mul_comm W i] at he
    omega
  exact h ⟨i,hi⟩ R hiL hiH

#print axioms seedRange_join
#print axioms seedData_of_ranges
end Kourovka1599.Bridge
