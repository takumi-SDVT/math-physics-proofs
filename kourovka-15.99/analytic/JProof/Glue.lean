import JProof.Entry
namespace Cert
def Covered (f : ℕ → Bool) (a n : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a+n → f i = true
theorem segment {f : ℕ → Bool} {a n : ℕ} (h : batch f a n = true) :
    Covered f a n := fun _ lo hi => batch_spec h lo hi
theorem link {f : ℕ → Bool} {a n m : ℕ} (l : Covered f a n)
    (r : Covered f (a+n) m) : Covered f a (n+m) := by
  intro i lo hi
  by_cases h : i < a+n
  · exact l i lo h
  exact r i (le_of_not_gt h) (by omega)
theorem passFromRows (a : Covered (testS W 12 A) 0 2000)
    (b' : Covered (testS W 7 B) 0 2000) (c : Covered (testB C) 0 2000) :
    1.54 < J := by
  have ea := starEntries A 12 (by decide) (fun i hi => a i (Nat.zero_le _) hi)
  have eb := starEntries B 7 (by decide) (fun i hi => b' i (Nat.zero_le _) hi)
  have ec := bulletEntries C (fun i hi => c i (Nat.zero_le _) hi)
  rw [show width 12 = 12/100 by norm_num [width]] at ea
  rw [show width 7 = 7/100 by norm_num [width]] at eb
  rw [show width 25 = 25/100 by norm_num [width]] at ec
  exact reduceJ ea eb ec
#print axioms passFromRows
end Cert
