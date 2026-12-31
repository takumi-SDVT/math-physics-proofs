import Kourovka.Analytic.ActualCoeffExact

namespace Kourovka.Analytic
open scoped BigOperators

/-- Exact telescoping product error; no division by a main coefficient,
so zero main coefficients are handled without exceptions. -/
theorem norm_prod_perturbation {ι : Type*} (s : Finset ι)
    (z e : ι → ℂ) (a b : ι → ℝ)
    (ha : ∀ i∈s, ‖z i‖ ≤ a i) (hb : ∀ i∈s, ‖e i‖ ≤ b i) :
    ‖(∏ i∈s,(z i+e i)) - ∏ i∈s,z i‖ ≤
      (∏ i∈s,(a i+b i)) - ∏ i∈s,a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hat : ∀ j∈t, ‖z j‖≤a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hbt : ∀ j∈t, ‖e j‖≤b j := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hbi := hb i (Finset.mem_insert_self i t)
    have hnonA : 0≤a i := (norm_nonneg _).trans hai
    have hnonB : 0≤b i := (norm_nonneg _).trans hbi
    have hdt := ih hat hbt
    have ht : ‖∏ j∈t,z j‖≤∏ j∈t,a j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) hat
    have heq : (z i+e i)*(∏ j∈t,(z j+e j))-z i*(∏ j∈t,z j) =
        (z i+e i)*((∏ j∈t,(z j+e j))-(∏ j∈t,z j))+e i*(∏ j∈t,z j) := by ring
    simp only [Finset.prod_insert hi]
    rw [heq]
    calc
      _ ≤ ‖(z i+e i)*((∏ j∈t,(z j+e j))-(∏ j∈t,z j))‖ + ‖e i*(∏ j∈t,z j)‖ :=
        norm_add_le _ _
      _ ≤ (a i+b i)*((∏ j∈t,(a j+b j))-(∏ j∈t,a j)) + b i*(∏ j∈t,a j) := by
        simp only [norm_mul]
        apply add_le_add
        · exact mul_le_mul ((norm_add_le _ _).trans (add_le_add hai hbi)) hdt (norm_nonneg _) (add_nonneg hnonA hnonB)
        · exact mul_le_mul hbi ht (norm_nonneg _) hnonB
      _ = _ := by ring

#print axioms norm_prod_perturbation
end Kourovka.Analytic
