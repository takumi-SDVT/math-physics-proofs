import G42.RowCert

/-!
# G42 Mesh Chunk 5: `i ∈ [500, 600)`

Independent kernel-verified certificate bounding `∑ i ∈ Ico 500 600, E (rMesh i)`.
-/

namespace G42.Cert.C5

open G42 BigOperators

def sumHi : ℕ := 626476

private theorem ok_0 : batch (fun i => epsInputOk (meshInput i)) 500 25 = true := by decide
private theorem ok_1 : batch (fun i => epsInputOk (meshInput i)) 525 25 = true := by decide
private theorem ok_2 : batch (fun i => epsInputOk (meshInput i)) 550 25 = true := by decide
private theorem ok_3 : batch (fun i => epsInputOk (meshInput i)) 575 25 = true := by decide

private theorem s0_le : sumMeshE 500 25 ≤ 330828 := by decide
private theorem s1_le : sumMeshE 525 25 ≤ 167706 := by decide
private theorem s2_le : sumMeshE 550 25 ≤ 84947 := by decide
private theorem s3_le : sumMeshE 575 25 ≤ 42995 := by decide

theorem sum_le :
    ∑ i ∈ Finset.Ico 500 600, E (rMesh i) ≤ (sumHi : ℝ) / S_E := by
  have h0 := sumMeshE_sound 500 25 (by decide) ok_0
  have h1 := sumMeshE_sound 525 25 (by decide) ok_1
  have h2 := sumMeshE_sound 550 25 (by decide) ok_2
  have h3 := sumMeshE_sound 575 25 (by decide) ok_3
  have hs0 : (sumMeshE 500 25 : ℝ) ≤ (330828 : ℝ) := by exact_mod_cast s0_le
  have hs1 : (sumMeshE 525 25 : ℝ) ≤ (167706 : ℝ) := by exact_mod_cast s1_le
  have hs2 : (sumMeshE 550 25 : ℝ) ≤ (84947 : ℝ) := by exact_mod_cast s2_le
  have hs3 : (sumMeshE 575 25 : ℝ) ≤ (42995 : ℝ) := by exact_mod_cast s3_le
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hsplit : Finset.Ico 500 600 =
      Finset.Ico 500 525 ∪ Finset.Ico 525 550 ∪
      Finset.Ico 550 575 ∪ Finset.Ico 575 600 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have hsum_eq : (sumHi : ℝ) = (330828 : ℝ) + 167706 + 84947 + 42995 := by
    unfold sumHi; norm_num
  have h0' : ∑ i ∈ Finset.Ico 500 525, E (rMesh i) ≤ (330828 : ℝ) / S_E :=
    le_trans h0 (div_le_div_of_nonneg_right hs0 hSE.le)
  have h1' : ∑ i ∈ Finset.Ico 525 550, E (rMesh i) ≤ (167706 : ℝ) / S_E :=
    le_trans h1 (div_le_div_of_nonneg_right hs1 hSE.le)
  have h2' : ∑ i ∈ Finset.Ico 550 575, E (rMesh i) ≤ (84947 : ℝ) / S_E :=
    le_trans h2 (div_le_div_of_nonneg_right hs2 hSE.le)
  have h3' : ∑ i ∈ Finset.Ico 575 600, E (rMesh i) ≤ (42995 : ℝ) / S_E :=
    le_trans h3 (div_le_div_of_nonneg_right hs3 hSE.le)
  rw [hsum_eq]
  simp only [add_div]
  linarith

end G42.Cert.C5
