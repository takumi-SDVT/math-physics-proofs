import G42.RowCert

/-!
# G42 Mesh Chunk 4: `i ∈ [400, 500)`

Independent kernel-verified certificate bounding `∑ i ∈ Ico 400 500, E (rMesh i)`.
-/

namespace G42.Cert.C4

open G42 BigOperators

def sumHi : ℕ := 9444939

private theorem ok_0 : batch (fun i => epsInputOk (meshInput i)) 400 25 = true := by decide
private theorem ok_1 : batch (fun i => epsInputOk (meshInput i)) 425 25 = true := by decide
private theorem ok_2 : batch (fun i => epsInputOk (meshInput i)) 450 25 = true := by decide
private theorem ok_3 : batch (fun i => epsInputOk (meshInput i)) 475 25 = true := by decide

private theorem s0_le : sumMeshE 400 25 ≤ 4978826 := by decide
private theorem s1_le : sumMeshE 425 25 ≤ 2529362 := by decide
private theorem s2_le : sumMeshE 450 25 ≤ 1284627 := by decide
private theorem s3_le : sumMeshE 475 25 ≤ 652124 := by decide

theorem sum_le :
    ∑ i ∈ Finset.Ico 400 500, E (rMesh i) ≤ (sumHi : ℝ) / S_E := by
  have h0 := sumMeshE_sound 400 25 (by decide) ok_0
  have h1 := sumMeshE_sound 425 25 (by decide) ok_1
  have h2 := sumMeshE_sound 450 25 (by decide) ok_2
  have h3 := sumMeshE_sound 475 25 (by decide) ok_3
  have hs0 : (sumMeshE 400 25 : ℝ) ≤ (4978826 : ℝ) := by exact_mod_cast s0_le
  have hs1 : (sumMeshE 425 25 : ℝ) ≤ (2529362 : ℝ) := by exact_mod_cast s1_le
  have hs2 : (sumMeshE 450 25 : ℝ) ≤ (1284627 : ℝ) := by exact_mod_cast s2_le
  have hs3 : (sumMeshE 475 25 : ℝ) ≤ (652124 : ℝ) := by exact_mod_cast s3_le
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hsplit : Finset.Ico 400 500 =
      Finset.Ico 400 425 ∪ Finset.Ico 425 450 ∪
      Finset.Ico 450 475 ∪ Finset.Ico 475 500 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have hsum_eq : (sumHi : ℝ) = (4978826 : ℝ) + 2529362 + 1284627 + 652124 := by
    unfold sumHi; norm_num
  have h0' : ∑ i ∈ Finset.Ico 400 425, E (rMesh i) ≤ (4978826 : ℝ) / S_E :=
    le_trans h0 (div_le_div_of_nonneg_right hs0 hSE.le)
  have h1' : ∑ i ∈ Finset.Ico 425 450, E (rMesh i) ≤ (2529362 : ℝ) / S_E :=
    le_trans h1 (div_le_div_of_nonneg_right hs1 hSE.le)
  have h2' : ∑ i ∈ Finset.Ico 450 475, E (rMesh i) ≤ (1284627 : ℝ) / S_E :=
    le_trans h2 (div_le_div_of_nonneg_right hs2 hSE.le)
  have h3' : ∑ i ∈ Finset.Ico 475 500, E (rMesh i) ≤ (652124 : ℝ) / S_E :=
    le_trans h3 (div_le_div_of_nonneg_right hs3 hSE.le)
  rw [hsum_eq]
  simp only [add_div]
  linarith

end G42.Cert.C4
