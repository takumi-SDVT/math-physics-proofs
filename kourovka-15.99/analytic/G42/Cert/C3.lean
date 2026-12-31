import G42.RowCert

/-!
# G42 Mesh Chunk 3: `i ∈ [300, 400)`

Independent kernel-verified certificate bounding `∑ i ∈ Ico 300 400, E (rMesh i)`.
-/

namespace G42.Cert.C3

open G42 BigOperators

def sumHi : ℕ := 142268424

private theorem ok_0 : batch (fun i => epsInputOk (meshInput i)) 300 25 = true := by decide
private theorem ok_1 : batch (fun i => epsInputOk (meshInput i)) 325 25 = true := by decide
private theorem ok_2 : batch (fun i => epsInputOk (meshInput i)) 350 25 = true := by decide
private theorem ok_3 : batch (fun i => epsInputOk (meshInput i)) 375 25 = true := by decide

private theorem s0_le : sumMeshE 300 25 ≤ 75122284 := by decide
private theorem s1_le : sumMeshE 325 25 ≤ 38045176 := by decide
private theorem s2_le : sumMeshE 350 25 ≤ 19300359 := by decide
private theorem s3_le : sumMeshE 375 25 ≤ 9800605 := by decide

theorem sum_le :
    ∑ i ∈ Finset.Ico 300 400, E (rMesh i) ≤ (sumHi : ℝ) / S_E := by
  have h0 := sumMeshE_sound 300 25 (by decide) ok_0
  have h1 := sumMeshE_sound 325 25 (by decide) ok_1
  have h2 := sumMeshE_sound 350 25 (by decide) ok_2
  have h3 := sumMeshE_sound 375 25 (by decide) ok_3
  have hs0 : (sumMeshE 300 25 : ℝ) ≤ (75122284 : ℝ) := by exact_mod_cast s0_le
  have hs1 : (sumMeshE 325 25 : ℝ) ≤ (38045176 : ℝ) := by exact_mod_cast s1_le
  have hs2 : (sumMeshE 350 25 : ℝ) ≤ (19300359 : ℝ) := by exact_mod_cast s2_le
  have hs3 : (sumMeshE 375 25 : ℝ) ≤ (9800605 : ℝ) := by exact_mod_cast s3_le
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hsplit : Finset.Ico 300 400 =
      Finset.Ico 300 325 ∪ Finset.Ico 325 350 ∪
      Finset.Ico 350 375 ∪ Finset.Ico 375 400 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have hsum_eq : (sumHi : ℝ) = (75122284 : ℝ) + 38045176 + 19300359 + 9800605 := by
    unfold sumHi; norm_num
  have h0' : ∑ i ∈ Finset.Ico 300 325, E (rMesh i) ≤ (75122284 : ℝ) / S_E :=
    le_trans h0 (div_le_div_of_nonneg_right hs0 hSE.le)
  have h1' : ∑ i ∈ Finset.Ico 325 350, E (rMesh i) ≤ (38045176 : ℝ) / S_E :=
    le_trans h1 (div_le_div_of_nonneg_right hs1 hSE.le)
  have h2' : ∑ i ∈ Finset.Ico 350 375, E (rMesh i) ≤ (19300359 : ℝ) / S_E :=
    le_trans h2 (div_le_div_of_nonneg_right hs2 hSE.le)
  have h3' : ∑ i ∈ Finset.Ico 375 400, E (rMesh i) ≤ (9800605 : ℝ) / S_E :=
    le_trans h3 (div_le_div_of_nonneg_right hs3 hSE.le)
  rw [hsum_eq]
  simp only [add_div]
  linarith

end G42.Cert.C3
