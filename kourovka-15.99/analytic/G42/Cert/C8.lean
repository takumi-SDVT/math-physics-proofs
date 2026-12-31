import G42.RowCert

/-!
# G42 Mesh Chunk 8: `i ∈ [800, 900)`

Independent kernel-verified certificate bounding `∑ i ∈ Ico 800 900, E (rMesh i)`.
-/

namespace G42.Cert.C8

open G42 BigOperators

def sumHi : ℕ := 217

private theorem ok_0 : batch (fun i => epsInputOk (meshInput i)) 800 25 = true := by decide
private theorem ok_1 : batch (fun i => epsInputOk (meshInput i)) 825 25 = true := by decide
private theorem ok_2 : batch (fun i => epsInputOk (meshInput i)) 850 25 = true := by decide
private theorem ok_3 : batch (fun i => epsInputOk (meshInput i)) 875 25 = true := by decide

private theorem s0_le : sumMeshE 800 25 ≤ 101 := by decide
private theorem s1_le : sumMeshE 825 25 ≤ 58 := by decide
private theorem s2_le : sumMeshE 850 25 ≤ 33 := by decide
private theorem s3_le : sumMeshE 875 25 ≤ 25 := by decide

theorem sum_le :
    ∑ i ∈ Finset.Ico 800 900, E (rMesh i) ≤ (sumHi : ℝ) / S_E := by
  have h0 := sumMeshE_sound 800 25 (by decide) ok_0
  have h1 := sumMeshE_sound 825 25 (by decide) ok_1
  have h2 := sumMeshE_sound 850 25 (by decide) ok_2
  have h3 := sumMeshE_sound 875 25 (by decide) ok_3
  have hs0 : (sumMeshE 800 25 : ℝ) ≤ (101 : ℝ) := by exact_mod_cast s0_le
  have hs1 : (sumMeshE 825 25 : ℝ) ≤ (58 : ℝ) := by exact_mod_cast s1_le
  have hs2 : (sumMeshE 850 25 : ℝ) ≤ (33 : ℝ) := by exact_mod_cast s2_le
  have hs3 : (sumMeshE 875 25 : ℝ) ≤ (25 : ℝ) := by exact_mod_cast s3_le
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hsplit : Finset.Ico 800 900 =
      Finset.Ico 800 825 ∪ Finset.Ico 825 850 ∪
      Finset.Ico 850 875 ∪ Finset.Ico 875 900 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have hsum_eq : (sumHi : ℝ) = (101 : ℝ) + 58 + 33 + 25 := by
    unfold sumHi; norm_num
  have h0' : ∑ i ∈ Finset.Ico 800 825, E (rMesh i) ≤ (101 : ℝ) / S_E :=
    le_trans h0 (div_le_div_of_nonneg_right hs0 hSE.le)
  have h1' : ∑ i ∈ Finset.Ico 825 850, E (rMesh i) ≤ (58 : ℝ) / S_E :=
    le_trans h1 (div_le_div_of_nonneg_right hs1 hSE.le)
  have h2' : ∑ i ∈ Finset.Ico 850 875, E (rMesh i) ≤ (33 : ℝ) / S_E :=
    le_trans h2 (div_le_div_of_nonneg_right hs2 hSE.le)
  have h3' : ∑ i ∈ Finset.Ico 875 900, E (rMesh i) ≤ (25 : ℝ) / S_E :=
    le_trans h3 (div_le_div_of_nonneg_right hs3 hSE.le)
  rw [hsum_eq]
  simp only [add_div]
  linarith

end G42.Cert.C8
