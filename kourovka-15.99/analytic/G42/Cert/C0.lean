import G42.RowCert

/-!
# G42 Mesh Chunk 0: `i ∈ [0, 100)`

Independent kernel-verified certificate bounding `∑ i ∈ Ico 0 100, E (rMesh i)`.
-/

namespace G42.Cert.C0

open G42 BigOperators

def sumHi : ℕ := 373092696772

private theorem ok_0 : batch (fun i => epsInputOk (meshInput i)) 0 25 = true := by decide
private theorem ok_1 : batch (fun i => epsInputOk (meshInput i)) 25 25 = true := by decide
private theorem ok_2 : batch (fun i => epsInputOk (meshInput i)) 50 25 = true := by decide
private theorem ok_3 : batch (fun i => epsInputOk (meshInput i)) 75 25 = true := by decide

private theorem s0_le : sumMeshE 0 25 ≤ 187421410898 := by decide
private theorem s1_le : sumMeshE 25 25 ≤ 100566860092 := by decide
private theorem s2_le : sumMeshE 50 25 ≤ 54801780830 := by decide
private theorem s3_le : sumMeshE 75 25 ≤ 30302644952 := by decide

theorem sum_le :
    ∑ i ∈ Finset.Ico 0 100, E (rMesh i) ≤ (sumHi : ℝ) / S_E := by
  have h0 := sumMeshE_sound 0 25 (by decide) ok_0
  have h1 := sumMeshE_sound 25 25 (by decide) ok_1
  have h2 := sumMeshE_sound 50 25 (by decide) ok_2
  have h3 := sumMeshE_sound 75 25 (by decide) ok_3
  have hs0 : (sumMeshE 0 25 : ℝ) ≤ (187421410898 : ℝ) := by exact_mod_cast s0_le
  have hs1 : (sumMeshE 25 25 : ℝ) ≤ (100566860092 : ℝ) := by exact_mod_cast s1_le
  have hs2 : (sumMeshE 50 25 : ℝ) ≤ (54801780830 : ℝ) := by exact_mod_cast s2_le
  have hs3 : (sumMeshE 75 25 : ℝ) ≤ (30302644952 : ℝ) := by exact_mod_cast s3_le
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hsplit : Finset.Ico 0 100 =
      Finset.Ico 0 25 ∪ Finset.Ico 25 50 ∪
      Finset.Ico 50 75 ∪ Finset.Ico 75 100 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have hsum_eq : (sumHi : ℝ) = (187421410898 : ℝ) + 100566860092 + 54801780830 + 30302644952 := by
    unfold sumHi; norm_num
  have h0' : ∑ i ∈ Finset.Ico 0 25, E (rMesh i) ≤ (187421410898 : ℝ) / S_E :=
    le_trans h0 (div_le_div_of_nonneg_right hs0 hSE.le)
  have h1' : ∑ i ∈ Finset.Ico 25 50, E (rMesh i) ≤ (100566860092 : ℝ) / S_E :=
    le_trans h1 (div_le_div_of_nonneg_right hs1 hSE.le)
  have h2' : ∑ i ∈ Finset.Ico 50 75, E (rMesh i) ≤ (54801780830 : ℝ) / S_E :=
    le_trans h2 (div_le_div_of_nonneg_right hs2 hSE.le)
  have h3' : ∑ i ∈ Finset.Ico 75 100, E (rMesh i) ≤ (30302644952 : ℝ) / S_E :=
    le_trans h3 (div_le_div_of_nonneg_right hs3 hSE.le)
  rw [hsum_eq]
  simp only [add_div]
  linarith

end G42.Cert.C0
