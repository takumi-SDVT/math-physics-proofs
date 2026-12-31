import G42.RowCert

/-!
# G42 Mesh Chunk 9: `i ∈ [900, 1000)`

Independent kernel-verified certificate bounding `∑ i ∈ Ico 900 1000, E (rMesh i)`.
-/

namespace G42.Cert.C9

open G42 BigOperators

def sumHi : ℕ := 100

private theorem ok_0 : batch (fun i => epsInputOk (meshInput i)) 900 25 = true := by decide
private theorem ok_1 : batch (fun i => epsInputOk (meshInput i)) 925 25 = true := by decide
private theorem ok_2 : batch (fun i => epsInputOk (meshInput i)) 950 25 = true := by decide
private theorem ok_3 : batch (fun i => epsInputOk (meshInput i)) 975 25 = true := by decide

private theorem s0_le : sumMeshE 900 25 ≤ 25 := by decide
private theorem s1_le : sumMeshE 925 25 ≤ 25 := by decide
private theorem s2_le : sumMeshE 950 25 ≤ 25 := by decide
private theorem s3_le : sumMeshE 975 25 ≤ 25 := by decide

theorem sum_le :
    ∑ i ∈ Finset.Ico 900 1000, E (rMesh i) ≤ (sumHi : ℝ) / S_E := by
  have h0 := sumMeshE_sound 900 25 (by decide) ok_0
  have h1 := sumMeshE_sound 925 25 (by decide) ok_1
  have h2 := sumMeshE_sound 950 25 (by decide) ok_2
  have h3 := sumMeshE_sound 975 25 (by decide) ok_3
  have hs0 : (sumMeshE 900 25 : ℝ) ≤ (25 : ℝ) := by exact_mod_cast s0_le
  have hs1 : (sumMeshE 925 25 : ℝ) ≤ (25 : ℝ) := by exact_mod_cast s1_le
  have hs2 : (sumMeshE 950 25 : ℝ) ≤ (25 : ℝ) := by exact_mod_cast s2_le
  have hs3 : (sumMeshE 975 25 : ℝ) ≤ (25 : ℝ) := by exact_mod_cast s3_le
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hsplit : Finset.Ico 900 1000 =
      Finset.Ico 900 925 ∪ Finset.Ico 925 950 ∪
      Finset.Ico 950 975 ∪ Finset.Ico 975 1000 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have hsum_eq : (sumHi : ℝ) = (25 : ℝ) + 25 + 25 + 25 := by
    unfold sumHi; norm_num
  have h0' : ∑ i ∈ Finset.Ico 900 925, E (rMesh i) ≤ (25 : ℝ) / S_E :=
    le_trans h0 (div_le_div_of_nonneg_right hs0 hSE.le)
  have h1' : ∑ i ∈ Finset.Ico 925 950, E (rMesh i) ≤ (25 : ℝ) / S_E :=
    le_trans h1 (div_le_div_of_nonneg_right hs1 hSE.le)
  have h2' : ∑ i ∈ Finset.Ico 950 975, E (rMesh i) ≤ (25 : ℝ) / S_E :=
    le_trans h2 (div_le_div_of_nonneg_right hs2 hSE.le)
  have h3' : ∑ i ∈ Finset.Ico 975 1000, E (rMesh i) ≤ (25 : ℝ) / S_E :=
    le_trans h3 (div_le_div_of_nonneg_right hs3 hSE.le)
  rw [hsum_eq]
  simp only [add_div]
  linarith

end G42.Cert.C9
