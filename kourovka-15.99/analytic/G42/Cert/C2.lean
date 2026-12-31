import G42.RowCert

/-!
# G42 Mesh Chunk 2: `i ∈ [200, 300)`

Independent kernel-verified certificate bounding `∑ i ∈ Ico 200 300, E (rMesh i)`.
-/

namespace G42.Cert.C2

open G42 BigOperators

def sumHi : ℕ := 2224521451

private theorem ok_0 : batch (fun i => epsInputOk (meshInput i)) 200 25 = true := by decide
private theorem ok_1 : batch (fun i => epsInputOk (meshInput i)) 225 25 = true := by decide
private theorem ok_2 : batch (fun i => epsInputOk (meshInput i)) 250 25 = true := by decide
private theorem ok_3 : batch (fun i => epsInputOk (meshInput i)) 275 25 = true := by decide

private theorem s0_le : sumMeshE 200 25 ≤ 1189484492 := by decide
private theorem s1_le : sumMeshE 225 25 ≤ 590720873 := by decide
private theorem s2_le : sumMeshE 250 25 ≤ 295590469 := by decide
private theorem s3_le : sumMeshE 275 25 ≤ 148725617 := by decide

theorem sum_le :
    ∑ i ∈ Finset.Ico 200 300, E (rMesh i) ≤ (sumHi : ℝ) / S_E := by
  have h0 := sumMeshE_sound 200 25 (by decide) ok_0
  have h1 := sumMeshE_sound 225 25 (by decide) ok_1
  have h2 := sumMeshE_sound 250 25 (by decide) ok_2
  have h3 := sumMeshE_sound 275 25 (by decide) ok_3
  have hs0 : (sumMeshE 200 25 : ℝ) ≤ (1189484492 : ℝ) := by exact_mod_cast s0_le
  have hs1 : (sumMeshE 225 25 : ℝ) ≤ (590720873 : ℝ) := by exact_mod_cast s1_le
  have hs2 : (sumMeshE 250 25 : ℝ) ≤ (295590469 : ℝ) := by exact_mod_cast s2_le
  have hs3 : (sumMeshE 275 25 : ℝ) ≤ (148725617 : ℝ) := by exact_mod_cast s3_le
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hsplit : Finset.Ico 200 300 =
      Finset.Ico 200 225 ∪ Finset.Ico 225 250 ∪
      Finset.Ico 250 275 ∪ Finset.Ico 275 300 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have hsum_eq : (sumHi : ℝ) = (1189484492 : ℝ) + 590720873 + 295590469 + 148725617 := by
    unfold sumHi; norm_num
  have h0' : ∑ i ∈ Finset.Ico 200 225, E (rMesh i) ≤ (1189484492 : ℝ) / S_E :=
    le_trans h0 (div_le_div_of_nonneg_right hs0 hSE.le)
  have h1' : ∑ i ∈ Finset.Ico 225 250, E (rMesh i) ≤ (590720873 : ℝ) / S_E :=
    le_trans h1 (div_le_div_of_nonneg_right hs1 hSE.le)
  have h2' : ∑ i ∈ Finset.Ico 250 275, E (rMesh i) ≤ (295590469 : ℝ) / S_E :=
    le_trans h2 (div_le_div_of_nonneg_right hs2 hSE.le)
  have h3' : ∑ i ∈ Finset.Ico 275 300, E (rMesh i) ≤ (148725617 : ℝ) / S_E :=
    le_trans h3 (div_le_div_of_nonneg_right hs3 hSE.le)
  rw [hsum_eq]
  simp only [add_div]
  linarith

end G42.Cert.C2
