import G42.RowCert

/-!
# G42 Mesh Chunk 1: `i ∈ [100, 200)`

Independent kernel-verified certificate bounding `∑ i ∈ Ico 100 200, E (rMesh i)`.
-/

namespace G42.Cert.C1

open G42 BigOperators

def sumHi : ℕ := 34066145390

private theorem ok_0 : batch (fun i => epsInputOk (meshInput i)) 100 25 = true := by decide
private theorem ok_1 : batch (fun i => epsInputOk (meshInput i)) 125 25 = true := by decide
private theorem ok_2 : batch (fun i => epsInputOk (meshInput i)) 150 25 = true := by decide
private theorem ok_3 : batch (fun i => epsInputOk (meshInput i)) 175 25 = true := by decide

private theorem s0_le : sumMeshE 100 25 ≤ 16998065246 := by decide
private theorem s1_le : sumMeshE 125 25 ≤ 9659649840 := by decide
private theorem s2_le : sumMeshE 150 25 ≤ 4988758755 := by decide
private theorem s3_le : sumMeshE 175 25 ≤ 2419671549 := by decide

theorem sum_le :
    ∑ i ∈ Finset.Ico 100 200, E (rMesh i) ≤ (sumHi : ℝ) / S_E := by
  have h0 := sumMeshE_sound 100 25 (by decide) ok_0
  have h1 := sumMeshE_sound 125 25 (by decide) ok_1
  have h2 := sumMeshE_sound 150 25 (by decide) ok_2
  have h3 := sumMeshE_sound 175 25 (by decide) ok_3
  have hs0 : (sumMeshE 100 25 : ℝ) ≤ (16998065246 : ℝ) := by exact_mod_cast s0_le
  have hs1 : (sumMeshE 125 25 : ℝ) ≤ (9659649840 : ℝ) := by exact_mod_cast s1_le
  have hs2 : (sumMeshE 150 25 : ℝ) ≤ (4988758755 : ℝ) := by exact_mod_cast s2_le
  have hs3 : (sumMeshE 175 25 : ℝ) ≤ (2419671549 : ℝ) := by exact_mod_cast s3_le
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hsplit : Finset.Ico 100 200 =
      Finset.Ico 100 125 ∪ Finset.Ico 125 150 ∪
      Finset.Ico 150 175 ∪ Finset.Ico 175 200 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have hsum_eq : (sumHi : ℝ) = (16998065246 : ℝ) + 9659649840 + 4988758755 + 2419671549 := by
    unfold sumHi; norm_num
  have h0' : ∑ i ∈ Finset.Ico 100 125, E (rMesh i) ≤ (16998065246 : ℝ) / S_E :=
    le_trans h0 (div_le_div_of_nonneg_right hs0 hSE.le)
  have h1' : ∑ i ∈ Finset.Ico 125 150, E (rMesh i) ≤ (9659649840 : ℝ) / S_E :=
    le_trans h1 (div_le_div_of_nonneg_right hs1 hSE.le)
  have h2' : ∑ i ∈ Finset.Ico 150 175, E (rMesh i) ≤ (4988758755 : ℝ) / S_E :=
    le_trans h2 (div_le_div_of_nonneg_right hs2 hSE.le)
  have h3' : ∑ i ∈ Finset.Ico 175 200, E (rMesh i) ≤ (2419671549 : ℝ) / S_E :=
    le_trans h3 (div_le_div_of_nonneg_right hs3 hSE.le)
  rw [hsum_eq]
  simp only [add_div]
  linarith

end G42.Cert.C1
