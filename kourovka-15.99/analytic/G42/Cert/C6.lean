import G42.RowCert

/-!
# G42 Mesh Chunk 6: `i ∈ [600, 700)`

Independent kernel-verified certificate bounding `∑ i ∈ Ico 600 700, E (rMesh i)`.
-/

namespace G42.Cert.C6

open G42 BigOperators

def sumHi : ℕ := 41090

private theorem ok_0 : batch (fun i => epsInputOk (meshInput i)) 600 25 = true := by decide
private theorem ok_1 : batch (fun i => epsInputOk (meshInput i)) 625 25 = true := by decide
private theorem ok_2 : batch (fun i => epsInputOk (meshInput i)) 650 25 = true := by decide
private theorem ok_3 : batch (fun i => epsInputOk (meshInput i)) 675 25 = true := by decide

private theorem s0_le : sumMeshE 600 25 ≤ 21745 := by decide
private theorem s1_le : sumMeshE 625 25 ≤ 10988 := by decide
private theorem s2_le : sumMeshE 650 25 ≤ 5552 := by decide
private theorem s3_le : sumMeshE 675 25 ≤ 2805 := by decide

theorem sum_le :
    ∑ i ∈ Finset.Ico 600 700, E (rMesh i) ≤ (sumHi : ℝ) / S_E := by
  have h0 := sumMeshE_sound 600 25 (by decide) ok_0
  have h1 := sumMeshE_sound 625 25 (by decide) ok_1
  have h2 := sumMeshE_sound 650 25 (by decide) ok_2
  have h3 := sumMeshE_sound 675 25 (by decide) ok_3
  have hs0 : (sumMeshE 600 25 : ℝ) ≤ (21745 : ℝ) := by exact_mod_cast s0_le
  have hs1 : (sumMeshE 625 25 : ℝ) ≤ (10988 : ℝ) := by exact_mod_cast s1_le
  have hs2 : (sumMeshE 650 25 : ℝ) ≤ (5552 : ℝ) := by exact_mod_cast s2_le
  have hs3 : (sumMeshE 675 25 : ℝ) ≤ (2805 : ℝ) := by exact_mod_cast s3_le
  have hSE : (0 : ℝ) < S_E := by exact_mod_cast S_E_pos
  have hsplit : Finset.Ico 600 700 =
      Finset.Ico 600 625 ∪ Finset.Ico 625 650 ∪
      Finset.Ico 650 675 ∪ Finset.Ico 675 700 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega)]
  have hsum_eq : (sumHi : ℝ) = (21745 : ℝ) + 10988 + 5552 + 2805 := by
    unfold sumHi; norm_num
  have h0' : ∑ i ∈ Finset.Ico 600 625, E (rMesh i) ≤ (21745 : ℝ) / S_E :=
    le_trans h0 (div_le_div_of_nonneg_right hs0 hSE.le)
  have h1' : ∑ i ∈ Finset.Ico 625 650, E (rMesh i) ≤ (10988 : ℝ) / S_E :=
    le_trans h1 (div_le_div_of_nonneg_right hs1 hSE.le)
  have h2' : ∑ i ∈ Finset.Ico 650 675, E (rMesh i) ≤ (5552 : ℝ) / S_E :=
    le_trans h2 (div_le_div_of_nonneg_right hs2 hSE.le)
  have h3' : ∑ i ∈ Finset.Ico 675 700, E (rMesh i) ≤ (2805 : ℝ) / S_E :=
    le_trans h3 (div_le_div_of_nonneg_right hs3 hSE.le)
  rw [hsum_eq]
  simp only [add_div]
  linarith

end G42.Cert.C6
