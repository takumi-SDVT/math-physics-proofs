import Kourovka.Analytic.MajorCertDenoms

/-!
# R12b Extremal Denominator & Totient Bounds

Proves:
- Individual `max d_i = 1440, 9180, 36720, 20292, 6764` and global `36720`
- Minimum `Nat.totient q` for `91 ≤ q ≤ 2048` is `32` (attained at `q = 96`)
-/

namespace Kourovka.Analytic.MajorCert
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open scoped BigOperators
open Kourovka.Analytic.MajorDenominators

/-! ## 1. Individual Maximum `d_i = lcm(m_i, q / gcd(q, c_i))` and Global Maximum `36720` -/

def checkLcmLe (m c val q : ℕ) : Bool :=
  match lcmDivGcdFuel m c q with
  | some v => v ≤ val
  | none => false

def checkAllLcmLe (q : ℕ) : Bool :=
  checkLcmLe M0 C0 1440 q &&
  checkLcmLe M1 C1 9180 q &&
  checkLcmLe M2 C2 36720 q &&
  checkLcmLe M3 C3 20292 q &&
  checkLcmLe M4 C4 6764 q

private theorem lcm_block0 : Q_block0.all (fun p => checkAllLcmLe p.1) = true := by decide
private theorem lcm_block1 : Q_block1.all (fun p => checkAllLcmLe p.1) = true := by decide
private theorem lcm_block2 : Q_block2.all (fun p => checkAllLcmLe p.1) = true := by decide
private theorem lcm_block3 : Q_block3.all (fun p => checkAllLcmLe p.1) = true := by decide
private theorem lcm_block4 : Q_block4.all (fun p => checkAllLcmLe p.1) = true := by decide
private theorem lcm_block5 : Q_block5.all (fun p => checkAllLcmLe p.1) = true := by decide
private theorem lcm_block6 : Q_block6.all (fun p => checkAllLcmLe p.1) = true := by decide
private theorem lcm_block7 : Q_block7.all (fun p => checkAllLcmLe p.1) = true := by decide

private theorem all_denoms_checkAllLcmLe {q : ℕ} (hq : q ∈ denoms) : checkAllLcmLe q = true := by
  rw [denoms_eq_Q_list_toFinset, List.mem_toFinset, ← Q_fact_all_fst, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩
  simp only [Q_fact_all, List.mem_append] at hp
  rcases hp with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact List.all_eq_true.mp lcm_block0 p h
  · exact List.all_eq_true.mp lcm_block1 p h
  · exact List.all_eq_true.mp lcm_block2 p h
  · exact List.all_eq_true.mp lcm_block3 p h
  · exact List.all_eq_true.mp lcm_block4 p h
  · exact List.all_eq_true.mp lcm_block5 p h
  · exact List.all_eq_true.mp lcm_block6 p h
  · exact List.all_eq_true.mp lcm_block7 p h

private theorem lcm_le_of_check {m c val q : ℕ} (h : checkLcmLe m c val q = true) :
    Nat.lcm m (q / q.gcd c) ≤ val := by
  unfold checkLcmLe at h
  cases hv : lcmDivGcdFuel m c q with
  | none => simp [hv] at h
  | some v =>
    rw [hv] at h
    rw [lcmDivGcdFuel_eq hv]
    exact of_decide_eq_true h

private theorem sup_lcm_eq_of_witness (c m val w : ℕ)
    (hle : ∀ q ∈ denoms, Nat.lcm m (q / q.gcd c) ≤ val)
    (hw_mem : Q_bst.contains w = true)
    (hw_val : lcmDivGcdFuel m c w = some val) :
    denoms.sup (fun q => Nat.lcm m (q / q.gcd c)) = val := by
  apply le_antisymm
  · exact Finset.sup_le hle
  · have hwd : w ∈ denoms := by
      rw [denoms_eq_Q_list_toFinset, List.mem_toFinset]
      exact BST.mem_toList_of_contains hw_mem
    have hval : Nat.lcm m (w / w.gcd c) = val := lcmDivGcdFuel_eq hw_val
    rw [← hval]
    exact Finset.le_sup (f := fun q => Nat.lcm m (q / q.gcd c)) hwd

theorem max_d0 : denoms.sup (fun q => Nat.lcm M0 (q / q.gcd C0)) = 1440 :=
  sup_lcm_eq_of_witness C0 M0 1440 4320
    (fun q hq => lcm_le_of_check (by have h := all_denoms_checkAllLcmLe hq; simp [checkAllLcmLe] at h; exact h.1.1.1.1))
    (by decide) (by decide)

theorem max_d1 : denoms.sup (fun q => Nat.lcm M1 (q / q.gcd C1)) = 9180 :=
  sup_lcm_eq_of_witness C1 M1 9180 73440
    (fun q hq => lcm_le_of_check (by have h := all_denoms_checkAllLcmLe hq; simp [checkAllLcmLe] at h; exact h.1.1.1.2))
    (by decide) (by decide)

theorem max_d2 : denoms.sup (fun q => Nat.lcm M2 (q / q.gcd C2)) = 36720 :=
  sup_lcm_eq_of_witness C2 M2 36720 73440
    (fun q hq => lcm_le_of_check (by have h := all_denoms_checkAllLcmLe hq; simp [checkAllLcmLe] at h; exact h.1.1.2))
    (by decide) (by decide)

theorem max_d3 : denoms.sup (fun q => Nat.lcm M3 (q / q.gcd C3)) = 20292 :=
  sup_lcm_eq_of_witness C3 M3 20292 1691
    (fun q hq => lcm_le_of_check (by have h := all_denoms_checkAllLcmLe hq; simp [checkAllLcmLe] at h; exact h.1.2))
    (by decide) (by decide)

theorem max_d4 : denoms.sup (fun q => Nat.lcm M4 (q / q.gcd C4)) = 6764 :=
  sup_lcm_eq_of_witness C4 M4 6764 1691
    (fun q hq => lcm_le_of_check (by have h := all_denoms_checkAllLcmLe hq; simp [checkAllLcmLe] at h; exact h.2))
    (by decide) (by decide)

theorem max_d_global :
    denoms.sup (fun q =>
      max (Nat.lcm M0 (q / q.gcd C0))
        (max (Nat.lcm M1 (q / q.gcd C1))
          (max (Nat.lcm M2 (q / q.gcd C2))
            (max (Nat.lcm M3 (q / q.gcd C3))
              (Nat.lcm M4 (q / q.gcd C4)))))) = 36720 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    have h0 : Nat.lcm M0 (q / q.gcd C0) ≤ 1440 :=
      le_trans (Finset.le_sup (f := fun q => Nat.lcm M0 (q / q.gcd C0)) hq) (le_of_eq max_d0)
    have h1 : Nat.lcm M1 (q / q.gcd C1) ≤ 9180 :=
      le_trans (Finset.le_sup (f := fun q => Nat.lcm M1 (q / q.gcd C1)) hq) (le_of_eq max_d1)
    have h2 : Nat.lcm M2 (q / q.gcd C2) ≤ 36720 :=
      le_trans (Finset.le_sup (f := fun q => Nat.lcm M2 (q / q.gcd C2)) hq) (le_of_eq max_d2)
    have h3 : Nat.lcm M3 (q / q.gcd C3) ≤ 20292 :=
      le_trans (Finset.le_sup (f := fun q => Nat.lcm M3 (q / q.gcd C3)) hq) (le_of_eq max_d3)
    have h4 : Nat.lcm M4 (q / q.gcd C4) ≤ 6764 :=
      le_trans (Finset.le_sup (f := fun q => Nat.lcm M4 (q / q.gcd C4)) hq) (le_of_eq max_d4)
    omega
  · have hq : 73440 ∈ denoms := by
      rw [denoms_eq_Q_list_toFinset, List.mem_toFinset]
      exact BST.mem_toList_of_contains (by decide)
    have h2 : Nat.lcm M2 (73440 / (73440).gcd C2) = 36720 :=
      lcmDivGcdFuel_eq (by decide)
    have hle := Finset.le_sup (s := denoms) (f := fun q =>
      max (Nat.lcm M0 (q / q.gcd C0))
        (max (Nat.lcm M1 (q / q.gcd C1))
          (max (Nat.lcm M2 (q / q.gcd C2))
            (max (Nat.lcm M3 (q / q.gcd C3))
              (Nat.lcm M4 (q / q.gcd C4)))))) hq
    exact le_trans (by rw [← h2]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hle

/-! ## 2. Minimum `Nat.totient q` for `91 ≤ q ≤ 2048` is `32` -/

private theorem phi_ge32_chunk0 : (List.range' 91 490).all checkPhiGe32 = true := by decide
private theorem phi_ge32_chunk1 : (List.range' 581 490).all checkPhiGe32 = true := by decide
private theorem phi_ge32_chunk2 : (List.range' 1071 490).all checkPhiGe32 = true := by decide
private theorem phi_ge32_chunk3 : (List.range' 1561 488).all checkPhiGe32 = true := by decide

theorem totient_ge_32_on_91_2048 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 2048) :
    32 ≤ Nat.totient q := by
  apply totient_ge_32_of_check (by omega) h2
  by_cases c0 : q < 581
  · exact List.all_eq_true.mp phi_ge32_chunk0 q (by rw [List.mem_range'_1]; omega)
  · by_cases c1 : q < 1071
    · exact List.all_eq_true.mp phi_ge32_chunk1 q (by rw [List.mem_range'_1]; omega)
    · by_cases c2 : q < 1561
      · exact List.all_eq_true.mp phi_ge32_chunk2 q (by rw [List.mem_range'_1]; omega)
      · exact List.all_eq_true.mp phi_ge32_chunk3 q (by rw [List.mem_range'_1]; omega)

theorem totient_96 : Nat.totient 96 = 32 := by
  have h : validFact [(2, 5), (3, 1)] 96 = true := by decide
  rw [totient_of_validFact h]
  decide

theorem totient_min_91_2048 :
    (Finset.Icc 91 2048).inf' ⟨96, Finset.mem_Icc.mpr (by omega)⟩ Nat.totient = 32 := by
  apply le_antisymm
  · rw [← totient_96]
    exact Finset.inf'_le Nat.totient (Finset.mem_Icc.mpr (by omega))
  · apply Finset.le_inf'
    intro q hq
    rw [Finset.mem_Icc] at hq
    exact totient_ge_32_on_91_2048 hq.1 hq.2

end Kourovka.Analytic.MajorCert
