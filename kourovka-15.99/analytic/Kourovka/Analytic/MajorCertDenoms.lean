import Kourovka.Analytic.MajorCertCore
import Kourovka.Analytic.MajorCertData

/-!
# R12b Denominator Set Certificate (`denoms` completeness, cardinality 1484, totient sum 11566560)

Proves using `Kourovka.Analytic.MajorDenominators.denoms` unchanged:
- `denoms = Q_list.toFinset`
- `denoms.card = 1484`
- `∑ q ∈ denoms, Nat.totient q = 11566560` (in 8 resumable blocks)
-/

namespace Kourovka.Analytic.MajorCert
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open scoped BigOperators
open Kourovka.Analytic.MajorDenominators

/-! ## 1. Completeness & Exact Enumeration of `denoms` -/

def allShiftDivs : List ℕ :=
  [1, 2, 3, 4, 6, 8, 12, 16, 17, 19, 24, 34, 38, 48, 51, 57, 68, 76, 102, 114,
   136, 152, 204, 228, 272, 323, 408, 456, 646, 816, 969, 1292, 1938, 3876]

private theorem allShiftDivs_complete_check :
    (List.range' 1 3876).all (fun d =>
      !(3876 % d == 0 || 456 % d == 0 || 816 % d == 0) || allShiftDivs.contains d) = true := by
  decide

private theorem allShiftDivs_mul_in_bst :
    allShiftDivs.all (fun d =>
      (List.range' 1 90).all (fun t => Q_bst.contains (d * t))) = true := by
  decide

def checkDenomFast (q : ℕ) : Bool :=
  0 < q &&
  ((match gcdFuel 30 q 3876 with | some g => q / g ≤ 90 | none => false) ||
   (match gcdFuel 30 q 456 with | some g => q / g ≤ 90 | none => false) ||
   (match gcdFuel 30 q 816 with | some g => q / g ≤ 90 | none => false))

private theorem Q_list_mem_denoms_check : Q_list.all checkDenomFast = true := by decide

theorem Q_list_isSorted : isSorted Q_list = true := by decide

theorem Q_list_nodup : Q_list.Nodup := nodup_of_isSorted Q_list_isSorted

theorem Q_list_length : Q_list.length = 1484 := by decide

theorem Q_fact_all_fst : Q_fact_all.map Prod.fst = Q_list := by decide

theorem block0_valid : Q_block0.all (fun p => validFact p.2 p.1) = true := by decide
theorem block1_valid : Q_block1.all (fun p => validFact p.2 p.1) = true := by decide
theorem block2_valid : Q_block2.all (fun p => validFact p.2 p.1) = true := by decide
theorem block3_valid : Q_block3.all (fun p => validFact p.2 p.1) = true := by decide
theorem block4_valid : Q_block4.all (fun p => validFact p.2 p.1) = true := by decide
theorem block5_valid : Q_block5.all (fun p => validFact p.2 p.1) = true := by decide
theorem block6_valid : Q_block6.all (fun p => validFact p.2 p.1) = true := by decide
theorem block7_valid : Q_block7.all (fun p => validFact p.2 p.1) = true := by decide

theorem Q_fact_all_valid : ∀ p ∈ Q_fact_all, validFact p.2 p.1 = true := by
  intro p hp
  simp only [Q_fact_all, List.mem_append] at hp
  rcases hp with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact List.all_eq_true.mp block0_valid p h
  · exact List.all_eq_true.mp block1_valid p h
  · exact List.all_eq_true.mp block2_valid p h
  · exact List.all_eq_true.mp block3_valid p h
  · exact List.all_eq_true.mp block4_valid p h
  · exact List.all_eq_true.mp block5_valid p h
  · exact List.all_eq_true.mp block6_valid p h
  · exact List.all_eq_true.mp block7_valid p h

theorem mem_denoms_of_checkDenomFast {q : ℕ} (h : checkDenomFast q = true) :
    q ∈ denoms := by
  unfold checkDenomFast at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [mem_denoms]
  refine ⟨h.1, ?_⟩
  rcases h.2 with (h1 | h2) | h3
  · cases hg : gcdFuel 30 q 3876 with
    | none => simp [hg] at h1
    | some g =>
      rw [hg] at h1
      exact ⟨3876, by decide, by rw [gcdFuel_eq_gcd hg]; exact of_decide_eq_true h1⟩
  · cases hg : gcdFuel 30 q 456 with
    | none => simp [hg] at h2
    | some g =>
      rw [hg] at h2
      exact ⟨456, by decide, by rw [gcdFuel_eq_gcd hg]; exact of_decide_eq_true h2⟩
  · cases hg : gcdFuel 30 q 816 with
    | none => simp [hg] at h3
    | some g =>
      rw [hg] at h3
      exact ⟨816, by decide, by rw [gcdFuel_eq_gcd hg]; exact of_decide_eq_true h3⟩

theorem denoms_eq_Q_list_toFinset : denoms = Q_list.toFinset := by
  ext q
  rw [List.mem_toFinset]
  constructor
  · intro hq
    rw [denoms, Finset.mem_biUnion] at hq
    rcases hq with ⟨a, ha, hqa⟩
    rw [denomsFor, Finset.mem_image] at hqa
    rcases hqa with ⟨⟨d, t⟩, hdt, rfl⟩
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc] at hdt
    rcases hdt with ⟨⟨hda, _⟩, ⟨ht1, ht90⟩⟩
    have ha_cases : a = 3876 ∨ a = 456 ∨ a = 816 := by
      simpa [shifts] using ha
    have ha_pos : 0 < a := by rcases ha_cases with rfl | rfl | rfl <;> omega
    have ha_le : a ≤ 3876 := by rcases ha_cases with rfl | rfl | rfl <;> omega
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hda ha_pos
    have hd_le : d ≤ 3876 := (Nat.le_of_dvd ha_pos hda).trans ha_le
    have hd_mem_range : d ∈ List.range' 1 3876 := by
      rw [List.mem_range'_1]; omega
    have hchk := List.all_eq_true.mp allShiftDivs_complete_check d hd_mem_range
    have hd_mod : (3876 % d == 0 || 456 % d == 0 || 816 % d == 0) = true := by
      rcases ha_cases with rfl | rfl | rfl
      · simp [Nat.mod_eq_zero_of_dvd hda]
      · simp [Nat.mod_eq_zero_of_dvd hda]
      · simp [Nat.mod_eq_zero_of_dvd hda]
    rw [hd_mod] at hchk
    have hd_in_divs : d ∈ allShiftDivs := List.contains_iff_mem.mp (by simpa using hchk)
    have ht_mem_range : t ∈ List.range' 1 90 := by
      rw [List.mem_range'_1]; omega
    have hbst_d := List.all_eq_true.mp allShiftDivs_mul_in_bst d hd_in_divs
    have hbst_dt := List.all_eq_true.mp hbst_d t ht_mem_range
    exact BST.mem_toList_of_contains hbst_dt
  · intro hq
    exact mem_denoms_of_checkDenomFast (List.all_eq_true.mp Q_list_mem_denoms_check q hq)

theorem denoms_card : denoms.card = 1484 := by
  rw [denoms_eq_Q_list_toFinset, card_toFinset_of_isSorted Q_list_isSorted, Q_list_length]

theorem sum_denoms_eq_sum_fact {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ q ∈ denoms, f q = (Q_fact_all.map (fun p => f p.1)).sum := by
  rw [denoms_eq_Q_list_toFinset, List.sum_toFinset _ Q_list_nodup, ← Q_fact_all_fst, List.map_map]
  rfl

/-! ## 2. Exact Totient Sum Over `denoms` (8 Resumable Blocks) -/

theorem phi_block0 : (Q_block0.map (fun p => phiFact p.2)).sum = 9712 := by decide
theorem phi_block1 : (Q_block1.map (fun p => phiFact p.2)).sum = 41696 := by decide
theorem phi_block2 : (Q_block2.map (fun p => phiFact p.2)).sum = 112644 := by decide
theorem phi_block3 : (Q_block3.map (fun p => phiFact p.2)).sum = 226264 := by decide
theorem phi_block4 : (Q_block4.map (fun p => phiFact p.2)).sum = 438200 := by decide
theorem phi_block5 : (Q_block5.map (fun p => phiFact p.2)).sum = 990876 := by decide
theorem phi_block6 : (Q_block6.map (fun p => phiFact p.2)).sum = 2214624 := by decide
theorem phi_block7 : (Q_block7.map (fun p => phiFact p.2)).sum = 7532544 := by decide

theorem denoms_totient_sum : ∑ q ∈ denoms, Nat.totient q = 11566560 := by
  rw [sum_denoms_eq_sum_fact]
  have hmap : Q_fact_all.map (fun p => Nat.totient p.1) = Q_fact_all.map (fun p => phiFact p.2) := by
    apply List.map_congr_left
    intro p hp
    exact totient_of_validFact (Q_fact_all_valid p hp)
  rw [hmap]
  simp only [Q_fact_all, List.map_append, List.sum_append,
    phi_block0, phi_block1, phi_block2, phi_block3,
    phi_block4, phi_block5, phi_block6, phi_block7]

end Kourovka.Analytic.MajorCert
