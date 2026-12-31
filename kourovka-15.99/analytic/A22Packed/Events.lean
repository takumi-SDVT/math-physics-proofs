import A22Packed.Fiber
noncomputable section
namespace A22
open Finset
open scoped Classical
def single (N : ℕ) (w : ℕ → ℝ) (P : ℕ → Prop) :=
  ∑ a ∈ R N, if P a then w a else 0
def pair (N : ℕ) (w v : ℕ → ℝ) (P : ℕ → ℕ → Prop) :=
  ∑ a ∈ R N, w a * single N v (P a)
variable {N : ℕ} {d : T} {s : Finset T} {W : Weights} {e i j : I} {B : ℝ}
def cut (W : Weights) (i : I) (P : ℕ → Prop) : Weights :=
  fun k a => if k = i then (if P a then W k a else 0) else W k a
lemma cutNN (hw : NN N W) (i : I) (P : ℕ → Prop) : NN N (cut W i P) := by
  intro k a ha
  have h := hw k a ha
  unfold cut
  split_ifs <;> first | exact h | exact le_rfl
lemma cutMass (P : ℕ → Prop) (h : ∀ n ∈ s, P (n i)) :
    mass W s = mass (cut W i P) s := by
  apply sum_congr rfl
  intro n hn
  apply prod_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k
    simp [cut,h n hn]
  simp [cut,hk]
lemma one (hs : ∀ n ∈ s, n ∈ weightedBox N ∧ weightedValue d n = N)
    (hw : NN N W) (hd : 0 < d e) (hb : 0 ≤ B)
    (hB : ∀ a ∈ R N, W e a ≤ B) (hei : e ≠ i)
    (P : ℕ → Prop) (h : ∀ n ∈ s, P (n i)) :
    mass W s ≤ (∏ k ∈ (univ.erase e).erase i, ∑ a ∈ R N, W k a) *
      single N (W i) P * B := by
  rw [cutMass P h]
  refine (fiber hs (cutNN hw i P) e hd hb (by simpa [cut,hei] using hB)).trans_eq ?_
  rw [← prod_erase_mul _ _ (show i ∈ univ.erase e by simp [Ne.symm hei])]
  congr 2
  · exact prod_congr rfl fun k hk => by simp [cut,(mem_erase.mp hk).1]
  simp [cut,single]
def slice (s : Finset T) (p : T → Prop) := s.filter p
lemma memSlice {p : T → Prop} {n : T} : n ∈ slice s p ↔ n ∈ s ∧ p n := mem_filter
lemma cover {α : Type} (u : Finset α) (p : α → T → Prop)
    (hs : s ⊆ weightedBox N) (hw : NN N W) (h : ∀ n ∈ s, ∃ a ∈ u, p a n) :
    mass W s ≤ ∑ a ∈ u, mass W (slice s (p a)) := by
  simp only [mass,slice,sum_filter]
  rw [sum_comm (s := u)]
  apply sum_le_sum
  intro n hn
  obtain ⟨a,ha,hp⟩ := h n hn
  have pos := prod_nonneg (s := univ) (fun k _ => hw k _ (coord (hs hn) k))
  exact le_trans (by rw [ite_eq_left hp]) (single_le_sum
    (f := fun b => if p b n then ∏ k, W k (n k) else 0)
    (fun b _ => by split <;> first | exact pos | exact le_rfl) ha)
lemma two (hs : ∀ n ∈ s, n ∈ weightedBox N ∧ weightedValue d n = N)
    (hw : NN N W) (hd : 0 < d e) (hb : 0 ≤ B)
    (hB : ∀ a ∈ R N, W e a ≤ B) (hei : e ≠ i) (hej : e ≠ j) (hij : i ≠ j)
    (P : ℕ → ℕ → Prop) (h : ∀ n ∈ s, P (n i) (n j)) :
    mass W s ≤ (∏ k ∈ ((univ.erase e).erase j).erase i, ∑ a ∈ R N, W k a) *
      pair N (W i) (W j) P * B := by
  refine (cover (R N) (fun a n => n i = a) (fun n hn => (hs n hn).1) hw
    (fun n hn => ⟨_,coord (hs n hn).1 i,rfl⟩)).trans ?_
  unfold pair
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro a ha
  let t := slice s (fun n => n i = a)
  have ht : ∀ n ∈ t, n i = a := fun n hn => (memSlice.mp hn).2
  have sub : t ⊆ s := fun _ hn => (memSlice.mp hn).1
  change mass W t ≤ _
  rw [cutMass (fun b => b = a) ht]
  refine (one (fun n hn => hs n (sub hn)) (cutNN hw i (fun b => b = a)) hd hb
    (by simpa [cut,hei] using hB) hej (P a) (fun n hn => by rw [← ht n hn]; exact h n (sub hn))).trans_eq ?_
  rw [← prod_erase_mul _ _ (show i ∈ (univ.erase e).erase j by simp [Ne.symm hei,hij])]
  have H : (∏ k ∈ ((univ.erase e).erase j).erase i, ∑ b ∈ R N, cut W i (fun z => z = a) k b) =
      ∏ k ∈ ((univ.erase e).erase j).erase i, ∑ b ∈ R N, W k b :=
    prod_congr rfl fun k hk => by simp [cut,(mem_erase.mp hk).1]
  rw [H]
  rw [sum_eq_single_of_mem a ha (by intro b _ hba; simp [cut,hba])]
  simp [cut,Ne.symm hij,single,mul_assoc]
end A22
