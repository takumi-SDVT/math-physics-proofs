import A22Packed.Events
noncomputable section
namespace A22
open Finset
open scoped Classical
def eqP (i j : I) (a b : ℕ) := good i a ∧ good j b ∧ a = b
def crossP (i j : I) (a b : ℕ) := good i a ∧ good j b ∧ a ∣ b-1
abbrev Vec := I → ℝ
abbrev Mat := I → I → ℝ
def combined (B A : Vec) (E D : Mat) :=
  (∑ i, (1.01:ℝ)^3 * A i * B (fix i i)) +
  ((∑ i, ∑ j, if i < j then (1.01:ℝ)^2 * E i j * B (fix i j) else 0) +
   (∑ i, ∑ j, if i ≠ j then (1.01:ℝ)^2 * D i j * B (fix i j) else 0))
abbrev Event := I ⊕ (I × I) ⊕ (I × I)
def occurs : Event → T → Prop
  | .inl i, n => ¬ good i (n i)
  | .inr (.inl (i,j)), n => i < j ∧ eqP i j (n i) (n j)
  | .inr (.inr (i,j)), n => i ≠ j ∧ crossP i j (n i) (n j)
lemma covers {n : T} (h : ¬ r12Good n) : ∃ a ∈ univ, occurs a n := by
  by_cases g : ∀ i, good i (n i)
  · by_contra nh
    apply h
    refine ⟨g,fun i j hij => ⟨?_,?_,?_⟩⟩
    · intro he
      rcases lt_or_gt_of_ne hij with l|l
      · exact nh ⟨.inr (.inl (i,j)),mem_univ _,l,g i,g j,he⟩
      exact nh ⟨.inr (.inl (j,i)),mem_univ _,l,g j,g i,he.symm⟩
    · exact fun hd => nh ⟨.inr (.inr (i,j)),mem_univ _,hij,g i,g j,hd⟩
    exact fun hd => nh ⟨.inr (.inr (j,i)),mem_univ _,hij.symm,g j,g i,hd⟩
  obtain ⟨i,hi⟩ := not_forall.mp g
  exact ⟨.inl i,mem_univ _,hi⟩
variable {N : ℕ} {W : Weights}
lemma remBound (hw : NN N W) (tot : ∀ k, ∑ a ∈ R N, W k a ≤ 1.01)
    (u : Finset I) {r : ℕ} (hc : u.card = r) :
    (∏ k ∈ u, ∑ a ∈ R N, W k a) ≤ (1.01:ℝ)^r := by
  subst r
  simpa using prod_le_prod₀ (s := u) (fun k _ => sum_nonneg (hw k)) (fun k _ => tot k)
lemma cp : ∀ k, 0 < c k := by decide
theorem finiteGlue (hw : NN N W) (tot : ∀ k, ∑ a ∈ R N, W k a ≤ 1.01)
    {B A : Vec} {E D : Mat} (sup : ∀ i a, a ∈ R N → W i a ≤ B i)
    (unary : ∀ i, single N (W i) (fun a => ¬good i a) ≤ A i)
    (eq : ∀ i j, i < j → pair N (W i) (W j) (eqP i j) ≤ E i j)
    (cross : ∀ i j, i ≠ j → pair N (W i) (W j) (crossP i j) ≤ D i j) :
    r12BadCount N W ≤ combined B A E D := by
  let s := (weightedBox N).filter (fun n => weightedValue c n=N ∧ ¬r12Good n)
  have hs : ∀ n ∈ s, n ∈ weightedBox N ∧ weightedValue c n=N :=
    fun n hn => ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.1⟩
  have hb (k) := (hw k 0 (by simp [R])).trans (sup k 0 (by simp [R]))
  have init : r12BadCount N W = mass W s := by simp only [s,mass,sum_filter,r12BadCount]
  rw [init]
  refine (cover univ occurs (fun n hn => (hs n hn).1) hw
    (fun n hn => covers (mem_filter.mp hn).2.2)).trans ?_
  have bin (i j : I) (p : ℕ → ℕ → Prop) (G : Prop) [Decidable G] (v : ℝ)
      (hg : G → i ≠ j) (hv : G → pair N (W i) (W j) p ≤ v) :
      mass W (slice s (fun n => G ∧ p (n i) (n j))) ≤
        if G then (1.01:ℝ)^2 * v * B (fix i j) else 0 := by
    split
    next h =>
      obtain ⟨hi,hj⟩ := unused i j
      refine (two (fun n hn => hs n (memSlice.mp hn).1) hw (cp _) (hb _) (sup _) hi hj (hg h)
        p (fun n hn => (memSlice.mp hn).2.2)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (hb _)
      apply mul_le_mul _ (hv h) _ (by norm_num)
      · apply remBound hw tot
        rw [card_erase_of_mem (by simp [hg h,hi.symm]),card_erase_of_mem (by simp [hj.symm]),
          card_erase_of_mem (mem_univ _)]
        decide
      exact sum_nonneg fun a ha => mul_nonneg (hw i a ha)
        (sum_nonneg fun b hb' => by split <;> first | exact hw j b hb' | exact le_rfl)
    next h => simp [slice,h,mass]
  unfold combined
  simp only [Event,Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    have hi := (unused i i).1
    refine (one (fun n hn => hs n (memSlice.mp hn).1) hw (cp _) (hb _) (sup _) hi
      (fun a => ¬ good i a) (fun n hn => (memSlice.mp hn).2)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hb _)
    apply mul_le_mul _ (unary i) _ (by norm_num)
    · apply remBound hw tot
      rw [card_erase_of_mem (by simp [hi.symm]),card_erase_of_mem (mem_univ _)]
      decide
    exact sum_nonneg fun a ha => by split <;> first | exact hw i a ha | exact le_rfl
  exact add_le_add
    (sum_le_sum fun i _ => sum_le_sum fun j _ => bin i j (eqP i j) (i<j) _ ne_of_lt (eq i j))
    (sum_le_sum fun i _ => sum_le_sum fun j _ => bin i j (crossP i j) (i≠j) _ id (cross i j))
end A22
