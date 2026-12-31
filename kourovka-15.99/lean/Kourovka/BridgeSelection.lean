import Lean

/-!
Finite exclusion-count lemmas for the F5 bridge. All counts are list lengths
with actual Nodup hypotheses. The arithmetic establishing the forbidden lists'
bounds (prime factors and the narrow-cluster property) is a separate task.
-/
namespace Kourovka1599.Bridge

theorem exists_survivor {α : Type} (c forbidden : List α)
    (hn : c.Nodup) (h : forbidden.length < c.length) :
    ∃ x ∈ c, x ∉ forbidden := by
  classical
  by_cases hno : ∃ x ∈ c, x ∉ forbidden
  · exact hno
  · exfalso
    have hsub : c ⊆ forbidden := by
      intro x hx
      by_cases hf : x ∈ forbidden
      · exact hf
      · exact False.elim (hno ⟨x,hx,hf⟩)
    exact (Nat.not_le_of_gt h) (hn.length_le_of_subset hsub)

theorem avoid_two {α : Type} (c f g : List α) (B : Nat)
    (hn : c.Nodup) (hc : 2*B+1 ≤ c.length)
    (hf : f.length ≤ B) (hg : g.length ≤ B) :
    ∃ x ∈ c, x ∉ f ∧ x ∉ g := by
  have hl : (f++g).length < c.length := by
    rw [List.length_append]
    omega
  obtain ⟨x,hx,h⟩ := exists_survivor c (f++g) hn hl
  refine ⟨x,hx,?_,?_⟩
  · intro hx'
    exact h (List.mem_append.mpr (Or.inl hx'))
  · intro hx'
    exact h (List.mem_append.mpr (Or.inr hx'))

/-- Choose in reverse order; the clusters may depend on earlier choices.
A nonempty last cluster, B+1 candidates for the middle cluster,
2B+1 candidates for the first cluster, and a sufficiently large seed pool
suffice under the stated exclusion bounds. -/
theorem reverse_select {α β γ δ : Type} (B baseBound : Nat)
    (C5 : List α) (C4 : α → List β) (C1 : α → β → List γ)
    (C0 : α → β → γ → List δ)
    (F4 : α → List β) (F15 : α → List γ) (F14 : β → List γ)
    (F0 : α → β → γ → List δ)
    (h5 : 1 ≤ C5.length)
    (h4 : ∀ p5 ∈ C5, (C4 p5).Nodup ∧ B+1 ≤ (C4 p5).length ∧ (F4 p5).length ≤ B)
    (h1 : ∀ p5 ∈ C5, ∀ p4 ∈ C4 p5, p4 ∉ F4 p5 →
      (C1 p5 p4).Nodup ∧ 2*B+1 ≤ (C1 p5 p4).length ∧
      (F15 p5).length ≤ B ∧ (F14 p4).length ≤ B)
    (h0 : ∀ p5 ∈ C5, ∀ p4 ∈ C4 p5, p4 ∉ F4 p5 →
      ∀ p1 ∈ C1 p5 p4, p1 ∉ F15 p5 → p1 ∉ F14 p4 →
      (C0 p5 p4 p1).Nodup ∧ baseBound+1 ≤ (C0 p5 p4 p1).length ∧
      (F0 p5 p4 p1).length ≤ baseBound) :
    ∃ p5 ∈ C5, ∃ p4 ∈ C4 p5, p4 ∉ F4 p5 ∧
      ∃ p1 ∈ C1 p5 p4, p1 ∉ F15 p5 ∧ p1 ∉ F14 p4 ∧
        ∃ z ∈ C0 p5 p4 p1, z ∉ F0 p5 p4 p1 := by
  cases C5 with
  | nil => simp at h5
  | cons p5 rest =>
    have hp5 : p5 ∈ p5 :: rest := by simp
    obtain ⟨hn4, hc4, hf4⟩ := h4 p5 hp5
    obtain ⟨p4,hp4,hp4f⟩ := exists_survivor (C4 p5) (F4 p5) hn4 (by omega)
    obtain ⟨hn1,hc1,hf15,hf14⟩ := h1 p5 hp5 p4 hp4 hp4f
    obtain ⟨p1,hp1,hp15,hp14⟩ :=
      avoid_two (C1 p5 p4) (F15 p5) (F14 p4) B hn1 hc1 hf15 hf14
    obtain ⟨hn0,hc0,hf0⟩ := h0 p5 hp5 p4 hp4 hp4f p1 hp1 hp15 hp14
    obtain ⟨z,hz,hzf⟩ :=
      exists_survivor (C0 p5 p4 p1) (F0 p5 p4 p1) hn0 (by omega)
    exact ⟨p5,hp5,p4,hp4,hp4f,p1,hp1,hp15,hp14,z,hz,hzf⟩

#print axioms exists_survivor
#print axioms avoid_two
#print axioms reverse_select

end Kourovka1599.Bridge
