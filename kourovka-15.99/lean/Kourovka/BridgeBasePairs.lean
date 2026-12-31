import Lean

/-!
The base-pair exclusion argument: disjoint pairs for a fixed R imply that
each forbidden prime destroys at most one pair. No numerical count is assumed
proved here; the seed certificate must supply enough distinct base pairs.
-/
namespace Kourovka1599.Bridge

def disjointLists (a b : List Nat) : Prop :=
  ∀ p ∈ a, p ∉ b

/-- If every pair hits the bad list, choose a distinct marked prime per pair.
The chosen list injects into the bad list by the pairwise-disjoint hypothesis. -/
theorem select_hits (pairs : List (List Nat)) (bad : List Nat)
    (hd : pairs.Pairwise disjointLists)
    (hh : ∀ pair ∈ pairs, ∃ p ∈ pair, p ∈ bad) :
    ∃ marked : List Nat, marked.Nodup ∧ marked.length = pairs.length ∧
      marked ⊆ bad ∧ ∀ p ∈ marked, ∃ pair ∈ pairs, p ∈ pair := by
  induction pairs with
  | nil =>
    refine ⟨[],by simp,rfl,?_,?_⟩
    · intro p hp
      simp at hp
    · intro p hp
      simp at hp
  | cons a l ih =>
    have hd' := List.pairwise_cons.mp hd
    obtain ⟨p,hpa,hpb⟩ := hh a (by simp)
    obtain ⟨marked,hn,hlen,hsub,hmem⟩ :=
      ih hd'.2 (fun pair hp => hh pair (List.mem_cons_of_mem a hp))
    have hnot : p ∉ marked := by
      intro hpm
      obtain ⟨pair,hpl,hpp⟩ := hmem p hpm
      exact hd'.1 pair hpl p hpa hpp
    refine ⟨p::marked,List.nodup_cons.mpr ⟨hnot,hn⟩,by simp [hlen],?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpb
      · exact hsub hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a,by simp,hpa⟩
      · obtain ⟨pair,hpl,hxp⟩ := hmem x hx
        exact ⟨pair,List.mem_cons_of_mem a hpl,hxp⟩

theorem disjoint_pairs_survive (pairs : List (List Nat)) (bad : List Nat)
    (hd : pairs.Pairwise disjointLists) (hc : bad.length < pairs.length) :
    ∃ pair ∈ pairs, ∀ p ∈ pair, p ∉ bad := by
  classical
  by_cases he : ∃ pair ∈ pairs, ∀ p ∈ pair, p ∉ bad
  · exact he
  · exfalso
    have hh : ∀ pair ∈ pairs, ∃ p ∈ pair, p ∈ bad := by
      intro pair hp
      by_cases hh : ∃ p ∈ pair, p ∈ bad
      · exact hh
      · exfalso
        apply he
        refine ⟨pair,hp,?_⟩
        intro p hpm hpb
        exact hh ⟨p,hpm,hpb⟩
    obtain ⟨marked,hn,hlen,hsub,_⟩ := select_hits pairs bad hd hh
    have hle := hn.length_le_of_subset hsub
    omega

/-- Two different (a2,a3) solutions of the same R=2a2+a3 have no common
prime when the p2 and p3 ranges are disjoint. -/
theorem fixed_R_pair_disjoint {a b a' b' R : Nat}
    (h : 2*a+b = R) (h' : 2*a'+b' = R)
    (hcross : 6*a+1 < 12*b'+1) (hcross' : 6*a'+1 < 12*b+1)
    (hne : (a,b) ≠ (a',b')) :
    disjointLists [6*a+1,12*b+1] [6*a'+1,12*b'+1] := by
  intro p hp hp'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hp'
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · have ha : a=a' := by omega
    have hb : b=b' := by omega
    exact hne (Prod.ext ha hb)
  · omega
  · omega
  · have ha : a=a' := by omega
    have hb : b=b' := by omega
    exact hne (Prod.ext ha hb)

/-- A base prime below 2X is neither equal to an actor at least 2X nor
1 modulo that actor. Only the reverse divisibility p | q-1 can obstruct it. -/
theorem base_actor_only_in {X p q : Nat}
    (hX : 2 ≤ X) (hp : X ≤ p) (hp' : p < 2*X) (hq : 2*X ≤ q) :
    p ≠ q ∧ ¬ q ∣ p-1 := by
  refine ⟨by omega,?_⟩
  intro hd
  have hl := Nat.le_of_dvd (by omega : 0 < p-1) hd
  omega

#print axioms select_hits
#print axioms disjoint_pairs_survive
#print axioms fixed_R_pair_disjoint
#print axioms base_actor_only_in

end Kourovka1599.Bridge
