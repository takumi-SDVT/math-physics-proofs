import Kourovka.SeedShiftMasks
namespace Kourovka1599.Bridge

/-- Two adjacent source bitmap blocks: soundness of their bitwise union. -/
theorem concatPrimeMasks_sound {X B0 B1 bmin W : Nat}
    (h0 : ∀ j, B0.testBit j = true →
       Nat.Prime (12*(bmin+j)+1) ∧ 170*X≤100*(12*(bmin+j)+1) ∧ 12*(bmin+j)+1<2*X)
    (h1 : ∀ j, B1.testBit j = true →
       Nat.Prime (12*(bmin+W+j)+1) ∧ 170*X≤100*(12*(bmin+W+j)+1) ∧ 12*(bmin+W+j)+1<2*X)
    (j : Nat) (h : (B0 ||| (B1 <<< W)).testBit j = true) :
       Nat.Prime (12*(bmin+j)+1) ∧ 170*X≤100*(12*(bmin+j)+1) ∧ 12*(bmin+j)+1<2*X := by
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true] at h
  rcases h with h | ⟨hW,hb⟩
  · exact h0 j h
  · have hj : j ≥ W := of_decide_eq_true hW
    have he : bmin+W+(j-W)=bmin+j := by omega
    simpa only [he] using h1 (j-W) hb

/-- Packed entries can reference different adjacent prime bitmap blocks.
The first coordinates must be distinct, so each set bit counts a distinct pair. -/
theorem seed_of_packed_entries (X U W : Nat) (es : List (Nat × Nat))
    (hnd : (es.map Prod.fst).Nodup)
    (hsound : ∀ e ∈ es, ∀ i < W, e.2.testBit i = true →
        BaseCandidate X (U+i) (e.1,U+i-2*e.1))
    (hfull : (packedCoverage (es.map Prod.snd)).seven = 2^W-1) :
    ∀ R : Nat, U ≤ R → R < U+W →
      ∃ pairs : List (Nat × Nat), pairs.Nodup ∧ 7 ≤ pairs.length ∧
        ∀ ab ∈ pairs, BaseCandidate X R ab := by
  intro R hL hH
  let i := R-U
  have hi : i<W := by dsimp [i]; omega
  have hRi : U+i=R := by dsimp [i]; omega
  let keep := es.filter (fun e => e.2.testBit i)
  let as := keep.map Prod.fst
  let pairs := as.map (fun a => (a,R-2*a))
  have hc := packedCoverage_seven_of_all hfull hi
  rw [bitCount,List.countP_map,List.countP_eq_length_filter] at hc
  have hlen : 7 ≤ as.length := by simp [as,keep]; exact hc
  have haNodup : as.Nodup := by
    -- filtering before map is sublist of the original first-coordinate list
    exact hnd.sublist ((List.filter_sublist (p := fun e => e.2.testBit i) (l := es)).map Prod.fst)
  have hinj : Function.Injective (fun a : Nat => (a,R-2*a)) :=
    fun _ _ h => congrArg Prod.fst h
  refine ⟨pairs,List.Nodup.map hinj haNodup, ?_, ?_⟩
  · simpa [pairs] using hlen
  · intro ab hab
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hab
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨he',hb⟩ := List.mem_filter.mp he
    simpa only [hRi] using hsound e he' i hi hb

#print axioms concatPrimeMasks_sound
#print axioms seed_of_packed_entries
end Kourovka1599.Bridge
