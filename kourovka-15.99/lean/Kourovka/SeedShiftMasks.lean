import Kourovka.SeedThresholdBits
namespace Kourovka1599.Bridge

def seedShift (B U bmin a W : Nat) : Nat :=
  (if U ≤ 2*a+bmin then B <<< (2*a+bmin-U) else B >>> (U-(2*a+bmin))) &&& (2^W-1)

theorem seedShift_sound {B U bmin a W i : Nat}
    (h : (seedShift B U bmin a W).testBit i = true) :
    2*a+bmin ≤ U+i ∧ B.testBit (U+i-2*a-bmin) = true := by
  unfold seedShift at h
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  by_cases hc : U ≤ 2*a+bmin
  · rw [if_pos hc,Nat.testBit_shiftLeft,Bool.and_eq_true] at h
    have hi : i ≥ 2*a+bmin-U := of_decide_eq_true h.1.1
    refine ⟨by omega, ?_⟩
    convert h.1.2 using 2 <;> omega
  · rw [if_neg hc,Nat.testBit_shiftRight] at h
    refine ⟨by omega, ?_⟩
    convert h.1 using 2 <;> omega

theorem seedShift_candidate {X B U bmin a W i : Nat}
    (ha : Nat.Prime (6*a+1) ∧ X≤6*a+1 ∧ 100*(6*a+1)≤169*X)
    (hb : ∀ j, B.testBit j = true →
      Nat.Prime (12*(bmin+j)+1) ∧ 170*X≤100*(12*(bmin+j)+1) ∧ 12*(bmin+j)+1<2*X)
    (h : (seedShift B U bmin a W).testBit i = true) :
    BaseCandidate X (U+i) (a,U+i-2*a) := by
  obtain ⟨hlen,hbit⟩ := seedShift_sound h
  have hsum : bmin+(U+i-2*a-bmin)=U+i-2*a := by omega
  obtain ⟨hp,hL,hU⟩ := hb _ hbit
  rw [hsum] at hp hL hU
  exact ⟨by omega,ha.1,hp,ha.2.1,ha.2.2,hL,hU⟩

theorem seedShift_block {X B U bmin W : Nat} (as : List Nat) (hnd : as.Nodup)
    (ha : ∀ a∈as, Nat.Prime (6*a+1) ∧ X≤6*a+1 ∧ 100*(6*a+1)≤169*X)
    (hb : ∀ j, B.testBit j = true →
      Nat.Prime (12*(bmin+j)+1) ∧ 170*X≤100*(12*(bmin+j)+1) ∧ 12*(bmin+j)+1<2*X)
    (hfull : (packedCoverage (as.map (fun a => seedShift B U bmin a W))).seven = 2^W-1) :
    ∀ R : Nat, U ≤ R → R < U+W →
      ∃ pairs : List (Nat × Nat), pairs.Nodup ∧ 7 ≤ pairs.length ∧
        ∀ ab ∈ pairs, BaseCandidate X R ab :=
  seed_of_packed_block X U W as (fun a => seedShift B U bmin a W) hnd
    (fun a ha' i _ h => seedShift_candidate (ha a ha') hb h) hfull

#print axioms seedShift_sound
#print axioms seedShift_candidate
#print axioms seedShift_block
end Kourovka1599.Bridge
