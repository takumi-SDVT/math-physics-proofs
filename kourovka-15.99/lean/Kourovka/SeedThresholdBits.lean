import Kourovka.BridgeSeed
import Mathlib.Data.Nat.Bitwise

namespace Kourovka1599.Bridge

/-- Saturated seven-layer coverage by packed bits. A mask contributes at most
one witness to each position. No untrusted numerical assumption. -/
structure SevenLayers where
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  five : Nat
  six : Nat
  seven : Nat

def emptyLayers : SevenLayers := ⟨0,0,0,0,0,0,0⟩
def addMask (s : SevenLayers) (b : Nat) : SevenLayers :=
  ⟨s.one ||| b, s.two ||| (s.one &&& b), s.three ||| (s.two &&& b),
   s.four ||| (s.three &&& b), s.five ||| (s.four &&& b),
   s.six ||| (s.five &&& b), s.seven ||| (s.six &&& b)⟩

def packedCoverage : List Nat → SevenLayers
  | [] => emptyLayers
  | b :: bs => addMask (packedCoverage bs) b

def bitCount (bs : List Nat) (i : Nat) := bs.countP (fun b => b.testBit i)

theorem packedCoverage_correct (bs : List Nat) (i : Nat) :
    ((packedCoverage bs).one.testBit i = true ↔ 1 ≤ bitCount bs i) ∧
    ((packedCoverage bs).two.testBit i = true ↔ 2 ≤ bitCount bs i) ∧
    ((packedCoverage bs).three.testBit i = true ↔ 3 ≤ bitCount bs i) ∧
    ((packedCoverage bs).four.testBit i = true ↔ 4 ≤ bitCount bs i) ∧
    ((packedCoverage bs).five.testBit i = true ↔ 5 ≤ bitCount bs i) ∧
    ((packedCoverage bs).six.testBit i = true ↔ 6 ≤ bitCount bs i) ∧
    ((packedCoverage bs).seven.testBit i = true ↔ 7 ≤ bitCount bs i) := by
  induction bs with
  | nil => simp [packedCoverage,emptyLayers,bitCount]
  | cons b bs ih =>
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := ih
    unfold bitCount at h1 h2 h3 h4 h5 h6 h7
    by_cases hb : b.testBit i = true
    · simp only [packedCoverage,addMask,Nat.testBit_or,Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true,hb,true_and,or_true,h1,h2,h3,h4,h5,h6,h7,bitCount,List.countP_cons]
      simp [hb]
      refine ⟨?_, ?_⟩
      · intro h
        exact List.countP_pos_iff.mp (by omega)
      · omega
    · have hb' : b.testBit i = false := Bool.eq_false_iff.mpr hb
      simp [packedCoverage,addMask,Nat.testBit_or,Nat.testBit_and,hb',h1,h2,h3,h4,h5,h6,h7,bitCount]

theorem packedCoverage_seven_of_all {bs : List Nat} {W : Nat}
    (h : (packedCoverage bs).seven = 2^W-1) {i : Nat} (hi : i < W) :
    7 ≤ bitCount bs i := by
  have ht : (packedCoverage bs).seven.testBit i = true := by rw [h,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  exact (packedCoverage_correct bs i).2.2.2.2.2.2.mp ht

/-- Every bit represents a genuine base pair with a distinct first coordinate.
A saturated packed block therefore produces the required seven witnesses for
every coordinate in that block. -/
theorem seed_of_packed_block (X U W : Nat) (as : List Nat) (mask : Nat → Nat)
    (hnd : as.Nodup)
    (hsound : ∀ a ∈ as, ∀ i < W, (mask a).testBit i = true →
       BaseCandidate X (U+i) (a,U+i-2*a))
    (hfull : (packedCoverage (as.map mask)).seven = 2^W-1) :
    ∀ R : Nat, U ≤ R → R < U+W →
      ∃ pairs : List (Nat × Nat), pairs.Nodup ∧ 7 ≤ pairs.length ∧
        ∀ ab ∈ pairs, BaseCandidate X R ab := by
  intro R hL hH
  let i := R-U
  have hi : i<W := by dsimp [i]; omega
  have hRi : U+i=R := by dsimp [i]; omega
  let keep := as.filter (fun a => (mask a).testBit i)
  let pairs := keep.map (fun a => (a,R-2*a))
  have hc := packedCoverage_seven_of_all hfull hi
  have hcnt : 7 ≤ keep.length := by
    rw [bitCount,List.countP_map,List.countP_eq_length_filter] at hc
    exact hc
  have hinj : Function.Injective (fun a : Nat => (a,R-2*a)) :=
    fun _ _ h => congrArg Prod.fst h
  refine ⟨pairs, List.Nodup.map hinj (List.Nodup.filter _ hnd), ?_, ?_⟩
  · simpa [pairs] using hcnt
  · intro ab hab
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hab
    obtain ⟨ha',hb⟩ := List.mem_filter.mp ha
    simpa only [hRi] using hsound a ha' i hi hb

theorem seedData_of_packed_block {X U V : Nat} (as : List Nat) (mask : Nat → Nat)
    (hnd : as.Nodup)
    (hsound : ∀ a ∈ as, ∀ i < V+1-U, (mask a).testBit i = true →
       BaseCandidate X (U+i) (a,U+i-2*a))
    (hfull : (packedCoverage (as.map mask)).seven = 2^(V+1-U)-1) :
    SeedData X U V := by
  intro R hL hH
  exact seed_of_packed_block X U (V+1-U) as mask hnd hsound hfull R hL (by omega)

#print axioms seed_of_packed_block
#print axioms seedData_of_packed_block
#print axioms packedCoverage_correct
#print axioms packedCoverage_seven_of_all
end Kourovka1599.Bridge
