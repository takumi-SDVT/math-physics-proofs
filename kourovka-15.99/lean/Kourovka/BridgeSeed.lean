import Kourovka.BridgeComposition
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Dedup

/-!
A seed list of at least seven distinct prime-pair witnesses per residual
suffices: each actor contributes at most two bad base primes. The actual
large NTT seed count must still supply the SeedData proposition.
-/
namespace Kourovka1599.Bridge

def basePrimes (ab : Nat × Nat) : List Nat :=
  [6*ab.1+1,12*ab.2+1]

def BaseCandidate (X R : Nat) (ab : Nat × Nat) : Prop :=
  2*ab.1+ab.2=R ∧ Nat.Prime (6*ab.1+1) ∧ Nat.Prime (12*ab.2+1) ∧
  X ≤ 6*ab.1+1 ∧ 100*(6*ab.1+1) ≤ 169*X ∧
  170*X ≤ 100*(12*ab.2+1) ∧ 12*ab.2+1 < 2*X

def SeedData (X U V : Nat) : Prop :=
  ∀ R : Nat, U ≤ R → R ≤ V →
    ∃ pairs : List (Nat × Nat), pairs.Nodup ∧ 7 ≤ pairs.length ∧
      ∀ ab ∈ pairs, BaseCandidate X R ab

theorem base_candidate_all {X R : Nat} {ab : Nat × Nat}
    (hX : 20 ≤ X) (h : BaseCandidate X R ab) :
    ∀ p ∈ basePrimes ab, Nat.Prime p ∧ X ≤ p ∧ p < 2*X := by
  rcases h with ⟨he,hp,hq,hpL,hpH,hqL,hqH⟩
  intro p hm
  simp only [basePrimes,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨hp,hpL,by omega⟩
  · exact ⟨hq,by omega,hqH⟩

theorem base_candidate_cross {X R : Nat} {ab : Nat × Nat}
    (hX : 20 ≤ X) (h : BaseCandidate X R ab) :
    actorOK (6*ab.1+1) (12*ab.2+1) := by
  rcases h with ⟨he,hp,hq,hpL,hpH,hqL,hqH⟩
  have hpq : 6*ab.1+1 < 12*ab.2+1 := by omega
  refine ⟨by omega,?_,?_⟩
  · intro hd
    have h2 : 2 ∣ 12*ab.2+1-1 := ⟨6*ab.2,by omega⟩
    have hc : Nat.Coprime 2 (6*ab.1+1) :=
      (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have hh := hc.mul_dvd_of_dvd_of_dvd h2 hd
    have hl := Nat.le_of_dvd (by omega : 0<12*ab.2+1-1) hh
    omega
  · intro hd
    have hl := Nat.le_of_dvd (by omega : 0<6*ab.1+1-1) hd
    omega

theorem base_candidate_pairwise {X R : Nat} (hX : 20 ≤ X)
    (pairs : List (Nat × Nat)) (hn : pairs.Nodup)
    (hall : ∀ ab ∈ pairs, BaseCandidate X R ab) :
    (pairs.map basePrimes).Pairwise disjointLists := by
  induction pairs with
  | nil => simp
  | cons ab pairs ih =>
    have hnd := List.nodup_cons.mp hn
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih hnd.2 (fun ab' hm => hall ab' (List.mem_cons_of_mem ab hm))⟩
    intro ps hm
    obtain ⟨ab',hab',rfl⟩ := List.mem_map.mp hm
    have h := hall ab (by simp)
    have h' := hall ab' (List.mem_cons_of_mem ab hab')
    rcases h with ⟨hR,hp,hq,hpL,hpH,hqL,hqH⟩
    rcases h' with ⟨hR',hp',hq',hpL',hpH',hqL',hqH'⟩
    exact fixed_R_pair_disjoint hR hR' (by omega) (by omega)
      (fun he => by
        have he' : ab = ab' := Prod.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
        exact hnd.1 (he'.symm ▸ hab'))

theorem actorOK_symm {p q : Nat} (h : actorOK p q) : actorOK q p :=
  ⟨Ne.symm h.1,h.2.2,h.2.1⟩

/-- The three actors have at most six distinct base-prime exclusions in total;
base pairs are disjoint, so seven candidates guarantee a survivor. -/
theorem seed_data_to_base_offer (X P1 P4 P5 U V : Nat)
    (hX : 20 ≤ X) (hP1 : P1 < X^3) (hP4 : P4 < X^3) (hP5 : P5 < X^3)
    (seed : SeedData X U V) :
    BaseOffer X P1 P4 P5 U V := by
  intro R p1 p4 p5 hRL hRH h1L h1H h4L h4H h5L h5H
  obtain ⟨pairs,hn,hcnt,hall⟩ := seed R hRL hRH
  let all := pairs.flatMap basePrimes
  have hall' : ∀ p ∈ all, Nat.Prime p ∧ X ≤ p ∧ p < 2*X := by
    intro p hm
    obtain ⟨ab,hab,hp⟩ := List.mem_flatMap.mp hm
    exact base_candidate_all hX (hall ab hab) p hp
  let badFor (q : Nat) := (all.filter (fun p => decide (p ∣ q-1))).dedup
  have hbnd : ∀ q : Nat, 1 < q → q < X^3 → (badFor q).length ≤ 2 := by
    intro q hq hcap
    have hnd : (badFor q).Nodup := List.nodup_dedup _
    have hp : ∀ p ∈ badFor q, p ∈ all ∧ p ∣ q-1 := by
      intro p hm
      have hh := List.mem_filter.mp (List.mem_dedup.mp hm)
      exact ⟨hh.1,of_decide_eq_true hh.2⟩
    exact divisor_budget_two (badFor q) (by omega) hq hcap
      (prime_list_pairwise_coprime _ hnd (fun p hm => (hall' p (hp p hm).1).1))
      (fun p hm => (hall' p (hp p hm).1).2.1) (fun p hm => (hp p hm).2)
  let bad := badFor p1 ++ badFor p4 ++ badFor p5
  have hb1 := hbnd p1 (by omega) (by omega)
  have hb4 := hbnd p4 (by omega) (by omega)
  have hb5 := hbnd p5 (by omega) (by omega)
  have hlen : bad.length < (pairs.map basePrimes).length := by
    dsimp [bad]
    simp only [List.length_append,List.length_map]
    omega
  obtain ⟨ps,hps,hs⟩ := disjoint_pairs_survive (pairs.map basePrimes) bad
    (base_candidate_pairwise hX pairs hn hall) hlen
  obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp hps
  have ha := hall ab hab
  have hok23 := base_candidate_cross hX ha
  have allmem : ∀ p ∈ basePrimes ab, p ∈ all := by
    intro p hp
    exact List.mem_flatMap.mpr ⟨ab,hab,hp⟩
  have hbadmem (q p : Nat) (hp : p ∈ all) (hd : p ∣ q-1) : p ∈ badFor q :=
    List.mem_dedup.mpr (List.mem_filter.mpr ⟨hp,decide_eq_true hd⟩)
  have hak : ∀ p ∈ basePrimes ab, ∀ q : Nat, 2*X ≤ q → (q=p1 ∨ q=p4 ∨ q=p5) →
    actorOK p q := by
    intro p hp q hq hqr
    have hprime := hall' p (allmem p hp)
    have hh := base_actor_only_in (by omega : 2≤X) hprime.2.1 hprime.2.2 hq
    refine ⟨hh.1,?_,hh.2⟩
    intro hd
    have hm := hbadmem q p (allmem p hp) hd
    apply hs p hp
    rcases hqr with rfl | rfl | rfl
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))
    · exact List.mem_append.mpr (Or.inr hm)
  have hm2 : 6*ab.1+1 ∈ basePrimes ab := by simp [basePrimes]
  have hm3 : 12*ab.2+1 ∈ basePrimes ab := by simp [basePrimes]
  have hp2 := base_candidate_all hX ha _ hm2
  have hp3 := base_candidate_all hX ha _ hm3
  exact ⟨ab.1,ab.2,ha.1,⟨hp2.1,by omega⟩,⟨hp3.1,by omega⟩,
    actorOK_symm (hak _ hm2 p1 h1L (Or.inl rfl)),
    actorOK_symm (hak _ hm3 p1 h1L (Or.inl rfl)),hok23,
    hak _ hm2 p4 h4L (Or.inr (Or.inl rfl)),
    hak _ hm2 p5 h5L (Or.inr (Or.inr rfl)),
    hak _ hm3 p4 h4L (Or.inr (Or.inl rfl)),
    hak _ hm3 p5 h5L (Or.inr (Or.inr rfl))⟩

#print axioms base_candidate_all
#print axioms base_candidate_cross
#print axioms base_candidate_pairwise
#print axioms actorOK_symm
#print axioms seed_data_to_base_offer

end Kourovka1599.Bridge
