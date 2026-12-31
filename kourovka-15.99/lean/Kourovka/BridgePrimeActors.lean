import Kourovka.Statement
import Kourovka.BridgeDivisibility
import Kourovka.BridgeSelection
import Mathlib.Data.Nat.Prime.Basic

/-! Bridge exclusion lemmas specialized to actual distinct primes.
The large lists of primes and their proof objects still remain to be certified
by a Lean checker. -/
namespace Kourovka1599.Bridge

theorem prime_list_pairwise_coprime (l : List Nat)
    (hn : l.Nodup) (hp : ∀ p ∈ l, Nat.Prime p) :
    l.Pairwise Nat.Coprime := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih hh.2 (fun p hp' => hp p (List.mem_cons_of_mem a hp'))⟩
    intro b hb
    apply (Nat.coprime_primes (hp a (by simp)) (hp b (List.mem_cons_of_mem a hb))).mpr
    intro he
    exact hh.1 (he ▸ hb)

theorem prime_actor_forbidden_bound (X q : Nat) (C : List Nat)
    (hX : 0 < X) (hqX : X ≤ q) (hq : 1 < q) (hcap : q < X^3)
    (hn : C.Nodup) (hp : ∀ p ∈ C, Nat.Prime p)
    (hlarge : ∀ p ∈ C, X ≤ p)
    (hwidth : ∀ p ∈ C, ∀ p' ∈ C, p ≤ p' → p'-p < X) :
    (actorForbidden C q).length ≤ 4 :=
  actor_forbidden_bound X q C hX hqX hq hcap hn
    (prime_list_pairwise_coprime C hn hp) hlarge hwidth

theorem actor_ok_of_not_forbidden {C : List Nat} {p q : Nat}
    (hp : p ∈ C) (h : p ∉ actorForbidden C q) : actorOK p q := by
  unfold actorOK
  rw [mem_actorForbidden] at h
  simp only [hp, true_and, not_or] at h
  exact h

theorem choose_five_against_one (C : List Nat) (q : Nat)
    (hn : C.Nodup) (hc : 5 ≤ C.length)
    (hF : (actorForbidden C q).length ≤ 4) :
    ∃ p ∈ C, actorOK p q := by
  obtain ⟨p,hp,hf⟩ := exists_survivor C (actorForbidden C q) hn (by omega)
  exact ⟨p,hp,actor_ok_of_not_forbidden hp hf⟩

theorem choose_nine_against_two (C : List Nat) (q r : Nat)
    (hn : C.Nodup) (hc : 9 ≤ C.length)
    (hq : (actorForbidden C q).length ≤ 4)
    (hr : (actorForbidden C r).length ≤ 4) :
    ∃ p ∈ C, actorOK p q ∧ actorOK p r := by
  obtain ⟨p,hp,hfq,hfr⟩ := avoid_two C (actorForbidden C q) (actorForbidden C r) 4
    hn hc hq hr
  exact ⟨p,hp,actor_ok_of_not_forbidden hp hfq,actor_ok_of_not_forbidden hp hfr⟩

#print axioms prime_list_pairwise_coprime
#print axioms prime_actor_forbidden_bound
#print axioms actor_ok_of_not_forbidden
#print axioms choose_five_against_one
#print axioms choose_nine_against_two

end Kourovka1599.Bridge
