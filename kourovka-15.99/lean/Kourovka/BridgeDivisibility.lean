import Lean

/-!
Arithmetic behind the forbidden-count bound. Pairwise coprime factors are
explicit hypotheses; converting distinct primes to coprime factors and the
actual finite data into these hypotheses remains to be connected.
-/
namespace Kourovka1599.Bridge

theorem coprime_prod_right (a : Nat) (l : List Nat)
    (h : ∀ b ∈ l, a.Coprime b) : a.Coprime l.prod := by
  induction l with
  | nil => exact Nat.coprime_one_right a
  | cons b bs ih =>
    have hb : a.Coprime b := h b (by simp)
    have hs : a.Coprime bs.prod := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    simpa only [List.prod_cons] using hb.mul_right hs

/-- Pairwise coprime divisors divide the same number as a product. -/
theorem coprime_product_dvd (l : List Nat) (n : Nat)
    (hp : l.Pairwise Nat.Coprime) (hd : ∀ a ∈ l, a ∣ n) : l.prod ∣ n := by
  induction l with
  | nil => exact Nat.one_dvd n
  | cons a l ih =>
    have hh := List.pairwise_cons.mp hp
    have hc : a.Coprime l.prod := coprime_prod_right a l hh.1
    have hl : l.prod ∣ n := ih hh.2 (fun b hb => hd b (List.mem_cons_of_mem a hb))
    simpa only [List.prod_cons] using hc.mul_dvd_of_dvd_of_dvd (hd a (by simp)) hl

theorem prod_lower (X : Nat) (l : List Nat) (h : ∀ a ∈ l, X ≤ a) :
    X ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    rw [List.length_cons, Nat.pow_succ, List.prod_cons]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul ha hl

/-- If n < X^(K+1), at most K pairwise coprime divisors of n are ≥ X. -/
theorem factor_budget (X K n : Nat) (l : List Nat)
    (hX : 0 < X) (hn : 0 < n) (hcap : n < X^(K+1))
    (hp : l.Pairwise Nat.Coprime)
    (hlarge : ∀ a ∈ l, X ≤ a) (hd : ∀ a ∈ l, a ∣ n) :
    l.length ≤ K := by
  have hdprod := coprime_product_dvd l n hp hd
  have hple := Nat.le_of_dvd hn hdprod
  have hlow := prod_lower X l hlarge
  by_cases h : l.length ≤ K
  · exact h
  · have he : K+1 ≤ l.length := by omega
    have hpow := Nat.pow_le_pow_right hX he
    omega

/-- Two distinct positive candidates closer than X cannot both be 1 modulo
q when q≥X. Used for the q | p-1 part of a forbidden cluster. -/
theorem narrow_congruence_impossible {X q p p' : Nat}
    (hp : 0 < p) (hlt : p < p') (hdiam : p'-p < X)
    (hq : X ≤ q) (hd : q ∣ p-1) (hd' : q ∣ p'-1) : False := by
  have hs := Nat.dvd_sub hd' hd
  have heq : p'-1-(p-1) = p'-p := by omega
  rw [heq] at hs
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hs
  omega

/-- With the production cap below X^3 the incoming divisibility exclusions
are at most two pairwise coprime candidates of size at least X. -/
theorem divisor_budget_two {X q : Nat} (l : List Nat)
    (hX : 0 < X) (hq : 1 < q) (hcap : q < X^3)
    (hp : l.Pairwise Nat.Coprime)
    (hlarge : ∀ a ∈ l, X ≤ a) (hd : ∀ a ∈ l, a ∣ q-1) :
    l.length ≤ 2 := by
  apply factor_budget X 2 (q-1) l hX (by omega) _ hp hlarge hd
  change q-1 < X^3
  omega

theorem nodup_all_equal_length_le_one (l : List Nat) (hn : l.Nodup)
    (hall : ∀ a ∈ l, ∀ b ∈ l, a=b) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a l =>
    have hs : a::l ⊆ [a] := by
      intro x hx
      have he := hall x hx a (by simp)
      simpa using he
    simpa using hn.length_le_of_subset hs

def actorForbidden (C : List Nat) (q : Nat) : List Nat :=
  C.filter (fun p => decide (p=q)) ++
  C.filter (fun p => decide (p ∣ q-1)) ++
  C.filter (fun p => decide (q ∣ p-1))

/-- The actual exclusion list for one already chosen actor: equality accounts
for at most one, divisors of q-1 account for at most two, and candidates that
are 1 mod q account for at most one. No claim of primality is made here:
the hypotheses include pairwise coprimality, distinctness and cluster bounds. -/
theorem actor_forbidden_bound (X q : Nat) (C : List Nat)
    (hX : 0 < X) (hqX : X ≤ q) (hq : 1 < q) (hcap : q < X^3)
    (hn : C.Nodup) (hp : C.Pairwise Nat.Coprime)
    (hlarge : ∀ p ∈ C, X ≤ p)
    (hwidth : ∀ p ∈ C, ∀ p' ∈ C, p ≤ p' → p'-p < X) :
    (actorForbidden C q).length ≤ 4 := by
  let eqs := C.filter (fun p => decide (p=q))
  let ins := C.filter (fun p => decide (p ∣ q-1))
  let outs := C.filter (fun p => decide (q ∣ p-1))
  have heq : eqs.length ≤ 1 := by
    have hs : eqs ⊆ [q] := by
      intro p hm
      have hmem := List.mem_filter.mp hm
      have h : p=q := of_decide_eq_true hmem.2
      simpa using h
    simpa using (List.filter_sublist.nodup hn : eqs.Nodup).length_le_of_subset hs
  have hin : ins.length ≤ 2 := by
    apply divisor_budget_two ins hX hq hcap (hp.filter _) _ _
    · intro p hm
      exact hlarge p (List.mem_filter.mp hm).1
    · intro p hm
      exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hout : outs.length ≤ 1 := by
    apply nodup_all_equal_length_le_one outs (List.filter_sublist.nodup hn)
    intro p hm p' hm'
    have hmem := List.mem_filter.mp hm
    have hmem' := List.mem_filter.mp hm'
    have hd : q ∣ p-1 := of_decide_eq_true hmem.2
    have hd' : q ∣ p'-1 := of_decide_eq_true hmem'.2
    have hpos := hlarge p hmem.1
    have hpos' := hlarge p' hmem'.1
    by_cases h : p=p'
    · exact h
    · rcases Nat.lt_or_gt_of_ne h with hlt | hlt
      · exact False.elim (narrow_congruence_impossible (by omega) hlt
          (hwidth p hmem.1 p' hmem'.1 (by omega)) hqX hd hd')
      · exact False.elim (narrow_congruence_impossible (by omega) hlt
          (hwidth p' hmem'.1 p hmem.1 (by omega)) hqX hd' hd)
  change (eqs ++ ins ++ outs).length ≤ 4
  simp only [List.length_append]
  omega

theorem mem_actorForbidden {C : List Nat} {q p : Nat} :
    p ∈ actorForbidden C q ↔ p ∈ C ∧ (p=q ∨ p ∣ q-1 ∨ q ∣ p-1) := by
  simp only [actorForbidden,List.mem_append,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro h
    rcases h with (h|h)|h
    · exact ⟨h.1,Or.inl h.2⟩
    · exact ⟨h.1,Or.inr (Or.inl h.2)⟩
    · exact ⟨h.1,Or.inr (Or.inr h.2)⟩
  · rintro ⟨h,h'|h'|h'⟩
    · exact Or.inl (Or.inl ⟨h,h'⟩)
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact Or.inr ⟨h,h'⟩

#print axioms coprime_prod_right
#print axioms coprime_product_dvd
#print axioms prod_lower
#print axioms factor_budget
#print axioms narrow_congruence_impossible
#print axioms divisor_budget_two
#print axioms actor_forbidden_bound
#print axioms mem_actorForbidden

end Kourovka1599.Bridge
