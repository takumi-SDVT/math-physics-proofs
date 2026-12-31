import Mathlib.Data.Nat.Prime.Basic
import Lean

namespace Kourovka1599.LowSeedPairs

/-- Three actual witnesses for the base R=(p-1)/6+(q-1)/4.
Separate injectivity of p and q suffices; cross-role equality need not be excluded. -/
structure Seed (X R : Nat) where
  p : Fin 3 → Nat
  q : Fin 3 → Nat
  primeP : ∀ i, (p i).Prime
  primeQ : ∀ i, (q i).Prime
  lowerP : ∀ i, X ≤ p i
  lowerQ : ∀ i, X ≤ q i
  upperP : ∀ i, 2 * p i ≤ 3 * X
  upperQ : ∀ i, 2 * q i ≤ 3 * X
  modP : ∀ i, p i % 6 = 1
  modQ : ∀ i, q i % 4 = 1
  ne : ∀ i, p i ≠ q i
  injectP : Function.Injective p
  injectQ : Function.Injective q
  sum : ∀ i, (p i-1)/6 + (q i-1)/4 = R

theorem unique_large_prime_dvd {X n a b : Nat} (hn : 0 < n) (hcap : n < X^2)
    (ha : a.Prime) (hb : b.Prime) (hax : X ≤ a) (hbx : X ≤ b)
    (had : a ∣ n) (hbd : b ∣ n) : a = b := by
  by_contra h
  have hab := Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes ha hb).mpr h) had hbd
  have hle := Nat.le_of_dvd hn hab
  have hlow : X^2 ≤ a*b := by rw [pow_two]; exact Nat.mul_le_mul hax hbx
  omega

/-- No one fixed bad prime can intersect all three separately injective ordered pairs. -/
theorem not_all_hits (p q : Fin 3 → Nat) (hp : Function.Injective p)
    (hq : Function.Injective q) (d : Nat) :
    ¬ ∀ i, p i = d ∨ q i = d := by
  intro h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  all_goals first
    | have e := hp (h0.trans h1.symm); exact (by decide : (0:Fin 3) ≠ 1) e
    | have e := hp (h0.trans h2.symm); exact (by decide : (0:Fin 3) ≠ 2) e
    | have e := hp (h1.trans h2.symm); exact (by decide : (1:Fin 3) ≠ 2) e
    | have e := hq (h0.trans h1.symm); exact (by decide : (0:Fin 3) ≠ 1) e
    | have e := hq (h0.trans h2.symm); exact (by decide : (0:Fin 3) ≠ 2) e
    | have e := hq (h1.trans h2.symm); exact (by decide : (1:Fin 3) ≠ 2) e

theorem seed_survives {X R n : Nat} (s : Seed X R) (hn : 0 < n)
    (hcap : n < X^2) : ∃ i, ¬s.p i ∣ n ∧ ¬s.q i ∣ n := by
  classical
  by_contra hn'
  have hb : ∀ i, s.p i ∣ n ∨ s.q i ∣ n := by
    intro i
    by_cases h : s.p i ∣ n
    · exact Or.inl h
    · right
      by_contra h'
      exact hn' ⟨i,h,h'⟩
  have ⟨d,hdp,hdx,hdd⟩ : ∃ d, d.Prime ∧ X ≤ d ∧ d ∣ n := by
    rcases hb 0 with h|h
    · exact ⟨s.p 0,s.primeP 0,s.lowerP 0,h⟩
    · exact ⟨s.q 0,s.primeQ 0,s.lowerQ 0,h⟩
  apply not_all_hits s.p s.q s.injectP s.injectQ d
  intro i
  rcases hb i with h|h
  · exact Or.inl (unique_large_prime_dvd hn hcap (s.primeP i) hdp (s.lowerP i) hdx h hdd)
  · exact Or.inr (unique_large_prime_dvd hn hcap (s.primeQ i) hdp (s.lowerQ i) hdx h hdd)

/-- Distinct odd primes in a sufficiently narrow interval do not divide one another minus one. -/
theorem narrow_no_div {X a b : Nat} (hX : 3 ≤ X)
    (ha : a.Prime) (hb : b.Prime) (hax : X ≤ a) (hbx : X ≤ b)
    (hbu : 2*b ≤ 3*X) : ¬ a ∣ b-1 := by
  intro hd
  obtain ⟨k,hk⟩ := hd
  have hkpos : 1 ≤ k := by
    cases k with
    | zero => simp at hk; omega
    | succ k => omega
  have hklt : k < 2 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left a h
    rw [← hk] at hle
    omega
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one] at hk
  obtain ⟨u,hu⟩ := ha.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := hb.odd_of_ne_two (by omega)
  omega

/-- Actors for the three-kernel group-count formula, with all arithmetic conditions. -/
structure Triple (X R t : Nat) where
  p : Nat
  q : Nat
  hp : p.Prime
  hq : q.Prime
  ht : t.Prime
  pLarge : X ≤ p
  qLarge : X ≤ q
  pne : p ≠ q
  ptne : p ≠ t
  qtne : q ≠ t
  pq : ¬ p ∣ q-1
  qp : ¬ q ∣ p-1
  pt : ¬ p ∣ t-1
  tp : ¬ t ∣ p-1
  qt : ¬ q ∣ t-1
  tq : ¬ t ∣ q-1
  modP : p % 6 = 1
  modQ : q % 4 = 1
  modT : t % 6 = 1
  sum : (p-1)/6 + (q-1)/4 = R

theorem valid_triple {X R t : Nat} (hX : 3 ≤ X) (s : Seed X R)
    (ht : t.Prime) (htl : 3*X < 2*t) (hcap : t-1 < X^2)
    (htmod : t % 6 = 1) : Nonempty (Triple X R t) := by
  have htpos := ht.two_le
  obtain ⟨i,hp,hq⟩ := seed_survives s (n:=t-1) (by omega) hcap
  have hpu := s.upperP i
  have hqu := s.upperQ i
  have hpL := s.lowerP i
  have hqL := s.lowerQ i
  refine ⟨⟨s.p i,s.q i,s.primeP i,s.primeQ i,ht,hpL,hqL,s.ne i,by omega,by omega,
    narrow_no_div hX (s.primeP i) (s.primeQ i) hpL hqL hqu,
    narrow_no_div hX (s.primeQ i) (s.primeP i) hqL hpL hpu,
    hp,?_,hq,?_,s.modP i,s.modQ i,htmod,s.sum i⟩⟩
  · intro h
    have := Nat.le_of_dvd (by omega : 0 < s.p i-1) h
    omega
  · intro h
    have := Nat.le_of_dvd (by omega : 0 < s.q i-1) h
    omega

/-- Aggregate any exact consecutive list of certified seed data, checking all indices. -/
theorem certified_seed_range {X lo len : Nat}
    (cs : List (Σ R : Nat, Seed X R))
    (h : cs.map Sigma.fst = List.range' lo len) :
    ∀ R, lo ≤ R → R < lo+len → Nonempty (Seed X R) := by
  intro R hl hu
  have hm : R ∈ List.range' lo len := by
    apply List.mem_range'.mpr
    exact ⟨R-lo,by omega,by omega⟩
  rw [← h] at hm
  rcases List.mem_map.mp hm with ⟨c,_,hc⟩
  exact ⟨hc ▸ c.2⟩

theorem seed_range_join {X lo a b : Nat}
    (s₁ : ∀ R, lo ≤ R → R < lo+a → Nonempty (Seed X R))
    (s₂ : ∀ R, lo+a ≤ R → R < lo+a+b → Nonempty (Seed X R)) :
    ∀ R, lo ≤ R → R < lo+(a+b) → Nonempty (Seed X R) := by
  intro R hl hu
  by_cases h : R<lo+a
  · exact s₁ R hl h
  · exact s₂ R (by omega) (by omega)

end Kourovka1599.LowSeedPairs
