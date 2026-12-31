import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Kourovka.Analytic.MajorDenominators

/-!
# R12b Finite Exact Rational Arithmetic Certificate — Core Definitions & Soundness Lemmas

Canonical specification matching `R12b/FINAL/r12_major_lean_sums.py` verbatim,
together with kernel-verified factorization, totient, `cj`, BST membership,
and fixed-denominator floor/ceiling bounding lemmas.
-/

namespace Kourovka.Analytic.MajorCert
open scoped BigOperators
open Kourovka.Analytic.MajorDenominators

/-! ## 1. Canonical Specification Constants & Functions -/

def C0 : ℕ := 969
def C1 : ℕ := 152
def C2 : ℕ := 38
def C3 : ℕ := 136
def C4 : ℕ := 204

def M0 : ℕ := 4
def M1 : ℕ := 6
def M2 : ℕ := 12
def M3 : ℕ := 12
def M4 : ℕ := 4

/-- Exact rational surrogate `cj(Q, c, m)` matching `r12_major_lean_sums.py`:
let `q = Q / gcd(Q, c)`, `f = q.factorization`, `fm = m.factorization`.
If any prime `p` dividing `q` has exponent `f p > max (fm p) 1`, return `0`;
otherwise return `1 / (phi(m) * ∏_{p ∈ f.support \ fm.support} (p - 1))`. -/
noncomputable def cj (Q c m : ℕ) : ℚ :=
  let q := Q / Q.gcd c
  let f := q.factorization
  let fm := m.factorization
  if ∃ p ∈ f.support, max (fm p) 1 < f p then 0
  else 1 / ((Nat.totient m * ∏ p ∈ f.support \ fm.support, (p - 1) : ℕ) : ℚ)

def primes1000 : Finset ℕ :=
  (Finset.Icc 5 1000).filter (fun p => p.Prime ∧ p ≠ 17 ∧ p ≠ 19)

def tail1000 : ℚ := 1 / (3 * (999 : ℚ) ^ 3)
def Smin : ℚ := 9264 / 100000
def Jmin : ℚ := 154 / 100

def lo1000 : ℚ :=
  (3 / 32) * (255 / 256) * (323 / 324) *
    ∏ p ∈ primes1000, (1 - 1 / ((p - 1 : ℕ) : ℚ) ^ 4)

def absup : ℚ :=
  (3 / 32) * (17 / 16) * (19 / 18) *
    (∏ p ∈ primes1000, (1 + 1 / ((p - 1 : ℕ) : ℚ) ^ 4)) / (1 - tail1000)

def e0 : ℚ := 60 / 10 ^ 7
def e1 : ℚ := 88 / 10 ^ 7
def e2 : ℚ := 250 / 10 ^ 8
def e3 : ℚ := 340 / 10 ^ 8
def e4 : ℚ := 86 / 10 ^ 7

noncomputable def absMTerm (q : ℕ) : ℚ :=
  (Nat.totient q : ℚ) *
    (cj q C0 M0 * cj q C1 M1 * cj q C2 M2 * cj q C3 M3 * cj q C4 M4)

noncomputable def absM : ℚ := ∑ q ∈ denoms, absMTerm q

noncomputable def errTerm (q : ℕ) : ℚ :=
  (Nat.totient q : ℚ) *
    ((cj q C0 M0 + e0) * (cj q C1 M1 + e1) * (cj q C2 M2 + e2) *
     (cj q C3 M3 + e3) * (cj q C4 M4 + e4) -
     cj q C0 M0 * cj q C1 M1 * cj q C2 M2 * cj q C3 M3 * cj q C4 M4)

noncomputable def errSum : ℚ := ∑ q ∈ denoms, errTerm q
noncomputable def errNorm : ℚ := errSum * 60 / (Smin * Jmin)

noncomputable def delta3Term (q : ℕ) : ℚ := (Nat.totient q : ℚ) * (cj q C2 M2) ^ 2
noncomputable def delta4Term (q : ℕ) : ℚ := (Nat.totient q : ℚ) * (cj q C3 M3) ^ 2

noncomputable def delta3Main : ℚ := (4 / 38 : ℚ) * ∑ q ∈ denoms, delta3Term q
noncomputable def delta4Main : ℚ := (4 / 136 : ℚ) * ∑ q ∈ denoms, delta4Term q

/-! ## 2. Fast Balanced BST Membership & Sortedness Checkers -/

inductive BST where
  | leaf : BST
  | node : ℕ → BST → BST → BST

def BST.contains (x : ℕ) : BST → Bool
  | .leaf => false
  | .node v l r =>
    if x == v then true
    else if x < v then l.contains x
    else r.contains x

def BST.toList : BST → List ℕ
  | .leaf => []
  | .node v l r => l.toList ++ v :: r.toList

theorem BST.mem_toList_of_contains {x : ℕ} : ∀ {t : BST}, t.contains x = true → x ∈ t.toList
  | .leaf, h => by simp [BST.contains] at h
  | .node v l r, h => by
    simp only [BST.contains] at h
    split_ifs at h with h1 h2
    · simp [BST.toList, beq_iff_eq.mp h1]
    · simp [BST.toList, BST.mem_toList_of_contains h]
    · simp [BST.toList, BST.mem_toList_of_contains h]

def isSortedAux (prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (prev < x) && isSortedAux x xs

def isSorted : List ℕ → Bool
  | [] => true
  | x :: xs => isSortedAux x xs

theorem isSortedAux_lt {prev : ℕ} : ∀ {l : List ℕ}, isSortedAux prev l = true → ∀ x ∈ l, prev < x
  | [], _, _, hx => by simp at hx
  | y :: ys, h, x, hx => by
    simp only [isSortedAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact Nat.lt_trans h.1 (isSortedAux_lt h.2 x hx')

theorem pairwise_lt_of_isSortedAux {prev : ℕ} :
    ∀ {l : List ℕ}, isSortedAux prev l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | y :: ys, h => by
    simp only [isSortedAux, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.pairwise_cons.mpr ⟨isSortedAux_lt h.2, pairwise_lt_of_isSortedAux h.2⟩

theorem pairwise_lt_of_isSorted : ∀ {l : List ℕ}, isSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [isSorted] at h
    exact List.pairwise_cons.mpr ⟨isSortedAux_lt h, pairwise_lt_of_isSortedAux h⟩

theorem nodup_of_isSorted {l : List ℕ} (h : isSorted l = true) : l.Nodup :=
  (pairwise_lt_of_isSorted h).imp (fun hlt => ne_of_lt hlt)

theorem card_toFinset_of_isSorted {l : List ℕ} (h : isSorted l = true) :
    l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup (nodup_of_isSorted h)

/-! ## 3. Certified Prime Factorizations for 89-Smooth Numbers -/

def isPrime89 (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 ||
  p == 23 || p == 29 || p == 31 || p == 37 || p == 41 || p == 43 || p == 47 || p == 53 ||
  p == 59 || p == 61 || p == 67 || p == 71 || p == 73 || p == 79 || p == 83 || p == 89

theorem prime_of_isPrime89 {p : ℕ} (h : isPrime89 p = true) : p.Prime := by
  simp only [isPrime89, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide

def validFactAux (prev : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest => (prev < p) && isPrime89 p && (0 < e) && validFactAux p rest

def prodFact : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodFact rest

def validFact (fs : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  validFactAux 0 fs && (prodFact fs == n)

def lookupExp (fs : List (ℕ × ℕ)) (p : ℕ) : ℕ :=
  match fs with
  | [] => 0
  | (q, e) :: rest => if p == q then e else lookupExp rest p

def phiFact : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => (p - 1) * p ^ (e - 1) * phiFact rest

theorem validFactAux_mono {a b : ℕ} {fs : List (ℕ × ℕ)} (hab : a ≤ b)
    (h : validFactAux b fs = true) : validFactAux a fs = true := by
  cases fs with
  | nil => simp [validFactAux]
  | cons pe rest =>
    rcases pe with ⟨p, e⟩
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨lt_of_le_of_lt hab h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem validFactAux_gt {prev : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, validFactAux prev fs = true → ∀ pe ∈ fs, prev < pe.1
  | [], _, _, h => by simp at h
  | (p, e) :: rest, h, pe, hmem => by
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1.1.1
    · exact Nat.lt_trans h.1.1.1 (validFactAux_gt h.2 pe hmem')

theorem validFactAux_prime {prev : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, validFactAux prev fs = true → ∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2
  | [], _, _, h => by simp at h
  | (p, e) :: rest, h, pe, hmem => by
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨prime_of_isPrime89 h.1.1.2, h.1.2⟩
    · exact validFactAux_prime h.2 pe hmem'

theorem prodFact_pos {prev : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, validFactAux prev fs = true → 0 < prodFact fs
  | [], _ => by simp [prodFact]
  | (p, e) :: rest, h => by
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : p.Prime := prime_of_isPrime89 h.1.1.2
    exact Nat.mul_pos (pow_pos hp.pos e) (prodFact_pos h.2)

theorem lookupExp_eq_zero_of_forall_lt {q : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, (∀ pe ∈ fs, q < pe.1) → lookupExp fs q = 0
  | [], _ => rfl
  | (p, e) :: rest, h => by
    have hlt : q < p := h (p, e) List.mem_cons_self
    have hne : (q == p) = false := beq_false_of_ne (by omega)
    simp only [lookupExp, hne, Bool.false_eq_true, ↓reduceIte]
    exact lookupExp_eq_zero_of_forall_lt (fun pe hpe => h pe (List.mem_cons_of_mem _ hpe))

theorem lookupExp_eq_zero_of_le {prev q : ℕ} {fs : List (ℕ × ℕ)}
    (h : validFactAux prev fs = true) (hq : q ≤ prev) : lookupExp fs q = 0 :=
  lookupExp_eq_zero_of_forall_lt (fun pe hpe => lt_of_le_of_lt hq (validFactAux_gt h pe hpe))

theorem lookupExp_of_mem {prev p e : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, validFactAux prev fs = true → (p, e) ∈ fs → lookupExp fs p = e
  | [], _, h => by simp at h
  | (px, ex) :: rest, h, hmem => by
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hmem with h1 | h2
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      simp [lookupExp]
    · have hgt := validFactAux_gt h.2 (p, e) h2
      have hne : (p == px) = false := beq_false_of_ne (by omega)
      simp only [lookupExp, hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupExp_of_mem h.2 h2

theorem factorization_prodFact {prev : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, validFactAux prev fs = true →
      ∀ q : ℕ, (prodFact fs).factorization q = lookupExp fs q
  | [], _, q => by simp [prodFact, lookupExp]
  | (p, e) :: rest, h, q => by
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : p.Prime := prime_of_isPrime89 h.1.1.2
    have hpos_r : prodFact rest ≠ 0 := (prodFact_pos h.2).ne'
    have hpos_p : p ^ e ≠ 0 := (pow_pos hp.pos e).ne'
    simp only [prodFact, lookupExp]
    rw [Nat.factorization_mul hpos_p hpos_r, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_apply, factorization_prodFact h.2 q]
    by_cases hqp : q = p
    · subst hqp
      have h0 : lookupExp rest q = 0 := lookupExp_eq_zero_of_le h.2 (le_refl q)
      simp [h0]
    · have hne : p ≠ q := Ne.symm hqp
      simp [hqp, hne]

theorem factorization_of_validFact {fs : List (ℕ × ℕ)} {n : ℕ}
    (h : validFact fs n = true) (q : ℕ) :
    n.factorization q = lookupExp fs q := by
  simp only [validFact, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2]
  exact factorization_prodFact h.1 q

theorem pos_of_validFact {fs : List (ℕ × ℕ)} {n : ℕ} (h : validFact fs n = true) : 0 < n := by
  simp only [validFact, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2]
  exact prodFact_pos h.1

theorem coprime_pow_prodFact {p e : ℕ} {fs : List (ℕ × ℕ)}
    (h : validFactAux p fs = true) (hp : p.Prime) :
    Nat.Coprime (p ^ e) (prodFact fs) := by
  apply Nat.Coprime.pow_left
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hpos : prodFact fs ≠ 0 := (prodFact_pos h).ne'
  have h1 : 1 ≤ (prodFact fs).factorization p := by
    rw [← hp.dvd_iff_one_le_factorization hpos]
    exact hdvd
  rw [factorization_prodFact h p, lookupExp_eq_zero_of_le h (le_refl p)] at h1
  omega

theorem totient_prodFact {prev : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, validFactAux prev fs = true →
      Nat.totient (prodFact fs) = phiFact fs
  | [], _ => by simp [prodFact, phiFact]
  | (p, e) :: rest, h => by
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : p.Prime := prime_of_isPrime89 h.1.1.2
    have hcop : Nat.Coprime (p ^ e) (prodFact rest) := coprime_pow_prodFact h.2 hp
    simp only [prodFact, phiFact]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp h.1.2, totient_prodFact h.2]
    ring

theorem totient_of_validFact {fs : List (ℕ × ℕ)} {n : ℕ} (h : validFact fs n = true) :
    Nat.totient n = phiFact fs := by
  simp only [validFact, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2]
  exact totient_prodFact h.1

/-! ## 4. Fast Certified `cj` Evaluator via Prime Factorizations -/

def fC0 : List (ℕ × ℕ) := [(3, 1), (17, 1), (19, 1)]       -- 969
def fC1 : List (ℕ × ℕ) := [(2, 3), (19, 1)]                -- 152
def fC2 : List (ℕ × ℕ) := [(2, 1), (19, 1)]                -- 38
def fC3 : List (ℕ × ℕ) := [(2, 3), (17, 1)]                -- 136
def fC4 : List (ℕ × ℕ) := [(2, 2), (3, 1), (17, 1)]        -- 204

def fM0 : List (ℕ × ℕ) := [(2, 2)]                         -- 4
def fM1 : List (ℕ × ℕ) := [(2, 1), (3, 1)]                 -- 6
def fM2 : List (ℕ × ℕ) := [(2, 2), (3, 1)]                 -- 12
def fM3 : List (ℕ × ℕ) := [(2, 2), (3, 1)]                 -- 12
def fM4 : List (ℕ × ℕ) := [(2, 2)]                         -- 4

theorem valid_fC0 : validFact fC0 C0 = true := by decide
theorem valid_fC1 : validFact fC1 C1 = true := by decide
theorem valid_fC2 : validFact fC2 C2 = true := by decide
theorem valid_fC3 : validFact fC3 C3 = true := by decide
theorem valid_fC4 : validFact fC4 C4 = true := by decide

theorem valid_fM0 : validFact fM0 M0 = true := by decide
theorem valid_fM1 : validFact fM1 M1 = true := by decide
theorem valid_fM2 : validFact fM2 M2 = true := by decide
theorem valid_fM3 : validFact fM3 M3 = true := by decide
theorem valid_fM4 : validFact fM4 M4 = true := by decide

/-- Subtract exponent table `fc` from `fs`, dropping zero exponents.
This gives the exact prime factorization of `Q / gcd(Q, c)`. -/
def subFact (fs fc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match fs with
  | [] => []
  | (p, e) :: rest =>
    let d := e - lookupExp fc p
    if 0 < d then (p, d) :: subFact rest fc else subFact rest fc

/-- Compute the denominator of `cj(Q, c, m)` from factorizations `fs` (of `Q`),
`fc` (of `c`), `fm` (of `m`), returning `0` when `cj = 0`. -/
def cjDenFromSub (fq fm : List (ℕ × ℕ)) : ℕ :=
  if fq.any (fun (p, a) => max (lookupExp fm p) 1 < a) then 0
  else phiFact fm * (fq.foldl (fun acc (p, _) =>
    if lookupExp fm p == 0 then acc * (p - 1) else acc) 1)

def cjDenFact (fs fc fm : List (ℕ × ℕ)) : ℕ :=
  cjDenFromSub (subFact fs fc) fm

theorem validFactAux_subFact {prev : ℕ} {fs fc : List (ℕ × ℕ)}
    (h : validFactAux prev fs = true) : validFactAux prev (subFact fs fc) = true := by
  induction fs generalizing prev with
  | nil => simp [subFact, validFactAux]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [subFact]
    split_ifs with hd
    · simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, hd⟩, ih h.2⟩
    · exact validFactAux_mono (le_of_lt h.1.1.1) (ih h.2)

theorem lookupExp_subFact {prev : ℕ} {fs fc : List (ℕ × ℕ)}
    (h : validFactAux prev fs = true) (q : ℕ) :
    lookupExp (subFact fs fc) q = lookupExp fs q - lookupExp fc q := by
  induction fs generalizing prev with
  | nil => simp [subFact, lookupExp]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [subFact]
    by_cases hqp : q = p
    · subst hqp
      have h0' : lookupExp (subFact rest fc) q = 0 :=
        lookupExp_eq_zero_of_le (validFactAux_subFact h.2) (le_refl q)
      split_ifs with hd
      · simp [lookupExp]
      · simp only [lookupExp, beq_self_eq_true, ↓reduceIte, h0']
        omega
    · have hne : (q == p) = false := beq_false_of_ne hqp
      split_ifs with hd
      · simp only [lookupExp, hne, Bool.false_eq_true, ↓reduceIte]
        exact ih h.2
      · simp only [lookupExp, hne, Bool.false_eq_true, ↓reduceIte]
        exact ih h.2

theorem factorization_div_gcd {Q c : ℕ} (hQ : 0 < Q) (hc : 0 < c) (p : ℕ) :
    (Q / Q.gcd c).factorization p = Q.factorization p - c.factorization p := by
  have hg : Q.gcd c ∣ Q := Nat.gcd_dvd_left Q c
  rw [Nat.factorization_div hg, Finsupp.tsub_apply, Nat.factorization_gcd hQ.ne' hc.ne',
      Finsupp.inf_apply]
  change Q.factorization p - min (Q.factorization p) (c.factorization p) =
    Q.factorization p - c.factorization p
  omega

theorem mem_support_iff_mem_fst {prev : ℕ} {fs : List (ℕ × ℕ)}
    (h : validFactAux prev fs = true) (p : ℕ) :
    (0 < lookupExp fs p) ↔ ∃ e, (p, e) ∈ fs := by
  induction fs generalizing prev with
  | nil => simp [lookupExp]
  | cons pe rest ih =>
    rcases pe with ⟨p0, e0⟩
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [lookupExp]
    by_cases hp : p = p0
    · subst hp
      simp only [beq_self_eq_true, ↓reduceIte, h.1.2, true_iff]
      exact ⟨e0, List.mem_cons_self⟩
    · have hne : (p == p0) = false := beq_false_of_ne hp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih h.2]
      constructor
      · rintro ⟨e, he⟩; exact ⟨e, List.mem_cons_of_mem _ he⟩
      · rintro ⟨e, he⟩
        rcases List.mem_cons.mp he with h1 | h2
        · exfalso; exact hp (Prod.mk.inj h1).1
        · exact ⟨e, h2⟩

theorem foldl_mul_eq_prod {fq fm : List (ℕ × ℕ)} {prev : ℕ}
    (hfq : validFactAux prev fq = true) (acc : ℕ) :
    fq.foldl (fun a (p, _) => if lookupExp fm p == 0 then a * (p - 1) else a) acc =
      acc * ∏ p ∈ (fq.map Prod.fst).toFinset.filter (fun p => lookupExp fm p = 0), (p - 1) := by
  induction fq generalizing prev acc with
  | nil => simp
  | cons pe rest ih =>
    rcases pe with ⟨p0, e0⟩
    simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq] at hfq
    have hnotmem : p0 ∉ (rest.map Prod.fst).toFinset := by
      intro hmem
      rw [List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨⟨p1, e1⟩, h1, hp1⟩
      have hgt := validFactAux_gt hfq.2 (p1, e1) h1
      dsimp at hp1 hgt
      omega
    simp only [List.foldl_cons, List.map_cons, List.toFinset_cons]
    rw [ih hfq.2, Finset.filter_insert]
    by_cases h0 : lookupExp fm p0 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [Finset.prod_insert (by simp [hnotmem])]
      ring
    · have hne : (lookupExp fm p0 == 0) = false := beq_false_of_ne h0
      simp only [hne, h0, Bool.false_eq_true, ↓reduceIte]

theorem cj_eq_of_validFact {Q c m : ℕ} {fs fc fm : List (ℕ × ℕ)}
    (hQ : validFact fs Q = true) (hc : validFact fc c = true) (hm : validFact fm m = true) :
    cj Q c m = if cjDenFact fs fc fm = 0 then 0 else (1 : ℚ) / (cjDenFact fs fc fm : ℚ) := by
  have hQpos : 0 < Q := pos_of_validFact hQ
  have hcpos : 0 < c := pos_of_validFact hc
  have hfs_aux : validFactAux 0 fs = true := (Bool.and_eq_true _ _ ▸ hQ).1
  have hsub_aux : validFactAux 0 (subFact fs fc) = true := validFactAux_subFact hfs_aux
  have hf_eq : ∀ p, (Q / Q.gcd c).factorization p = lookupExp (subFact fs fc) p := by
    intro p
    rw [factorization_div_gcd hQpos hcpos p, factorization_of_validFact hQ p,
        factorization_of_validFact hc p, lookupExp_subFact hfs_aux p]
  have hfm_eq : ∀ p, m.factorization p = lookupExp fm p := factorization_of_validFact hm
  have hsupp_eq : (Q / Q.gcd c).factorization.support = ((subFact fs fc).map Prod.fst).toFinset := by
    ext p
    rw [Finsupp.mem_support_iff, Nat.pos_iff_ne_zero.symm, hf_eq p,
        mem_support_iff_mem_fst hsub_aux p, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨e, he⟩; exact ⟨(p, e), he, rfl⟩
    · rintro ⟨⟨p', e⟩, he, rfl⟩; exact ⟨e, he⟩
  have hcond : (∃ p ∈ (Q / Q.gcd c).factorization.support,
      max (m.factorization p) 1 < (Q / Q.gcd c).factorization p) ↔
      (subFact fs fc).any (fun (p, a) => max (lookupExp fm p) 1 < a) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨p, hp, hlt⟩
      rw [hsupp_eq, List.mem_toFinset, List.mem_map] at hp
      rcases hp with ⟨⟨p', e⟩, hmem, rfl⟩
      refine ⟨(p', e), hmem, ?_⟩
      simp only [decide_eq_true_eq]
      dsimp only at hlt
      rw [hfm_eq p', hf_eq p', lookupExp_of_mem hsub_aux hmem] at hlt
      exact hlt
    · rintro ⟨⟨p, e⟩, hmem, hlt⟩
      simp only [decide_eq_true_eq] at hlt
      refine ⟨p, ?_, ?_⟩
      · rw [hsupp_eq, List.mem_toFinset, List.mem_map]
        exact ⟨(p, e), hmem, rfl⟩
      · rw [hf_eq p, lookupExp_of_mem hsub_aux hmem, hfm_eq p]
        exact hlt
  unfold cj cjDenFact cjDenFromSub
  dsimp only
  by_cases hzero : (subFact fs fc).any (fun (p, a) => max (lookupExp fm p) 1 < a) = true
  · have hzero' : ∃ p ∈ (Q / Q.gcd c).factorization.support,
        max (m.factorization p) 1 < (Q / Q.gcd c).factorization p := hcond.mpr hzero
    rw [ite_eq_left_iff.mpr (fun h => absurd hzero' h), ite_eq_left_iff.mpr (fun h => absurd hzero h), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  · have hzero' : ¬∃ p ∈ (Q / Q.gcd c).factorization.support,
        max (m.factorization p) 1 < (Q / Q.gcd c).factorization p := fun h => hzero (hcond.mp h)
    have hfold := foldl_mul_eq_prod (fm := fm) hsub_aux 1
    simp only [one_mul] at hfold
    have hsdiff : (Q / Q.gcd c).factorization.support \ m.factorization.support =
        ((subFact fs fc).map Prod.fst).toFinset.filter (fun p => lookupExp fm p = 0) := by
      ext p
      simp only [Finset.mem_sdiff, hsupp_eq, Finset.mem_filter, Finsupp.mem_support_iff,
                 hfm_eq p, not_not]
    have hphi : Nat.totient m = phiFact fm := totient_of_validFact hm
    have hphi_pos : 0 < phiFact fm := by
      rw [← hphi]
      exact Nat.totient_pos.mpr (pos_of_validFact hm)
    have hprod_pos : 0 < ∏ p ∈ ((subFact fs fc).map Prod.fst).toFinset.filter
        (fun p => lookupExp fm p = 0), (p - 1) := by
      apply Finset.prod_pos
      intro p hp
      rw [Finset.mem_filter, List.mem_toFinset, List.mem_map] at hp
      rcases hp.1 with ⟨⟨p', e⟩, hmem, rfl⟩
      have hpr := (validFactAux_prime hsub_aux (p', e) hmem).1
      have h2 := hpr.two_le
      omega
    have hden_ne : phiFact fm * (subFact fs fc).foldl
        (fun acc (p, _) => if lookupExp fm p == 0 then acc * (p - 1) else acc) 1 ≠ 0 := by
      rw [hfold]
      exact (Nat.mul_pos hphi_pos hprod_pos).ne'
    rw [ite_eq_right_iff.mpr (fun h => absurd h hzero'), ite_eq_right_iff.mpr (fun h => absurd h hzero), ite_eq_right_iff.mpr (fun h => absurd h hden_ne), hsdiff, hphi, hfold]

/-! ## 5. Fixed-Denominator Floor / Ceiling Arithmetic Lemmas -/

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem nat_le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm] at h
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

theorem floor_div_le_rat {K a b : ℕ} (hK : 0 < K) (hb : 0 < b) :
    (((K * a) / b : ℕ) : ℚ) / (K : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hK' : (0 : ℚ) < K := by exact_mod_cast hK
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_le_div_iff₀ hK' hb']
  have hnat : ((K * a) / b) * b ≤ K * a := Nat.div_mul_le_self (K * a) b
  have hq : (((K * a) / b : ℕ) : ℚ) * (b : ℚ) ≤ (K : ℚ) * (a : ℚ) := by exact_mod_cast hnat
  linarith

theorem rat_le_ceil_div {K a b : ℕ} (hK : 0 < K) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ ((ceilDiv (K * a) b : ℕ) : ℚ) / (K : ℚ) := by
  have hK' : (0 : ℚ) < K := by exact_mod_cast hK
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_le_div_iff₀ hb' hK']
  have hnat : K * a ≤ ceilDiv (K * a) b * b := nat_le_ceilDiv_mul hb
  have hq : (K : ℚ) * (a : ℚ) ≤ ((ceilDiv (K * a) b : ℕ) : ℚ) * (b : ℚ) := by exact_mod_cast hnat
  linarith

/-! ## 6. Term-Level Floor/Ceil Evaluators & Soundness -/

def absMTermFloor (K : ℕ) (fs : List (ℕ × ℕ)) : ℕ :=
  let d0 := cjDenFact fs fC0 fM0
  let d1 := cjDenFact fs fC1 fM1
  let d2 := cjDenFact fs fC2 fM2
  let d3 := cjDenFact fs fC3 fM3
  let d4 := cjDenFact fs fC4 fM4
  let d := d0 * d1 * d2 * d3 * d4
  if d == 0 then 0 else (K * phiFact fs) / d

theorem absMTermFloor_le {K q : ℕ} {fs : List (ℕ × ℕ)}
    (hK : 0 < K) (hq : validFact fs q = true) :
    (absMTermFloor K fs : ℚ) / (K : ℚ) ≤ absMTerm q := by
  unfold absMTermFloor absMTerm
  rw [totient_of_validFact hq,
      cj_eq_of_validFact hq valid_fC0 valid_fM0,
      cj_eq_of_validFact hq valid_fC1 valid_fM1,
      cj_eq_of_validFact hq valid_fC2 valid_fM2,
      cj_eq_of_validFact hq valid_fC3 valid_fM3,
      cj_eq_of_validFact hq valid_fC4 valid_fM4]
  set d0 := cjDenFact fs fC0 fM0
  set d1 := cjDenFact fs fC1 fM1
  set d2 := cjDenFact fs fC2 fM2
  set d3 := cjDenFact fs fC3 fM3
  set d4 := cjDenFact fs fC4 fM4
  by_cases hd : d0 * d1 * d2 * d3 * d4 = 0
  · simp only [hd, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
    positivity
  · have hne : (d0 * d1 * d2 * d3 * d4 == 0) = false := beq_false_of_ne hd
    have h0 : d0 ≠ 0 := by intro h; apply hd; simp [h]
    have h1 : d1 ≠ 0 := by intro h; apply hd; simp [h]
    have h2 : d2 ≠ 0 := by intro h; apply hd; simp [h]
    have h3 : d3 ≠ 0 := by intro h; apply hd; simp [h]
    have h4 : d4 ≠ 0 := by intro h; apply hd; simp [h]
    simp only [hne, Bool.false_eq_true, h0, h1, h2, h3, h4, ↓reduceIte]
    have hrew : (phiFact fs : ℚ) * ((1 / (d0 : ℚ)) * (1 / (d1 : ℚ)) *
        (1 / (d2 : ℚ)) * (1 / (d3 : ℚ)) * (1 / (d4 : ℚ))) =
        (phiFact fs : ℚ) / ((d0 * d1 * d2 * d3 * d4 : ℕ) : ℚ) := by
      push_cast; ring
    rw [hrew]
    exact floor_div_le_rat hK (Nat.pos_of_ne_zero hd)

def delta3TermFloor (K : ℕ) (fs : List (ℕ × ℕ)) : ℕ :=
  let d := cjDenFact fs fC2 fM2
  if d == 0 then 0 else (K * phiFact fs) / (d * d)

theorem delta3TermFloor_le {K q : ℕ} {fs : List (ℕ × ℕ)}
    (hK : 0 < K) (hq : validFact fs q = true) :
    (delta3TermFloor K fs : ℚ) / (K : ℚ) ≤ delta3Term q := by
  unfold delta3TermFloor delta3Term
  rw [totient_of_validFact hq, cj_eq_of_validFact hq valid_fC2 valid_fM2]
  set d := cjDenFact fs fC2 fM2
  by_cases hd : d = 0
  · simp [hd]
  · have hne : (d == 0) = false := beq_false_of_ne hd
    simp only [hne, Bool.false_eq_true, hd, ↓reduceIte]
    have hrew : (phiFact fs : ℚ) * (1 / (d : ℚ)) ^ 2 = (phiFact fs : ℚ) / ((d * d : ℕ) : ℚ) := by
      push_cast; ring
    rw [hrew]
    exact floor_div_le_rat hK (Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hd))

def delta4TermFloor (K : ℕ) (fs : List (ℕ × ℕ)) : ℕ :=
  let d := cjDenFact fs fC3 fM3
  if d == 0 then 0 else (K * phiFact fs) / (d * d)

theorem delta4TermFloor_le {K q : ℕ} {fs : List (ℕ × ℕ)}
    (hK : 0 < K) (hq : validFact fs q = true) :
    (delta4TermFloor K fs : ℚ) / (K : ℚ) ≤ delta4Term q := by
  unfold delta4TermFloor delta4Term
  rw [totient_of_validFact hq, cj_eq_of_validFact hq valid_fC3 valid_fM3]
  set d := cjDenFact fs fC3 fM3
  by_cases hd : d = 0
  · simp [hd]
  · have hne : (d == 0) = false := beq_false_of_ne hd
    simp only [hne, Bool.false_eq_true, hd, ↓reduceIte]
    have hrew : (phiFact fs : ℚ) * (1 / (d : ℚ)) ^ 2 = (phiFact fs : ℚ) / ((d * d : ℕ) : ℚ) := by
      push_cast; ring
    rw [hrew]
    exact floor_div_le_rat hK (Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hd))

/-- Exact numerator/denominator for `(cj_j + E_j / 10^8)` when `cj_j = 0` or `1 / d_j`. -/
def E_den : ℕ := 10 ^ 8
def E0 : ℕ := 600
def E1 : ℕ := 880
def E2 : ℕ := 250
def E3 : ℕ := 340
def E4 : ℕ := 860

def facNum (d ej : ℕ) : ℕ := if d == 0 then ej else E_den + ej * d
def facDen (d : ℕ) : ℕ := if d == 0 then E_den else E_den * d

theorem facNum_div_facDen (d ej : ℕ) :
    ((if d = 0 then (0 : ℚ) else 1 / (d : ℚ)) + (ej : ℚ) / (E_den : ℚ)) =
      (facNum d ej : ℚ) / (facDen d : ℚ) := by
  unfold facNum facDen
  by_cases hd : d = 0
  · simp [hd]
  · have hne : (d == 0) = false := beq_false_of_ne hd
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hEq : (E_den : ℚ) ≠ 0 := by norm_num [E_den]
    simp only [hd, hne, Bool.false_eq_true, ↓reduceIte]
    push_cast
    field_simp [hdq, hEq]

theorem facDen_pos (d : ℕ) : 0 < facDen d := by
  unfold facDen
  by_cases hd : d = 0
  · simp [hd, E_den]
  · have hne : (d == 0) = false := beq_false_of_ne hd
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hd)

def errTermCeil (K : ℕ) (fs : List (ℕ × ℕ)) : ℕ :=
  let d0 := cjDenFact fs fC0 fM0
  let d1 := cjDenFact fs fC1 fM1
  let d2 := cjDenFact fs fC2 fM2
  let d3 := cjDenFact fs fC3 fM3
  let d4 := cjDenFact fs fC4 fM4
  let numP := facNum d0 E0 * facNum d1 E1 * facNum d2 E2 * facNum d3 E3 * facNum d4 E4
  let denP := facDen d0 * facDen d1 * facDen d2 * facDen d3 * facDen d4
  let allPos := d0 * d1 * d2 * d3 * d4
  let numDiff := if allPos == 0 then numP else numP - E_den ^ 5
  ceilDiv (K * phiFact fs * numDiff) denP

theorem errTerm_le_ceil {K q : ℕ} {fs : List (ℕ × ℕ)}
    (hK : 0 < K) (hq : validFact fs q = true) :
    errTerm q ≤ (errTermCeil K fs : ℚ) / (K : ℚ) := by
  unfold errTermCeil errTerm
  rw [totient_of_validFact hq,
      cj_eq_of_validFact hq valid_fC0 valid_fM0,
      cj_eq_of_validFact hq valid_fC1 valid_fM1,
      cj_eq_of_validFact hq valid_fC2 valid_fM2,
      cj_eq_of_validFact hq valid_fC3 valid_fM3,
      cj_eq_of_validFact hq valid_fC4 valid_fM4]
  have he0 : e0 = (E0 : ℚ) / (E_den : ℚ) := by norm_num [e0, E0, E_den]
  have he1 : e1 = (E1 : ℚ) / (E_den : ℚ) := by norm_num [e1, E1, E_den]
  have he2 : e2 = (E2 : ℚ) / (E_den : ℚ) := by norm_num [e2, E2, E_den]
  have he3 : e3 = (E3 : ℚ) / (E_den : ℚ) := by norm_num [e3, E3, E_den]
  have he4 : e4 = (E4 : ℚ) / (E_den : ℚ) := by norm_num [e4, E4, E_den]
  rw [he0, he1, he2, he3, he4]
  set d0 := cjDenFact fs fC0 fM0
  set d1 := cjDenFact fs fC1 fM1
  set d2 := cjDenFact fs fC2 fM2
  set d3 := cjDenFact fs fC3 fM3
  set d4 := cjDenFact fs fC4 fM4
  rw [facNum_div_facDen d0 E0, facNum_div_facDen d1 E1, facNum_div_facDen d2 E2,
      facNum_div_facDen d3 E3, facNum_div_facDen d4 E4]
  set numP := facNum d0 E0 * facNum d1 E1 * facNum d2 E2 * facNum d3 E3 * facNum d4 E4
  set denP := facDen d0 * facDen d1 * facDen d2 * facDen d3 * facDen d4
  have hdenP_pos : 0 < denP := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (facDen_pos d0) (facDen_pos d1))
      (facDen_pos d2)) (facDen_pos d3)) (facDen_pos d4)
  by_cases hd : d0 * d1 * d2 * d3 * d4 = 0
  · have hzero_prod : (if d0 = 0 then (0 : ℚ) else 1 / (d0 : ℚ)) *
        (if d1 = 0 then 0 else 1 / (d1 : ℚ)) *
        (if d2 = 0 then 0 else 1 / (d2 : ℚ)) *
        (if d3 = 0 then 0 else 1 / (d3 : ℚ)) *
        (if d4 = 0 then 0 else 1 / (d4 : ℚ)) = 0 := by
      rcases Nat.mul_eq_zero.mp hd with h | h4
      · rcases Nat.mul_eq_zero.mp h with h | h3
        · rcases Nat.mul_eq_zero.mp h with h | h2
          · rcases Nat.mul_eq_zero.mp h with h0 | h1
            · simp [h0]
            · simp [h1]
          · simp [h2]
        · simp [h3]
      · simp [h4]
    simp only [hd, beq_self_eq_true, ↓reduceIte, hzero_prod, sub_zero]
    have hrew : (phiFact fs : ℚ) * ((facNum d0 E0 : ℚ) / (facDen d0 : ℚ) *
        ((facNum d1 E1 : ℚ) / (facDen d1 : ℚ)) *
        ((facNum d2 E2 : ℚ) / (facDen d2 : ℚ)) *
        ((facNum d3 E3 : ℚ) / (facDen d3 : ℚ)) *
        ((facNum d4 E4 : ℚ) / (facDen d4 : ℚ))) =
        ((phiFact fs * numP : ℕ) : ℚ) / (denP : ℚ) := by
      simp only [numP, denP]; push_cast; ring
    rw [hrew]
    rw [Nat.mul_assoc K (phiFact fs)]
    exact rat_le_ceil_div (a := phiFact fs * numP) (b := denP) hK hdenP_pos
  · have hne : (d0 * d1 * d2 * d3 * d4 == 0) = false := beq_false_of_ne hd
    have h0 : d0 ≠ 0 := by intro h; apply hd; simp [h]
    have h1 : d1 ≠ 0 := by intro h; apply hd; simp [h]
    have h2 : d2 ≠ 0 := by intro h; apply hd; simp [h]
    have h3 : d3 ≠ 0 := by intro h; apply hd; simp [h]
    have h4 : d4 ≠ 0 := by intro h; apply hd; simp [h]
    have hge : E_den ^ 5 ≤ numP := by
      have f0 : E_den ≤ facNum d0 E0 := by simp [facNum, beq_false_of_ne h0]
      have f1 : E_den ≤ facNum d1 E1 := by simp [facNum, beq_false_of_ne h1]
      have f2 : E_den ≤ facNum d2 E2 := by simp [facNum, beq_false_of_ne h2]
      have f3 : E_den ≤ facNum d3 E3 := by simp [facNum, beq_false_of_ne h3]
      have f4 : E_den ≤ facNum d4 E4 := by simp [facNum, beq_false_of_ne h4]
      have h5 : E_den ^ 5 = E_den * E_den * E_den * E_den * E_den := by ring
      rw [h5]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f0 f1) f2) f3) f4
    simp only [hne, Bool.false_eq_true, h0, h1, h2, h3, h4, ↓reduceIte]
    have hden_eq : denP = E_den ^ 5 * (d0 * d1 * d2 * d3 * d4) := by
      simp only [denP, facDen, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2,
                 beq_false_of_ne h3, beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
      ring
    have hdq0 : (d0 : ℚ) ≠ 0 := by exact_mod_cast h0
    have hdq1 : (d1 : ℚ) ≠ 0 := by exact_mod_cast h1
    have hdq2 : (d2 : ℚ) ≠ 0 := by exact_mod_cast h2
    have hdq3 : (d3 : ℚ) ≠ 0 := by exact_mod_cast h3
    have hdq4 : (d4 : ℚ) ≠ 0 := by exact_mod_cast h4
    have hEq : (E_den : ℚ) ≠ 0 := by norm_num [E_den]
    have hsub_cast : ((numP - E_den ^ 5 : ℕ) : ℚ) = (numP : ℚ) - (E_den : ℚ) ^ 5 := by
      rw [Nat.cast_sub hge]; push_cast; rfl
    have hrew : (phiFact fs : ℚ) * ((facNum d0 E0 : ℚ) / (facDen d0 : ℚ) *
        ((facNum d1 E1 : ℚ) / (facDen d1 : ℚ)) *
        ((facNum d2 E2 : ℚ) / (facDen d2 : ℚ)) *
        ((facNum d3 E3 : ℚ) / (facDen d3 : ℚ)) *
        ((facNum d4 E4 : ℚ) / (facDen d4 : ℚ)) -
        1 / (d0 : ℚ) * (1 / (d1 : ℚ)) * (1 / (d2 : ℚ)) * (1 / (d3 : ℚ)) * (1 / (d4 : ℚ))) =
        ((phiFact fs * (numP - E_den ^ 5) : ℕ) : ℚ) / (denP : ℚ) := by
      rw [Nat.cast_mul, hsub_cast]
      have hfd0 : (facDen d0 : ℚ) = (E_den : ℚ) * (d0 : ℚ) := by
        simp [facDen, beq_false_of_ne h0]
      have hfd1 : (facDen d1 : ℚ) = (E_den : ℚ) * (d1 : ℚ) := by
        simp [facDen, beq_false_of_ne h1]
      have hfd2 : (facDen d2 : ℚ) = (E_den : ℚ) * (d2 : ℚ) := by
        simp [facDen, beq_false_of_ne h2]
      have hfd3 : (facDen d3 : ℚ) = (E_den : ℚ) * (d3 : ℚ) := by
        simp [facDen, beq_false_of_ne h3]
      have hfd4 : (facDen d4 : ℚ) = (E_den : ℚ) * (d4 : ℚ) := by
        simp [facDen, beq_false_of_ne h4]
      rw [hden_eq, hfd0, hfd1, hfd2, hfd3, hfd4]
      simp only [numP]
      push_cast
      field_simp [hdq0, hdq1, hdq2, hdq3, hdq4, hEq]
    rw [hrew]
    rw [Nat.mul_assoc K (phiFact fs)]
    exact rat_le_ceil_div (a := phiFact fs * (numP - E_den ^ 5)) (b := denP) hK hdenP_pos

/-! ## 7. Certified Euler-Product Upper & Lower Bounds -/

def prodUpperAux (acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | p :: ps =>
    let d4 := (p - 1) ^ 4
    prodUpperAux (ceilDiv (acc * (d4 + 1)) d4) ps

def prodLowerAux (acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | p :: ps =>
    let d4 := (p - 1) ^ 4
    prodLowerAux ((acc * (d4 - 1)) / d4) ps

theorem prodUpperAux_sound {K : ℕ} (hK : 0 < K) :
    ∀ (ps : List ℕ) (acc : ℕ) (val : ℚ),
      (∀ p ∈ ps, 2 ≤ p) →
      0 ≤ val →
      val ≤ (acc : ℚ) / (K : ℚ) →
      val * (ps.map (fun p => (1 : ℚ) + 1 / ((p - 1 : ℕ) : ℚ) ^ 4)).prod ≤
        (prodUpperAux acc ps : ℚ) / (K : ℚ)
  | [], acc, val, _, _, hval => by simpa [prodUpperAux] using hval
  | p :: ps, acc, val, hps, hv0, hval => by
    simp only [prodUpperAux, List.map_cons, List.prod_cons]
    have hp2 : 2 ≤ p := hps p List.mem_cons_self
    have hd4pos : 0 < (p - 1) ^ 4 := pow_pos (by omega) 4
    have hd4q : (0 : ℚ) < ((p - 1) ^ 4 : ℕ) := by exact_mod_cast hd4pos
    have hK' : (0 : ℚ) < K := by exact_mod_cast hK
    have hfac_eq : (1 : ℚ) + 1 / ((p - 1 : ℕ) : ℚ) ^ 4 =
        (((p - 1) ^ 4 + 1 : ℕ) : ℚ) / (((p - 1) ^ 4 : ℕ) : ℚ) := by
      have hp1ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := by
        have : 0 < p - 1 := by omega
        exact_mod_cast this.ne'
      push_cast; field_simp [hp1ne]
    have hfac_pos : 0 ≤ (1 : ℚ) + 1 / ((p - 1 : ℕ) : ℚ) ^ 4 := by positivity
    have hstep : val * ((1 : ℚ) + 1 / ((p - 1 : ℕ) : ℚ) ^ 4) ≤
        ((ceilDiv (acc * ((p - 1) ^ 4 + 1)) ((p - 1) ^ 4) : ℕ) : ℚ) / (K : ℚ) := by
      calc val * ((1 : ℚ) + 1 / ((p - 1 : ℕ) : ℚ) ^ 4)
          ≤ ((acc : ℚ) / (K : ℚ)) * ((1 : ℚ) + 1 / ((p - 1 : ℕ) : ℚ) ^ 4) :=
            mul_le_mul_of_nonneg_right hval hfac_pos
        _ = ((acc * ((p - 1) ^ 4 + 1) : ℕ) : ℚ) / ((K : ℚ) * (((p - 1) ^ 4 : ℕ) : ℚ)) := by
            rw [hfac_eq]; push_cast; ring
        _ ≤ ((ceilDiv (acc * ((p - 1) ^ 4 + 1)) ((p - 1) ^ 4) : ℕ) : ℚ) / (K : ℚ) := by
            rw [div_le_div_iff₀ (mul_pos hK' hd4q) hK']
            have hnat := nat_le_ceilDiv_mul (a := acc * ((p - 1) ^ 4 + 1)) hd4pos
            have hq : ((acc * ((p - 1) ^ 4 + 1) : ℕ) : ℚ) ≤
                ((ceilDiv (acc * ((p - 1) ^ 4 + 1)) ((p - 1) ^ 4) : ℕ) : ℚ) *
                (((p - 1) ^ 4 : ℕ) : ℚ) := by exact_mod_cast hnat
            nlinarith
    rw [← mul_assoc]
    exact prodUpperAux_sound hK ps _ _ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      (mul_nonneg hv0 hfac_pos) hstep

theorem prodLowerAux_sound {K : ℕ} (hK : 0 < K) :
    ∀ (ps : List ℕ) (acc : ℕ) (val : ℚ),
      (∀ p ∈ ps, 2 ≤ p) →
      (acc : ℚ) / (K : ℚ) ≤ val →
      (prodLowerAux acc ps : ℚ) / (K : ℚ) ≤
        val * (ps.map (fun p => (1 : ℚ) - 1 / ((p - 1 : ℕ) : ℚ) ^ 4)).prod
  | [], acc, val, _, hval => by simpa [prodLowerAux] using hval
  | p :: ps, acc, val, hps, hval => by
    simp only [prodLowerAux, List.map_cons, List.prod_cons]
    have hp2 : 2 ≤ p := hps p List.mem_cons_self
    have hd4pos : 0 < (p - 1) ^ 4 := pow_pos (by omega) 4
    have hd4ge1 : 1 ≤ (p - 1) ^ 4 := hd4pos
    have hd4q : (0 : ℚ) < ((p - 1) ^ 4 : ℕ) := by exact_mod_cast hd4pos
    have hK' : (0 : ℚ) < K := by exact_mod_cast hK
    have hfac_eq : (1 : ℚ) - 1 / ((p - 1 : ℕ) : ℚ) ^ 4 =
        (((p - 1) ^ 4 - 1 : ℕ) : ℚ) / (((p - 1) ^ 4 : ℕ) : ℚ) := by
      have hp1ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := by
        have : 0 < p - 1 := by omega
        exact_mod_cast this.ne'
      rw [Nat.cast_sub hd4ge1]; push_cast; field_simp [hp1ne]
    have hfac_nonneg : 0 ≤ (1 : ℚ) - 1 / ((p - 1 : ℕ) : ℚ) ^ 4 := by
      rw [hfac_eq]; positivity
    have hstep : (((acc * ((p - 1) ^ 4 - 1)) / ((p - 1) ^ 4) : ℕ) : ℚ) / (K : ℚ) ≤
        val * ((1 : ℚ) - 1 / ((p - 1 : ℕ) : ℚ) ^ 4) := by
      calc (((acc * ((p - 1) ^ 4 - 1)) / ((p - 1) ^ 4) : ℕ) : ℚ) / (K : ℚ)
          ≤ ((acc * ((p - 1) ^ 4 - 1) : ℕ) : ℚ) / ((K : ℚ) * (((p - 1) ^ 4 : ℕ) : ℚ)) := by
            rw [div_le_div_iff₀ hK' (mul_pos hK' hd4q)]
            have hnat := Nat.div_mul_le_self (acc * ((p - 1) ^ 4 - 1)) ((p - 1) ^ 4)
            have hq : (((acc * ((p - 1) ^ 4 - 1)) / ((p - 1) ^ 4) : ℕ) : ℚ) *
                (((p - 1) ^ 4 : ℕ) : ℚ) ≤ ((acc * ((p - 1) ^ 4 - 1) : ℕ) : ℚ) := by
              exact_mod_cast hnat
            nlinarith
        _ = ((acc : ℚ) / (K : ℚ)) * ((1 : ℚ) - 1 / ((p - 1 : ℕ) : ℚ) ^ 4) := by
            rw [hfac_eq]; push_cast; ring
        _ ≤ val * ((1 : ℚ) - 1 / ((p - 1 : ℕ) : ℚ) ^ 4) :=
            mul_le_mul_of_nonneg_right hval hfac_nonneg
    rw [← mul_assoc]
    exact prodLowerAux_sound hK ps _ _ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hstep

/-! ## 8. Fast 31-Smooth Totient Lower Bounder for `91 ≤ q ≤ 2048` -/

def stripPrime (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p == 0 then
      let (e, r) := stripPrime p fuel (n / p)
      (e + 1, r)
    else (0, n)

def P11 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def factorSmooth31Aux : List ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | [], n => ([], n)
  | p :: ps, n =>
    let (e, r) := stripPrime p 12 n
    let (rest, rem) := factorSmooth31Aux ps r
    if 0 < e then ((p, e) :: rest, rem) else (rest, rem)

def checkPhiGe32 (q : ℕ) : Bool :=
  let (fs, rem) := factorSmooth31Aux P11 q
  if 1 < rem then true
  else 32 ≤ phiFact fs

theorem stripPrime_spec {p : ℕ} (hp : 2 ≤ p) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel →
      let (e, r) := stripPrime p fuel n
      n = p ^ e * r ∧ (0 < n → ¬ p ∣ r)
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp [stripPrime]
  | fuel + 1, n, hn => by
    simp only [stripPrime]
    split_ifs with hdiv
    · have hdv : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      have hlt : n / p < 2 ^ fuel := by
        have h1 : n / p ≤ n / 2 := Nat.div_le_div_left hp (by omega)
        have h2 : n / 2 < 2 ^ fuel := by
          rw [Nat.pow_succ'] at hn
          omega
        omega
      have ih := stripPrime_spec hp fuel (n / p) hlt
      rcases hst : stripPrime p fuel (n / p) with ⟨e, r⟩
      rw [hst] at ih
      dsimp only at ih ⊢
      refine ⟨?_, ?_⟩
      · rw [pow_succ', mul_assoc, ← ih.1, Nat.mul_div_cancel' hdv]
      · intro hnpos
        have hdivpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hnpos hdv) (by omega)
        exact ih.2 hdivpos
    · dsimp only
      refine ⟨by ring, ?_⟩
      intro _ hdv
      have h0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hdv
      exact hdiv (beq_iff_eq.mpr h0)

theorem factorSmooth31Aux_spec :
    ∀ (ps : List ℕ) (n : ℕ), 0 < n → n < 2 ^ 12 →
      (∀ p ∈ ps, p.Prime ∧ isPrime89 p = true) →
      ps.Pairwise (· < ·) →
      let (fs, rem) := factorSmooth31Aux ps n
      n = prodFact fs * rem ∧
      0 < rem ∧
      (∀ p ∈ ps, ¬ p ∣ rem) ∧
      (∀ prev, (∀ p ∈ ps, prev < p) → validFactAux prev fs = true)
  | [], n, hnpos, _, _, _ => by
    simp [factorSmooth31Aux, prodFact, validFactAux, hnpos]
  | p :: ps, n, hnpos, hnlt, hprimes, hpair => by
    have hp : p.Prime := (hprimes p List.mem_cons_self).1
    have hp89 : isPrime89 p = true := (hprimes p List.mem_cons_self).2
    have hsp := stripPrime_spec hp.two_le 12 n hnlt
    rcases hst : stripPrime p 12 n with ⟨e, r⟩
    rw [hst] at hsp
    dsimp only at hsp
    have hrpos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp at hsp; omega
      · exact hpos
    have hrle : r ≤ n := by
      have : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      nlinarith [hsp.1]
    have hpair' := List.pairwise_cons.mp hpair
    have ih := factorSmooth31Aux_spec ps r hrpos (lt_of_le_of_lt hrle hnlt)
      (fun q hq => hprimes q (List.mem_cons_of_mem _ hq)) hpair'.2
    rcases hrec : factorSmooth31Aux ps r with ⟨rest, rem⟩
    rw [hrec] at ih
    dsimp only at ih
    simp only [factorSmooth31Aux, hst, hrec]
    have hndvd_p : ¬ p ∣ rem := by
      intro hdvd
      have h1 : p ∣ r := by
        rw [ih.1]; exact dvd_mul_of_dvd_right hdvd _
      exact hsp.2 hnpos h1
    split_ifs with he
    · dsimp only
      refine ⟨?_, ih.2.1, ?_, ?_⟩
      · simp only [prodFact]; rw [hsp.1, ih.1]; ring
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hndvd_p
        · exact ih.2.2.1 q hq'
      · intro prev hprev
        simp only [validFactAux, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hprev p List.mem_cons_self, hp89⟩, he⟩, ih.2.2.2 p hpair'.1⟩
    · have he0 : e = 0 := by omega
      subst he0
      dsimp only
      refine ⟨?_, ih.2.1, ?_, ?_⟩
      · rw [hsp.1, pow_zero, one_mul, ih.1]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hndvd_p
        · exact ih.2.2.1 q hq'
      · intro prev hprev
        exact ih.2.2.2 prev (fun q hq => hprev q (List.mem_cons_of_mem _ hq))

theorem totient_ge_32_of_check {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2048)
    (hchk : checkPhiGe32 q = true) : 32 ≤ Nat.totient q := by
  have hP11_prime : ∀ p ∈ P11, p.Prime ∧ isPrime89 p = true := by decide
  have hP11_pair : P11.Pairwise (· < ·) := by decide
  have hspec := factorSmooth31Aux_spec P11 q (by omega) (by omega) hP11_prime hP11_pair
  unfold checkPhiGe32 at hchk
  rcases hres : factorSmooth31Aux P11 q with ⟨fs, rem⟩
  rw [hres] at hspec hchk
  dsimp only at hspec hchk
  split_ifs at hchk with hrem
  · -- rem > 1: its smallest prime factor p is not in P11, hence p ≥ 37
    have hrem_ne1 : rem ≠ 1 := by omega
    set p := rem.minFac
    have hp : p.Prime := Nat.minFac_prime hrem_ne1
    have hp_dvd_rem : p ∣ rem := Nat.minFac_dvd rem
    have hp_dvd_q : p ∣ q := by rw [hspec.1]; exact dvd_mul_of_dvd_right hp_dvd_rem _
    have hp_not_mem : p ∉ P11 := fun hmem => hspec.2.2.1 p hmem hp_dvd_rem
    have hp_ge37 : 37 ≤ p := by
      by_contra hlt
      push Not at hlt
      have hsmall : ∀ n : Fin 37, n.val.Prime → n.val ∈ P11 := by decide
      exact hp_not_mem (hsmall ⟨p, hlt⟩ hp)
    have hphi_dvd : Nat.totient p ∣ Nat.totient q := Nat.totient_dvd_of_dvd hp_dvd_q
    have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have hle : Nat.totient p ≤ Nat.totient q := Nat.le_of_dvd hphi_pos hphi_dvd
    rw [Nat.totient_prime hp] at hle
    omega
  · -- rem = 1: q = prodFact fs, so Nat.totient q = phiFact fs ≥ 32
    have hrem1 : rem = 1 := by have := hspec.2.1; omega
    have hqeq : prodFact fs = q := by rw [hspec.1, hrem1, mul_one]
    have hval : validFact fs q = true := by
      simp only [validFact, Bool.and_eq_true, beq_iff_eq]
      exact ⟨hspec.2.2.2 0 (by decide), hqeq⟩
    rw [totient_of_validFact hval]
    exact of_decide_eq_true hchk

/-! ## 9. Kernel-Fast Fuel-Based `gcd` and `lcm` (Avoids `WellFounded.fix` in Kernel) -/

def gcdFuel : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | _ + 1, 0, b => some b
  | fuel + 1, a, b => gcdFuel fuel (b % a) a

theorem gcdFuel_eq_gcd : ∀ {fuel a b g : ℕ}, gcdFuel fuel a b = some g → Nat.gcd a b = g
  | 0, _, _, _, h => by simp [gcdFuel] at h
  | _ + 1, 0, b, g, h => by simp [gcdFuel] at h; simp [h]
  | fuel + 1, a + 1, b, g, h => by
    simp only [gcdFuel] at h
    rw [Nat.gcd_rec (a + 1) b]
    exact gcdFuel_eq_gcd h

def lcmDivGcdFuel (m c q : ℕ) : Option ℕ :=
  match gcdFuel 30 q c with
  | none => none
  | some g =>
    let r := q / g
    match gcdFuel 30 m r with
    | none => none
    | some g2 => some (m * r / g2)

theorem lcmDivGcdFuel_eq {m c q v : ℕ} (h : lcmDivGcdFuel m c q = some v) :
    Nat.lcm m (q / q.gcd c) = v := by
  unfold lcmDivGcdFuel at h
  cases hg1 : gcdFuel 30 q c with
  | none => simp [hg1] at h
  | some g1 =>
    rw [hg1] at h
    have h1 : q.gcd c = g1 := gcdFuel_eq_gcd hg1
    dsimp only at h
    cases hg2 : gcdFuel 30 m (q / g1) with
    | none => simp [hg2] at h
    | some g2 =>
      rw [hg2] at h
      have h2 : m.gcd (q / g1) = g2 := gcdFuel_eq_gcd hg2
      simp only [Option.some.injEq] at h
      rw [h1, Nat.lcm, h2, h]

end Kourovka.Analytic.MajorCert
