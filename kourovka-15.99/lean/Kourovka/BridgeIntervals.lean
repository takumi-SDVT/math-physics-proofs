import Lean

/-!
Elementary exact-arithmetic lemmas used by the F5 finite bridge.
These do not assert the primality data, seed count or group formula.
-/
namespace Kourovka1599.Bridge

structure Band where
  lo : Nat
  hi : Nat

def chainFrom (a : Band) : List Band → Prop
  | [] => True
  | b :: bs => b.lo ≤ a.hi + 1 ∧ chainFrom b bs

def lastBand (a : Band) : List Band → Band
  | [] => a
  | b :: bs => lastBand b bs

/-- Consecutive integer bands with no integer gap cover all integers between
the first lower and last upper endpoints. They need not have equal widths. -/
theorem chain_covers (a : Band) (bs : List Band) (t : Nat)
    (hc : chainFrom a bs) (hl : a.lo ≤ t) (hu : t ≤ (lastBand a bs).hi) :
    ∃ b ∈ a :: bs, b.lo ≤ t ∧ t ≤ b.hi := by
  induction bs generalizing a with
  | nil =>
    exact ⟨a, by simp, hl, hu⟩
  | cons b bs ih =>
    change b.lo ≤ a.hi + 1 ∧ chainFrom b bs at hc
    change t ≤ (lastBand b bs).hi at hu
    by_cases ht : t ≤ a.hi
    · exact ⟨a, by simp, hl, ht⟩
    · have hb : b.lo ≤ t := by
        omega
      obtain ⟨d, hd, hdl, hdu⟩ := ih b hc.2 hb hu
      exact ⟨d, List.mem_cons_of_mem a hd, hdl, hdu⟩

/-- If a target lies in the robust band determined by the largest and smallest
shift, every member of the cluster yields a valid predecessor in [A,H].
This is why the subsequent exclusion/selection can choose any surviving prime. -/
theorem robust_shift {A H c lo hi t a : Nat}
    (hal : lo ≤ a) (hau : a ≤ hi)
    (htl : A + c * hi ≤ t) (htu : t ≤ H + c * lo) :
    ∃ x : Nat, A ≤ x ∧ x ≤ H ∧ t = x + c * a := by
  have hmul₁ := Nat.mul_le_mul_left c hau
  have hmul₂ := Nat.mul_le_mul_left c hal
  refine ⟨t - c * a, ?_, ?_, ?_⟩ <;> omega

/-- A gap of at most the residue stride yields adjacent coordinates within
a fixed residue class. This statement uses multiplication of coordinates by 38,
rather than enumerating every integer in the covered interval. -/
theorem stride38_adjacency {q r ρ : Nat}
    (h : 38 * r + ρ ≤ (38 * q + ρ) + 38) :
    r ≤ q + 1 := by omega

def bResidue (b : Fin 4) : Nat :=
  if b.val < 2 then b.val else b.val + 8

/-- The five stage-2 offsets and four stage-3 offsets cover every mod-19 class
under 2a+b. This is a finite kernel-checked proposition, not a trusted test. -/
theorem mod19_cover :
    ∀ r : Fin 19, ∃ a : Fin 5, ∃ b : Fin 4,
      (2*a.val + bResidue b) % 19 = r.val := by
  decide

/-- Including the two stage-1 offsets, the attainable shifts cover all 38
residue classes. -/
theorem mod38_cover :
    ∀ r : Fin 38, ∃ e : Fin 2, ∃ a : Fin 5, ∃ b : Fin 4,
      (323*e.val + 136*a.val + 68*bResidue b) % 38 = r.val := by
  decide

theorem stage1_parity_shift (a : Nat) :
    323*a % 38 = if a % 2 = 0 then 0 else 19 := by
  split <;> omega

theorem final_numeric_joins :
    71036188131 ≤ 113341017634 ∧
    2*10^24-1 ≤ 2040005559820223545014963 := by decide

def shiftedBand (A H c : Nat) (B : Band) : Band :=
  ⟨A+c*B.hi, H+c*B.lo⟩

/-- Combine interval-chain coverage and the robust-band argument:
some cluster has a usable predecessor for *every* member between its bounds. -/
theorem cluster_chain_predecessors (A H c t : Nat) (first : Band) (rest : List Band)
    (hc : chainFrom (shiftedBand A H c first) (rest.map (shiftedBand A H c)))
    (hl : (shiftedBand A H c first).lo ≤ t)
    (hu : t ≤ (lastBand (shiftedBand A H c first)
        (rest.map (shiftedBand A H c))).hi) :
    ∃ B ∈ first :: rest, ∀ a : Nat, B.lo ≤ a → a ≤ B.hi →
      ∃ x : Nat, A ≤ x ∧ x ≤ H ∧ t = x + c * a := by
  obtain ⟨d, hd, hdl, hdu⟩ := chain_covers (shiftedBand A H c first)
      (rest.map (shiftedBand A H c)) t hc hl hu
  have hmap : d ∈ (first :: rest).map (shiftedBand A H c) := hd
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hmap
  exact ⟨B,hB,fun a hal hau => robust_shift hal hau hdl hdu⟩

/-- Exact residue transport in a predecessor obtained from a cluster. -/
theorem predecessor_mod38 {t x d ρ σ : Nat} (h : t = x + d)
    (hd : d % 38 = σ) (ht : t % 38 = (ρ + σ) % 38) (hr : ρ < 38) :
    x % 38 = ρ := by omega

/-- Robust-chain selection respects the residue requirement for every candidate.
Actual noncrossing prime selection is a separate finite cardinality lemma. -/
theorem cluster_chain_predecessors_mod38 (A H c t ρ σ : Nat)
    (first : Band) (rest : List Band)
    (hc : chainFrom (shiftedBand A H c first) (rest.map (shiftedBand A H c)))
    (hl : (shiftedBand A H c first).lo ≤ t)
    (hu : t ≤ (lastBand (shiftedBand A H c first)
        (rest.map (shiftedBand A H c))).hi)
    (ht : t % 38 = (ρ + σ) % 38) (hr : ρ < 38) :
    ∃ B ∈ first :: rest, ∀ a : Nat, B.lo ≤ a → a ≤ B.hi →
      c*a % 38 = σ → ∃ x : Nat, A ≤ x ∧ x ≤ H ∧
        t = x + c*a ∧ x % 38 = ρ := by
  obtain ⟨B,hB,h⟩ := cluster_chain_predecessors A H c t first rest hc hl hu
  refine ⟨B,hB,?_⟩
  intro a hal hau ha
  obtain ⟨x,hxl,hxu,hx⟩ := h a hal hau
  exact ⟨x,hxl,hxu,hx,predecessor_mod38 hx ha ht hr⟩

#print axioms chain_covers
#print axioms robust_shift
#print axioms stride38_adjacency
#print axioms mod19_cover
#print axioms mod38_cover
#print axioms stage1_parity_shift
#print axioms final_numeric_joins
#print axioms cluster_chain_predecessors
#print axioms predecessor_mod38
#print axioms cluster_chain_predecessors_mod38

end Kourovka1599.Bridge
