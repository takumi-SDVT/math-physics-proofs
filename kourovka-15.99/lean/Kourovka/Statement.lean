import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Prime.Defs

/-!
Compiled preparatory statement, not the proof of Kourovka 15.99.
Group tables are explicitly data on Fin n, so the ambient multiplication on
Fin n cannot accidentally enter the isomorphism relation.
-/

namespace Kourovka1599

abbrev TableData (n : ℕ) :=
  (Fin n → Fin n → Fin n) × (Fin n × (Fin n → Fin n))

def valid {n : ℕ} (t : TableData n) : Prop :=
  (∀ a b c, t.1 (t.1 a b) c = t.1 a (t.1 b c)) ∧
  (∀ a, t.1 t.2.1 a = a) ∧
  (∀ a, t.1 (t.2.2 a) a = t.2.1)

abbrev GroupTable (n : ℕ) := {t : TableData n // valid t}

def GroupTable.mul {n : ℕ} (T : GroupTable n) := T.val.1
def GroupTable.one {n : ℕ} (T : GroupTable n) := T.val.2.1
def GroupTable.inv {n : ℕ} (T : GroupTable n) := T.val.2.2

-- Construct an actual group from exactly the multiplication, inverse, and identity of T.
-- Never register this as a global instance on Fin n.
def GroupTable.toGroup {n : ℕ} (T : GroupTable n) : Group (Fin n) :=
  @Group.ofLeftAxioms (Fin n) ⟨T.mul⟩ ⟨T.inv⟩ ⟨T.one⟩
    T.property.1 T.property.2.1 T.property.2.2

def GroupTable.IsIso {n : ℕ} (S T : GroupTable n) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ a b, e (S.mul a b) = T.mul (e a) (e b)

theorem GroupTable.IsIso.refl {n : ℕ} (T : GroupTable n) : T.IsIso T :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem GroupTable.IsIso.symm {n : ℕ} {S T : GroupTable n} (h : S.IsIso T) :
    T.IsIso S := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, ?_⟩
  intro a b
  apply e.injective
  simpa only [Equiv.apply_symm_apply] using (he (e.symm a) (e.symm b)).symm

theorem GroupTable.IsIso.trans {n : ℕ} {S T U : GroupTable n}
    (h : S.IsIso T) (k : T.IsIso U) : S.IsIso U := by
  rcases h with ⟨e, he⟩
  rcases k with ⟨f, hf⟩
  refine ⟨e.trans f, ?_⟩
  intro a b
  change f (e (S.mul a b)) = U.mul (f (e a)) (f (e b))
  rw [he, hf]

def tableSetoid (n : ℕ) : Setoid (GroupTable n) where
  r := GroupTable.IsIso
  iseqv := ⟨GroupTable.IsIso.refl, GroupTable.IsIso.symm, GroupTable.IsIso.trans⟩

abbrev GroupClasses (n : ℕ) := Quotient (tableSetoid n)

-- A finite quotient, not Nat.card of an unspecified potentially infinite type.
example (n : ℕ) : Finite (GroupClasses n) := by
  infer_instance

noncomputable def gnu (n : ℕ) : ℕ := Nat.card (GroupClasses n)

-- These are statements, not axioms or claimed proved results.
def OriginalStatement : Prop := ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ gnu n = k

def OddOrderStatement : Prop := ∀ k : ℕ, 0 < k →
  ∃ n : ℕ, 0 < n ∧ Odd n ∧ gnu n = k

theorem oddOrder_implies_original (h : OddOrderStatement) : OriginalStatement := by
  intro k hk
  obtain ⟨n, hn, _, hcard⟩ := h k hk
  exact ⟨n, hn, hcard⟩

-- These interfaces make the final finite-to-infinite logical join explicit.
def FiniteCoverage (lo hi : ℕ) : Prop := ∀ k : ℕ, lo ≤ k → k ≤ hi →
  ∃ n : ℕ, 0 < n ∧ Odd n ∧ gnu n = k

def TailCoverage (lo : ℕ) : Prop := ∀ k : ℕ, lo ≤ k →
  ∃ n : ℕ, 0 < n ∧ Odd n ∧ gnu n = k

theorem join_coverage (hL : FiniteCoverage 1 113341017633)
    (hB : FiniteCoverage 113341017634 (2 * 10^24 - 1))
    (hT : TailCoverage (2 * 10^24)) : OddOrderStatement := by
  intro k hk
  by_cases h₁ : k ≤ 113341017633
  · exact hL k (by omega) h₁
  by_cases h₂ : k < 2 * 10^24
  · apply hB k <;> omega
  · exact hT k (by omega)

end Kourovka1599

namespace Kourovka1599

-- Transport an arbitrary labelled finite group to Fin n using its chosen equivalence.
def GroupTable.ofGroup {n : ℕ} {G : Type*} [Group G] (e : G ≃ Fin n) : GroupTable n :=
  ⟨(fun a b => e (e.symm a * e.symm b), (e 1, fun a => e ((e.symm a)⁻¹))), by
    unfold valid
    refine ⟨?_, ?_, ?_⟩
    · intro a b c
      simp only [Equiv.symm_apply_apply, mul_assoc]
    · intro a
      simp only [Equiv.symm_apply_apply, one_mul, Equiv.apply_symm_apply]
    · intro a
      simp only [Equiv.symm_apply_apply, inv_mul_cancel]⟩

-- The interfaces below express the actual F5 lemma, not an axiom.
def actorOK (p q : ℕ) : Prop := p ≠ q ∧ ¬ (p ∣ q - 1) ∧ ¬ (q ∣ p - 1)

def primeOK (p : ℕ) : Prop := Nat.Prime p ∧ 19 < p

def F5Inputs (a₁ a₂ a₃ a₄ a₅ : ℕ) : Prop :=
  let p₁ := 4*a₁+1
  let p₂ := 6*a₂+1
  let p₃ := 12*a₃+1
  let p₄ := 12*a₄+1
  let p₅ := 4*a₅+1
  primeOK p₁ ∧ primeOK p₂ ∧ primeOK p₃ ∧ primeOK p₄ ∧ primeOK p₅ ∧
  actorOK p₁ p₂ ∧ actorOK p₁ p₃ ∧ actorOK p₁ p₄ ∧ actorOK p₁ p₅ ∧
  actorOK p₂ p₃ ∧ actorOK p₂ p₄ ∧ actorOK p₂ p₅ ∧
  actorOK p₃ p₄ ∧ actorOK p₃ p₅ ∧ actorOK p₄ p₅

def F5Value (a₁ a₂ a₃ a₄ a₅ : ℕ) : ℕ :=
  9410 + 323*a₁ + 76*a₂ + 38*a₃ + 136*a₄ + 68*a₅

def F5Statement : Prop :=
  ∀ a₁ a₂ a₃ a₄ a₅ : ℕ, F5Inputs a₁ a₂ a₃ a₄ a₅ →
  ∃ n : ℕ, 0 < n ∧ Odd n ∧ gnu n = F5Value a₁ a₂ a₃ a₄ a₅

def AnalyticStatement : Prop :=
  ∀ k : ℕ, 2*10^24 ≤ k →
  ∃ a₁ a₂ a₃ a₄ a₅ : ℕ, F5Inputs a₁ a₂ a₃ a₄ a₅ ∧
    969*(4*a₁+1) + 152*(6*a₂+1) + 38*(12*a₃+1) +
    136*(12*a₄+1) + 204*(4*a₅+1) = 12*(k-9410)+1499

theorem tail_from_F5 (hF : F5Statement) (hA : AnalyticStatement) :
    TailCoverage (2*10^24) := by
  intro k hk
  obtain ⟨a₁,a₂,a₃,a₄,a₅,hp,hs⟩ := hA k hk
  obtain ⟨n,hn,hodd,he⟩ := hF a₁ a₂ a₃ a₄ a₅ hp
  refine ⟨n,hn,hodd,he.trans ?_⟩
  unfold F5Value
  omega

-- Conditional composition only. The four mathematical premises must each be proved.
theorem whole_argument_interface
    (hL : FiniteCoverage 1 113341017633)
    (hB : FiniteCoverage 113341017634 (2*10^24 - 1))
    (hF : F5Statement) (hA : AnalyticStatement) : OriginalStatement :=
  oddOrder_implies_original (join_coverage hL hB (tail_from_F5 hF hA))

end Kourovka1599
