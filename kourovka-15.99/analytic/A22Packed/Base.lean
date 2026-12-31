import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
namespace A22
open Finset
abbrev I := Fin 5
abbrev T := I → ℕ
abbrev Weights := I → ℕ → ℝ
def weightedBox (M : ℕ) : Finset T :=
  Fintype.piFinset (fun _ : Fin 5 => Finset.range (M+1))
def weightedValue (c n : T) : ℕ := ∑ i,c i*n i
def c : T := ![969,152,38,136,204]
def m : T := ![4,6,12,12,4]
def fix (i j : I) : I :=
  if i ≠ 2 ∧ j ≠ 2 then 2 else if i ≠ 3 ∧ j ≠ 3 then 3 else 0
theorem unused : ∀ i j, fix i j ≠ i ∧ fix i j ≠ j := by decide
def primeOK (p : ℕ) : Prop := Nat.Prime p ∧ 19 < p
def actorOK (p q : ℕ) : Prop := p ≠ q ∧ ¬ (p ∣ q - 1) ∧ ¬ (q ∣ p - 1)
def good (i : I) (a : ℕ) := primeOK a ∧ a % m i = 1
def r12Good (n : T) : Prop :=
  (∀ i, good i (n i)) ∧ (∀ i j, i≠j → actorOK (n i) (n j))
open scoped Classical
def r12BadCount (N : ℕ) (W : Weights) :=
  ∑ n ∈ weightedBox N,
    if weightedValue c n=N ∧ ¬r12Good n then ∏ i,W i (n i) else 0
end A22
