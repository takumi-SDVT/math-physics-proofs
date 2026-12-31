import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Pure finite polynomial for the R2/R3 one-active-actor-per-kernel
tables. Actual action-class and group-isomorphism joins are separate. -/
namespace Kourovka1599.R23OrbitPolynomial

inductive Mode where | odd | even deriving DecidableEq
inductive Actor where | p | q | t deriving DecidableEq,Repr
structure RowChoice where
  actor : Option Actor
  deg : ℕ
  tags : ℕ
  deriving DecidableEq

def row1 : List RowChoice := [⟨none,1,15⟩,⟨some .p,3,1⟩,⟨some .q,4,1⟩]
def row2 : Mode→List RowChoice
  | .odd => [⟨none,1,5⟩,⟨some .p,2,2⟩,⟨some .t,3,1⟩]
  | .even => [⟨none,1,5⟩,⟨some .q,2,2⟩,⟨some .t,3,1⟩]
def row3 : Mode→List RowChoice
  | .odd => [⟨none,1,5⟩,⟨some .q,2,2⟩,⟨some .t,3,1⟩]
  | .even => [⟨none,1,5⟩,⟨some .p,3,1⟩,⟨some .t,2,2⟩]

abbrev Sector := RowChoice × RowChoice × RowChoice
def sectors (m : Mode) : List Sector :=
  row1.flatMap fun x => (row2 m).flatMap fun y => (row3 m).map fun z => (x,y,z)

def sameActor (x y : RowChoice) : Bool := x.actor.isSome && x.actor==y.actor
def repeatedActor (s : Sector) : Option (Actor × ℕ) :=
  if sameActor s.1 s.2.1 then
    s.1.actor.map fun a => (a,Nat.lcm s.1.deg s.2.1.deg)
  else if sameActor s.1 s.2.2 then
    s.1.actor.map fun a => (a,Nat.lcm s.1.deg s.2.2.deg)
  else if sameActor s.2.1 s.2.2 then
    s.2.1.actor.map fun a => (a,Nat.lcm s.2.1.deg s.2.2.deg)
  else none

def pairCount (s : Sector) : ℕ :=
  (if sameActor s.1 s.2.1 then 1 else 0) +
  (if sameActor s.1 s.2.2 then 1 else 0) +
  (if sameActor s.2.1 s.2.2 then 1 else 0)

def scales : Actor→ℕ | .p => 6 | .q => 4 | .t => 6

structure Linear where
  k : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def add (x y : Linear) : Linear := ⟨x.k+y.k,x.a+y.a,x.b+y.b,x.c+y.c⟩
def zero : Linear := ⟨0,0,0,0⟩
def base (s : Sector) : ℕ := s.1.tags*s.2.1.tags*s.2.2.tags

def weight (s : Sector) : Linear :=
  match repeatedActor s with
  | none => ⟨base s,0,0,0⟩
  | some (.p,d) => ⟨0,base s*(6/d),0,0⟩
  | some (.q,d) => ⟨0,0,base s*(4/d),0⟩
  | some (.t,d) => ⟨0,0,0,base s*(6/d)⟩

def valid (s : Sector) : Bool :=
  decide (pairCount s≤1) &&
    match repeatedActor s with
    | none => true
    | some (a,d) => decide (0<d ∧ d∣scales a)

def collect (xs : List Sector) : Linear := xs.foldr (fun s l => add (weight s) l) zero

def eval (a b c : ℕ) (x : Linear) : ℕ := x.k+x.a*a+x.b*b+x.c*c

theorem counts : ∀ m, (sectors m).length=27 := by intro m; cases m <;> decide +kernel
theorem valid_all : ∀ m, (sectors m).all valid=true := by intro m; cases m <;> decide +kernel
theorem coefficients_odd : collect (sectors .odd)=⟨1039,16,16,34⟩ := by decide +kernel
theorem coefficients_even : collect (sectors .even)=⟨1030,16,16,34⟩ := by decide +kernel
theorem eval_collect (a b c : ℕ) (xs : List Sector) :
    (xs.map (fun s=>eval a b c (weight s))).sum=eval a b c (collect xs) := by
  induction xs with
  | nil => simp [collect,zero,eval]
  | cons x xs ih =>
    change eval a b c (weight x)+(xs.map (fun s=>eval a b c (weight s))).sum = eval a b c (add (weight x) (collect xs))
    rw [ih]
    simp only [eval,add]
    ring
theorem odd_polynomial (a b c : ℕ) :
    ((sectors .odd).map (fun s=>eval a b c (weight s))).sum=1039+16*a+16*b+34*c := by
  rw [eval_collect,coefficients_odd]; rfl
theorem even_polynomial (a b c : ℕ) :
    ((sectors .even).map (fun s=>eval a b c (weight s))).sum=1030+16*a+16*b+34*c := by
  rw [eval_collect,coefficients_even]; rfl
#print axioms counts
#print axioms valid_all
#print axioms odd_polynomial
#print axioms even_polynomial
end Kourovka1599.R23OrbitPolynomial
