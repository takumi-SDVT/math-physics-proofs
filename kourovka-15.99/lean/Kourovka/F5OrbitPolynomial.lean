import Init

/-!
W1599-17 A2. Finite combinatorial algebra only.
The degree table and the orbit weight rules are input data. There is no
identification with the number of isomorphism classes of actual groups.
Actor indices 0,...,5 stand for p1,...,p5,u. Degree 5 means "above 4".
-/
namespace F5OrbitPolynomial

abbrev Support := List Nat

def actors := [0,1,2,3,4,5]
def row1 := [2,3,3,4,4,5]
def row2 := [5,3,4,5,5,5]
def row3 := [5,5,5,3,4,3]
-- Coefficients of a_i in p_i - 1. The auxiliary actor cannot be shared.
def scales := [4,6,12,12,4,0]

def subsets : Support → List Support
  | [] => [[]]
  | i :: is =>
    let rest := subsets is
    rest ++ rest.map (i :: ·)

def supports (row : List Nat) : List Support :=
  (subsets actors).filter fun s =>
    s.all (fun i => row[i]?.getD 5 ≤ 4) &&
    decide (s.foldl (fun d i => Nat.lcm d (row[i]?.getD 5)) 1 ≤ 4)

structure Sector where
  x : Support
  y : Support
  z : Support

def sectors : List Sector :=
  (supports row1).flatMap fun x =>
    (supports row2).flatMap fun y =>
      (supports row3).map fun z => ⟨x,y,z⟩

def shared (s : Sector) : Support :=
  actors.filter fun i =>
    (s.x.contains i && (s.y.contains i || s.z.contains i)) ||
    (s.y.contains i && s.z.contains i)

def periodAt (r : List Nat) (t : Support) (i : Nat) :=
  if t.contains i then r[i]?.getD 5 else 1

def period (s : Sector) (i : Nat) :=
  Nat.lcm (Nat.lcm (periodAt row1 s.x i) (periodAt row2 s.y i))
    (periodAt row3 s.z i)

def valid (s : Sector) : Bool :=
  match shared s with
  | [] => true
  | [i] => s.x != [0] && decide (1 ≤ i ∧ i ≤ 4) &&
      decide (0 < period s i) && (scales[i]?.getD 0) % period s i == 0
  | _ => false

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem support_counts :
    ((supports row1).length, (supports row2).length, (supports row3).length,
      sectors.length) = (11,3,5,165) := by decide +kernel

theorem sharing_checks : sectors.all valid = true := by decide +kernel

-- Constant coefficient followed by the five linear coefficients.
structure Linear where
  k : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat
  deriving DecidableEq

def add (a b : Linear) : Linear :=
  ⟨a.k+b.k, a.b1+b.b1, a.b2+b.b2, a.b3+b.b3, a.b4+b.b4, a.b5+b.b5⟩

def base (t : Support) : Nat := if t.isEmpty then 15 else 1

def weight (s : Sector) : Linear :=
  let w := base s.x * base s.y * base s.z
  if s.x == [0] then ⟨6*w,w,0,0,0,0⟩
  else match shared s with
    | [] => ⟨w,0,0,0,0,0⟩
    | [i] =>
      let v := w * (scales[i]?.getD 0 / period s i)
      ⟨0,0,if i == 1 then v else 0, if i == 2 then v else 0,
        if i == 3 then v else 0, if i == 4 then v else 0⟩
    | _ => ⟨0,0,0,0,0,0⟩ -- unreachable by sharing_checks

def collect : List Sector → Linear
  | [] => ⟨0,0,0,0,0,0⟩
  | s :: ss => add (weight s) (collect ss)

theorem coefficients :
    collect sectors = ⟨9410,323,76,38,136,68⟩ := by decide +kernel

def evaluate (a1 a2 a3 a4 a5 : Nat) (b : Linear) :=
  b.k + b.b1*a1 + b.b2*a2 + b.b3*a3 + b.b4*a4 + b.b5*a5

theorem sum_eq_evaluate (a1 a2 a3 a4 a5 : Nat) (ss : List Sector) :
    (ss.map (fun s => evaluate a1 a2 a3 a4 a5 (weight s))).sum =
      evaluate a1 a2 a3 a4 a5 (collect ss) := by
  induction ss with
  | nil => simp [collect, evaluate]
  | cons s ss ih =>
    rw [List.map_cons, List.sum_cons, ih, collect]
    simp only [evaluate, add, Nat.add_mul]
    ac_rfl

theorem orbit_polynomial (a1 a2 a3 a4 a5 : Nat) :
    (sectors.map (fun s => evaluate a1 a2 a3 a4 a5 (weight s))).sum =
      9410 + 323*a1 + 76*a2 + 38*a3 + 136*a4 + 68*a5 := by
  rw [sum_eq_evaluate, coefficients]
  rfl

end F5OrbitPolynomial
