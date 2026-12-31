import JProof.LogData
noncomputable section
namespace Cert
def T : Nat := 10^28
def D : Nat := 10^70
def scale := T*2^100
def numer (j : Nat) := if j ≤ 100 then 100+j else 400
def denom (j : Nat) := if j ≤ 100 then 100 else 100+j
def minus (l : Nat) := D - (D*l + (scale-1))/scale
def plus (u : Nat) := D + D*u/scale
def logTest (j : Nat) : Bool :=
  decide (D * digit LL j ≤ D * scale ∧
    D * denom j ≤ sqDown D (minus (digit LL j)) 100 * numer j ∧
    D * numer j ≤ sqDown D (plus (digit UU j)) 100 * denom j)
def fl (j : Nat) := if j ≤ 100 then 2 * digit LL j ^ 2
  else 4 * digit LL 100 ^ 2 - 2 * digit UU j ^ 2
def fh (j : Nat) := if j ≤ 100 then 2 * digit UU j ^ 2
  else 4 * digit UU 100 ^ 2 - 2 * digit LL j ^ 2
def weightTest (j : Nat) : Bool :=
  decide (digit W j * T^2 + P * fh j ≤ P * fl (j+1))
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
theorem logsOK : batch logTest 0 301 = true := by decide +kernel
theorem weightsOK : batch weightTest 0 300 = true := by decide +kernel
#print axioms logsOK
#print axioms weightsOK
end Cert
