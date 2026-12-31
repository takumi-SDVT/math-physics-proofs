import JProof.Digits
namespace Cert
def P : Nat := 10^20
def sqDown (p x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => let z := sqDown p x k; z*z/p

def sqStep (x : Nat) := x*x/P
def fast (x : Nat) := sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (x))))))))))))))))))))))

def raw (n d : Nat) :=
  let a := n*n
  let b := d*d
  let y := P - ((P*a + (b*8388608 - 1))/(b*8388608))
  a * fast y / b

def edge (w i j : Nat) := raw (i*40000) (2000*w*(100+j))
def summand (W w i j : Nat) :=
  digit W j * min (edge w i (j+1)) (edge w (i+1) j)
def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tally f k + f k
def testS (W w p i : Nat) : Bool :=
  (digit p i == 0) || decide (digit p i * (P*P*w*1253315) ≤ tally (summand W w i) 300 * 10^8 * 10^8)
def testB (p i : Nat) : Bool :=
  decide (digit p i * (P*1253315) ≤ min (raw (i*4) 2000) (raw ((i+1)*4) 2000) * 10^8 * 4000000)
def batch (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | k+1 => batch f start k && f (start+k)
end Cert
