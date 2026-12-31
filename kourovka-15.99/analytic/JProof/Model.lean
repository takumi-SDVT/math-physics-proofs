import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Real
noncomputable section
namespace Cert
def b (x : ℝ) := if 0 < x then x^2 * exp (-(x^2)/2) else 0
def box : ℝ → ℝ := (Icc (1/2 : ℝ) 1).indicator (fun _ => 2)
def mellin (f g : ℝ → ℝ) (x : ℝ) := ∫ u in Ioi (0:ℝ), f (x/u) * g u / u
def eta2 := mellin box box
def s := mellin b eta2
def L := √(π/2)
def density (f : ℝ → ℝ) (w x : ℝ) := f (x/w) / (w*L)
def conv (f g : ℝ → ℝ) (x : ℝ) := ∫ t, f t * g (x-t)
def five (a b c d e : ℝ → ℝ) := conv a (conv b (conv c (conv d e))) 1
def J := five (density s (12/100)) (density s (7/100)) (density b (25/100))
  (density b (25/100)) (density s (7/100))
theorem Lpos : 0 < L := by unfold L; positivity
theorem Lupper : L < 1253315/1000000 := by
  unfold L
  apply (Real.sqrt_lt (by positivity) (by norm_num)).2
  linarith [Real.pi_lt_d6]
theorem beq {x : ℝ} (hx : 0 ≤ x) : b x = x^2 * exp (-(x^2)/2) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,b]
  simp [b,h]
theorem bpos (x : ℝ) : 0 ≤ b x := by unfold b; split <;> positivity
theorem bcompare {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 ≤ (2-x^2)*(x^2-y^2)) : b y ≤ b x := by
  rw [beq hx, beq hy, show -(x^2)/2 = (y^2-x^2)/2 + -(y^2)/2 by ring,
    exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact le_trans (by nlinarith : y^2 ≤ x^2*((y^2-x^2)/2+1))
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (sq_nonneg x))
theorem endpoints {l x r : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hxr : x ≤ r) :
    min (b l) (b r) ≤ b x := by
  have hx := hl.trans hlx
  rcases le_total (x^2) 2 with h|h
  · exact min_le_of_left_le (bcompare hx hl (mul_nonneg (by linarith) (by nlinarith)))
  exact min_le_of_right_le (bcompare hx (hx.trans hxr)
    (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)))
#print axioms endpoints
#print axioms Lupper
end Cert
