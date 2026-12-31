import JProof.Model
open MeasureTheory Set intervalIntegral
noncomputable section
namespace Cert
def ramp (n : ℕ) (x : ℝ) := if 0 < x then x^n else 0

theorem ri (n : ℕ) (a b : ℝ) : IntervalIntegrable (ramp n) volume a b := by
  apply Monotone.intervalIntegrable
  intro x y h
  unfold ramp
  split_ifs with hx hy
  · exact pow_le_pow_left₀ hx.le h _
  · exact (hy (hx.trans_le h)).elim
  · positivity
  exact le_rfl

theorem primitive (n : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, ramp n t) = ramp (n+1) x / (n+1 : ℝ) := by
  rcases le_or_gt x 0 with h|h
  · have e : (∫ t in (0:ℝ)..x, ramp n t) = ∫ _ in (0:ℝ)..x, (0:ℝ) := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_ge h] at ht
      exact ite_eq_right (not_lt.mpr ht.2)
    rw [e]
    simp [ramp,not_lt.mpr h]
  have e : (∫ t in (0:ℝ)..x, ramp n t) = ∫ t in (0:ℝ)..x, t^n := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [uIoc_of_le h.le] at ht
    exact ite_eq_left ht.1
  rw [e, integral_pow]
  simp [ramp,h]

def diff (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | k+1, f, x => diff h k f x - diff h k f (x-h)

theorem di (h : ℝ) (n k : ℕ) (x a b : ℝ) :
    IntervalIntegrable (fun t => diff h k (ramp n) (x-t)) volume a b := by
  induction k generalizing x with
  | zero =>
    simpa [diff] using (ri n (x-a) (x-b)).comp_sub_left x
  | succ k ih =>
    simp only [diff, show ∀ t : ℝ, x-t-h=x-h-t by intro; ring]
    exact (ih x).sub (ih (x-h))

theorem integrate_diff (h : ℝ) (n k : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..h, diff h k (ramp n) (x-t)) =
      diff h (k+1) (ramp (n+1)) x / (n+1 : ℝ) := by
  induction k generalizing x with
  | zero =>
    simp only [diff]
    rw [integral_comp_sub_left, sub_zero, sub_div]
    have e := integral_add_adjacent_intervals (ri n 0 (x-h)) (ri n (x-h) x)
    rw [primitive, primitive] at e
    linarith
  | succ k ih =>
    change (∫ t in (0:ℝ)..h, diff h k (ramp n) (x-t) - diff h k (ramp n) (x-t-h)) = _
    simp only [ show ∀ t : ℝ, x-t-h=x-h-t by intro; ring]
    rw [integral_sub (di h n k x _ _) (di h n k (x-h) _ _), ih, ih, ← sub_div]
    rfl

def K (h : ℝ) (n : ℕ) (x : ℝ) := diff h (n+1) (ramp n) x / n.factorial

theorem Kbase (h x : ℝ) (hp : 0 < h) :
    K h 0 x = (Ioc 0 h).indicator (fun _ => (1:ℝ)) x := by
  unfold K
  simp [diff,ramp,indicator,mem_Ioc]
  split_ifs <;> first | norm_num; done | exfalso; grind

theorem Ki (h : ℝ) (n : ℕ) (x a b : ℝ) :
    IntervalIntegrable (fun t => K h n (x-t)) volume a b :=
  (di h n (n+1) x a b).div_const _

theorem Knext (h : ℝ) (n : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..h, K h n (x-t)) = K h (n+1) x := by
  unfold K
  rw [intervalIntegral.integral_div, integrate_diff, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  rw [div_div]

def weight (N i : ℕ) : ℝ :=
  (if N = i+1 then 1 else 0) + (if N = i+2 then 11 else 0) +
  (if N = i+3 then 11 else 0) + (if N = i+4 then 1 else 0)
set_option maxHeartbeats 1200000 in
theorem grid (N i : ℕ) (h : ℝ) (hp : 0 < h) :
    K h 4 ((N:ℝ)*h-i*h) = weight N i * h^4 / 24 := by
  have cut (x : ℝ) (hx : x ≤ 0) : ramp 4 x = 0 := ite_eq_right (not_lt.mpr hx)
  have full (x : ℝ) (hx : 0 ≤ x) : ramp 4 x = x^4 := by
    rcases hx.eq_or_lt with e|e
    · simp [← e,ramp]
    exact ite_eq_left e
  norm_num [K,diff,Nat.factorial]
  rcases show N ≤ i ∨ N=i+1 ∨ N=i+2 ∨ N=i+3 ∨ N=i+4 ∨ i+5 ≤ N by omega with
    h0|h1|h2|h3|h4|h5
  · have le := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h0) hp.le
    simp [weight,show N ≠ i+1 by omega, show N ≠ i+2 by omega,
      show N ≠ i+3 by omega, show N ≠ i+4 by omega, cut _ (by linarith : (N:ℝ)*h-i*h ≤ 0)]
    repeat rw [cut _ (by linarith)]
    ring
  all_goals try
    subst N
    simp [weight]
    repeat first | rw [cut _ (by linarith)] | rw [full _ (by linarith)]
    ring
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h5) hp.le
  push_cast at le
  simp [weight,show N ≠ i+1 by omega, show N ≠ i+2 by omega,
    show N ≠ i+3 by omega, show N ≠ i+4 by omega]
  repeat rw [full _ (by linarith)]
  ring
#print axioms grid
#print axioms Knext
end Cert
