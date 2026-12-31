import JProof.Model
import JProof.Numeric
open Real
namespace Cert
theorem floor_le (a d : ℕ) (hd : 0 < d) : ((a/d : ℕ) : ℝ) ≤ (a:ℝ)/d := by
  rw [le_div_iff₀ (by positivity : (0:ℝ)<d)]
  exact_mod_cast Nat.div_mul_le_self a d

theorem sq_le (p x : ℕ) (hp : 0 < p) (k : ℕ) (r : ℝ)
    (h : (x:ℝ)/p ≤ exp (r/2^k)) : (sqDown p x k : ℝ)/p ≤ exp r := by
  induction k generalizing r with
  | zero => simpa [sqDown] using h
  | succ k ih =>
    have z := ih (r/2) (by rwa [div_div, ← pow_succ'])
    rw [sqDown]
    calc
      _ ≤ ((↑(sqDown p x k * sqDown p x k) : ℝ)/p)/p :=
        div_le_div_of_nonneg_right (floor_le _ _ hp) (by positivity)
      _ = ((sqDown p x k : ℝ)/p)^2 := by push_cast; ring
      _ ≤ (exp (r/2))^2 := pow_le_pow_left₀ (by positivity) z _
      _ = exp r := by rw [sq,← exp_add]; ring_nf

theorem sq_bound (p x : ℕ) (hp : 0 < p) (k : ℕ) (r : ℝ)
    (h : (x:ℝ)/p ≤ 1+r/2^k) : (sqDown p x k : ℝ)/p ≤ exp r :=
  sq_le p x hp k r (h.trans (by rw [add_comm]; exact add_one_le_exp _))

theorem ceil_ge (a d : ℕ) (hd : 0 < d) :
    (a:ℝ)/d ≤ (( (a+(d-1))/d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by positivity : (0:ℝ)<d)]
  have h := Nat.mod_lt (a+(d-1)) hd
  have e := Nat.mod_add_div (a+(d-1)) d
  rw [Nat.mul_comm d] at e
  exact_mod_cast (show a ≤ (a+(d-1))/d*d by omega)

theorem fast_eq (n : ℕ) : fast n = sqDown P n 22 := by rfl
theorem Ppos : 0 < P := by decide
theorem raw_le (n d : ℕ) (hd : 0 < d) :
    (raw n d : ℝ)/P ≤ b ((n:ℝ)/d) := by
  let q := d*d*8388608
  let y := P - (P*(n*n) + (q-1))/q
  have hp := Ppos
  have hx : (y:ℝ)/P ≤ exp (-((n:ℝ)/d)^2/2/2^22) := by
    by_cases h : (P*(n*n) + (q-1))/q ≤ P
    · apply le_trans _ (add_one_le_exp _)
      unfold y
      rw [Nat.cast_sub h]
      have hq : 0 < q := by unfold q; positivity
      have e := ceil_ge (P*(n*n)) q hq
      calc
        _ ≤ ((P:ℝ)-↑(P*(n*n))/(q:ℝ))/P :=
          div_le_div_of_nonneg_right (sub_le_sub_left e _) (by positivity)
        _ = _ := by unfold q; push_cast; field_simp; ring
    have hy : y = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    rw [hy,Nat.cast_zero,zero_div]
    exact (exp_pos _).le
  have h := sq_le P y hp 22 (-((n:ℝ)/d)^2/2) hx
  rw [beq (by positivity)]
  change (↑(n*n*fast y/(d*d) : ℕ) : ℝ)/P ≤ _
  rw [fast_eq]
  calc
    _ ≤ ((↑(n*n*sqDown P y 22) : ℝ)/↑(d*d))/P :=
      div_le_div_of_nonneg_right (floor_le _ _ (by positivity)) (by positivity)
    _ = ((n:ℝ)/d)^2 * ((sqDown P y 22 : ℝ)/P) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
#print axioms raw_le
end Cert
