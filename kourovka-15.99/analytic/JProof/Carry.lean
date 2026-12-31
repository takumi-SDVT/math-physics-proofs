import JProof.Steps
import JProof.Digits
open Finset
namespace Cert
def base : ℕ := 2^224
theorem basepos : 0 < base := by decide
theorem dig (p k : ℕ) : digit p k = p / base^k % base := by
  rw [digit, Nat.shiftRight_eq_div_pow, base,pow_mul]

variable {ι : Type}
def enc (s : Finset ι) (v d : ι → ℕ) := ∑ i ∈ s, v i * base ^ d i
def coeff (s : Finset ι) (v d : ι → ℕ) (k : ℕ) :=
  ∑ i ∈ s, if d i = k then v i else 0

theorem read_digit (s : Finset ι) (v d : ι → ℕ) (k : ℕ)
    (small : ∑ i ∈ s, v i < base) :
    digit (enc s v d) k = coeff s v d k := by
  let low := fun i => if d i < k then v i * base^d i else 0
  let high := fun i => if k < d i then v i * base^(d i-(k+1)) else 0
  have eq : enc s v d = (∑ i ∈ s, low i) + base^k *
      (coeff s v d k + base * ∑ i ∈ s, high i) := by
    unfold enc coeff
    rw [mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (d i) k with h|h|h
    · simp [low,high,h,h.ne,not_lt.mpr h.le]
    · simp [low,high,h,mul_comm]
    simp only [low,high,h,not_lt.mpr h.le,h.ne',ite_false,ite_true,zero_add]
    calc
      _ = v i * base^(k+1+(d i-(k+1))) := by rw [Nat.add_sub_of_le h]
      _ = _ := by rw [pow_add,pow_succ]; ring
  have lo : ∑ i ∈ s, low i < base^k := by
    cases k with
    | zero => simp [low]
    | succ k =>
      calc
        _ ≤ ∑ i ∈ s, v i * base^k := by
          apply sum_le_sum
          intro i _
          unfold low
          split
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right basepos (by omega))
          exact Nat.zero_le _
        _ = (∑ i ∈ s, v i) * base^k := (sum_mul ..).symm
        _ < base * base^k := Nat.mul_lt_mul_of_pos_right small (pow_pos basepos _)
        _ = _ := (pow_succ' ..).symm
  have co : coeff s v d k < base := lt_of_le_of_lt (sum_le_sum fun i _ => by
    split <;> simp) small
  rw [dig,eq,Nat.add_mul_div_left _ _ (pow_pos basepos _),Nat.div_eq_of_lt lo,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt co]

theorem decode (p n : ℕ) : enc (range n) (digit p) id + base^n * (p/base^n) = p := by
  unfold enc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,id_eq,pow_succ,← Nat.div_div_eq_div_mul,dig]
    calc
      _ = (∑ i ∈ range n, digit p i * base ^ id i) +
        base^n * (p/base^n % base + base * (p/base^n / base)) := by ring
      _ = p := by rw [Nat.mod_add_div]; exact ih

def checkDigits (p : ℕ) : ℕ → ℕ → Bool
  | 0, i => decide (digit p i ≤ 10^10)
  | n+1, i => checkDigits p n i && checkDigits p n (i+2^n)
theorem checked (p n i : ℕ) (ok : checkDigits p n i = true) (j : ℕ)
    (lo : i ≤ j) (hi : j < i+2^n) : digit p j ≤ 10^10 := by
  induction n generalizing i with
  | zero =>
    have eq : j = i := by norm_num at hi; omega
    simpa [eq,checkDigits] using ok
  | succ n ih =>
    rw [checkDigits,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    by_cases h : j < i+2^n
    · exact ih _ ok.1 lo h
    exact ih _ ok.2 (by omega) (by omega)

def Valid (p : ℕ) := p < base^2000 ∧ checkDigits p 11 0 = true
instance (p : ℕ) : Decidable (Valid p) := by unfold Valid; infer_instance
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem va : Valid A := by decide +kernel
theorem vb : Valid B := by decide +kernel
theorem vc : Valid C := by decide +kernel
#print axioms va
#print axioms vb
#print axioms vc
#print axioms read_digit
end Cert
