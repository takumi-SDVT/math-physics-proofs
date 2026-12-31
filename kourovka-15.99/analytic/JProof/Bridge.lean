import JProof.Carry
open Finset
noncomputable section
namespace Cert
set_option maxRecDepth 5000
def S : ℝ := 10^8
def H : ℝ := 1/2000
def tab (p : ℕ) : Table ℕ := ⟨range 2000,id,fun i => digit p i / S⟩
def step (p : ℕ) := waves (tab p) H 0
section
variable (A B C : ℕ)
def Z := fiveTable (tab A) (tab B) (tab C) (tab C) (tab B)
abbrev Idx := ℕ × ℕ × ℕ × ℕ × ℕ
def V (t : Idx) := digit A t.1 * (digit B t.2.1 *
  (digit C t.2.2.1 * (digit C t.2.2.2.1 * digit B t.2.2.2.2)))
theorem zv (t : Idx) : (Z A B C).val t = (V A B C) t / S^5 := by
  simp only [Z,fiveTable,join,tab,V,Nat.cast_mul]
  ring
theorem short (p n : ℕ) (h : p < base^n) : enc (range n) (digit p) id = p := by
  have e := decode p n
  rw [Nat.div_eq_of_lt h,mul_zero,add_zero] at e
  exact e

theorem pack_eq {p : ℕ} (hp : Valid p) :
    ∑ i ∈ range 2000, digit p i * base^i = p := by
  exact short p 2000 hp.1

variable (va : Valid A) (vb : Valid B) (vc : Valid C)
include va vb vc
theorem prod_eq : enc (Z A B C).ids (V A B C) (Z A B C).off = (A * B^2 * C^2) := by
  simp only [enc,Z,fiveTable,join,tab,V,id_eq,sum_product,pow_add]
  conv_rhs =>
    rw [show A * B^2 * C^2 = A * (B * (C * (C * B))) by ring,
        ← pack_eq va, ← pack_eq vb, ← pack_eq vc]
  simp only [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [mul_sum,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro m _
  ring
set_option linter.constructorNameAsVariable false in
theorem small : ∑ i ∈ (Z A B C).ids, (V A B C) i < base := by
  calc
    _ ≤ ∑ _ ∈ (Z A B C).ids, (10^10:ℕ)^5 := by
      apply sum_le_sum
      rintro ⟨i,j,k,l,m⟩ h
      simp only [Z,fiveTable,join,tab,mem_product,mem_range] at h
      have cap {p : ℕ} (ok : Valid p) (x : ℕ) (hx : x < 2000) :=
        checked p 11 0 ok.2 x (by omega) (by norm_num; omega)
      change _ ≤ (10^10)*(10^10*(10^10*(10^10*10^10)))
      exact Nat.mul_le_mul (cap va i h.1) (Nat.mul_le_mul (cap vb j h.2.1)
        (Nat.mul_le_mul (cap vc k h.2.2.1) (Nat.mul_le_mul (cap vc l h.2.2.2.1)
        (cap vb m h.2.2.2.2))))
    _ < _ := by simp only [sum_const,smul_eq_mul,Z,fiveTable,join,tab,card_product,card_range]; decide
theorem rd (k : ℕ) : digit (A * B^2 * C^2) k = coeff (Z A B C).ids (V A B C) (Z A B C).off k := by
  rw [← prod_eq A B C va vb vc, read_digit _ _ _ _ (small A B C va vb vc)]
theorem total_eq : total (Z A B C) 2000 = score (A * B^2 * C^2) / S^5 := by
  unfold total score
  simp only [rd A B C va vb vc,coeff,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_ofNat,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  rw [zv A B C,weight]
  simp only [show 2000 = (Z A B C).off i + 1 ↔ (Z A B C).off i = 1999 by omega,
    show 2000 = (Z A B C).off i + 2 ↔ (Z A B C).off i = 1998 by omega,
    show 2000 = (Z A B C).off i + 3 ↔ (Z A B C).off i = 1997 by omega,
    show 2000 = (Z A B C).off i + 4 ↔ (Z A B C).off i = 1996 by omega]
  split_ifs <;> ring

end
theorem steps_pass : (1.54:ℝ) < five (step A) (step B) (step C) (step C) (step B) := by
  unfold step
  rw [step_identity _ _ _ _ _ 2000 H (by unfold H; norm_num) (by unfold H; norm_num)]
  change _ < total (Z A B C) 2000 * H^4 / 24
  rw [total_eq A B C va vb vc]
  change _ < (score product : ℝ) / S^5 * H^4 / 24
  have q : (77:ℝ)*(24*2000^4*(10^8)^5) < 50 * score product := by exact_mod_cast score_pass
  unfold S H
  linarith
#print axioms steps_pass
end Cert
