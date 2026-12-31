import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.Index
open DirichletCharacter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace A18
variable {m d : ℕ} [NeZero d] [NeZero m] (h : m ∣ d)
abbrev Ch (d : ℕ) := DirichletCharacter ℂ d
abbrev H := (ZMod.unitsMap h).ker
abbrev val (r : H h) : ZMod d := r.val.val
variable (f : H h → ℂ)
def coef (χ : Ch d) := (∑ r, f r * conj (χ (val h r))) / (d.totient : ℂ)
theorem cardH : Fintype.card (H h) * m.totient = d.totient := by
  simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using
    Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective h)
theorem inj : Function.Injective (val h) := fun _ _ e => Subtype.ext (Units.ext e)
theorem ortho (r : H h) (a : ZMod d) :
    ∑ χ : Ch d, conj (χ (val h r)) * χ a =
      if val h r = a then (d.totient : ℂ) else 0 := by
  have eq (χ : Ch d) : conj (χ (val h r)) = χ ((val h r)⁻¹) := by
    rw [← Complex.inv_eq_conj (χ.unit_norm_eq_one r.val)]
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ZMod.mul_inv_of_unit _ r.val.isUnit, map_one]
  simp_rw [eq]
  exact sum_char_inv_mul_char_eq ℂ r.val.isUnit a
theorem invert (a : ZMod d) :
    ∑ χ : Ch d, coef h f χ * χ a = ∑ r, if val h r = a then f r else 0 := by
  have hd : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  simp only [coef, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro r _
  rw [← Finset.mul_sum, ortho]
  split <;> simp [hd]
theorem atH (r : H h) : ∑ χ : Ch d, coef h f χ * χ (val h r) = f r := by
  rw [invert]
  simp [(inj h).eq_iff]
theorem parseval (hf : ∀ r, ‖f r‖ = 1) :
    ∑ χ : Ch d, ‖coef h f χ‖^2 = (Fintype.card (H h) : ℝ) / d.totient := by
  apply Complex.ofReal_injective
  push_cast
  have e (z : ℂ) : (↑‖z‖ : ℂ)^2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [e]
  have t (χ : Ch d) : conj (coef h f χ) =
      (∑ r, conj (f r) * χ (val h r)) / (d.totient : ℂ) := by simp [coef]
  simp_rw [t, ← mul_div_assoc, Finset.mul_sum, ← mul_assoc]
  rw [← Finset.sum_div, Finset.sum_comm]
  have s (r : H h) : ∑ χ : Ch d, coef h f χ * conj (f r) * χ (val h r) = 1 := by
    simp_rw [mul_right_comm (coef h f _) (conj (f r))]
    rw [← Finset.sum_mul, atH, ← e, hf]
    simp
  simp [s]
theorem l1 (hf : ∀ r, ‖f r‖ = 1) :
    ∑ χ : Ch d, ‖coef h f χ‖ ≤ √((d.totient : ℝ) / m.totient) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Ch d))
    (fun _ => (1 : ℝ)) (fun χ => ‖coef h f χ‖)
  have c : Fintype.card (Ch d) = d.totient := by
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, c, parseval h f hf] at cs
  apply Real.le_sqrt_of_sq_le
  refine cs.trans_eq ?_
  have hd : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hm : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  rw [mul_div_cancel₀ _ hd, eq_div_iff hm]
  exact_mod_cast cardH h
#print axioms invert
#print axioms parseval
#print axioms l1
end A18
