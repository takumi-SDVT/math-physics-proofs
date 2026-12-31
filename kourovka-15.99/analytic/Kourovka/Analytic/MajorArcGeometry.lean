import Kourovka.Analytic.MajorDenominators
import Kourovka.Analytic.ReducedDenominator
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace Kourovka.Analytic
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
open MajorDenominators ReducedDenominator

/-- Reduced fractions are distinct even modulo integer translation. -/
theorem reduced_fraction_ne {A Q B R : ℕ}
    (hA : A ∈ reducedNumerators Q) (hB : B ∈ reducedNumerators R)
    (hneq : (A,Q) ≠ (B,R)) (z : ℤ) :
    (A : ℝ)/Q - (B : ℝ)/R - z ≠ 0 := by
  obtain ⟨ha,hac⟩ := mem_reducedNumerators.mp hA
  obtain ⟨hb,hbc⟩ := mem_reducedNumerators.mp hB
  have hq : 0 < Q := by omega
  have hr : 0 < R := by omega
  have hqr : (0:ℝ)<Q := by exact_mod_cast hq
  have hrr : (0:ℝ)<R := by exact_mod_cast hr
  have a0 : (0:ℝ) ≤ A/Q := by positivity
  have b0 : (0:ℝ) ≤ B/R := by positivity
  have a1 : (A:ℝ)/Q < 1 := (div_lt_one hqr).mpr (by exact_mod_cast ha)
  have b1 : (B:ℝ)/R < 1 := (div_lt_one hrr).mpr (by exact_mod_cast hb)
  intro h
  have hz1 : (z:ℝ)<1 := by linarith
  have hz2 : (-1:ℝ)<z := by linarith
  have hz1' : z < 1 := by exact_mod_cast hz1
  have hz2' : -1 < z := by exact_mod_cast hz2
  have hz : z = 0 := by omega
  rw [hz,Int.cast_zero,sub_zero,sub_eq_zero] at h
  have hcross : A*R = B*Q := by exact_mod_cast (div_eq_div_iff hqr.ne' hrr.ne').mp h
  have hQR : Q ∣ R := hac.symm.dvd_of_dvd_mul_left (by rw [hcross]; exact dvd_mul_left Q B)
  have hRQ : R ∣ Q := hbc.symm.dvd_of_dvd_mul_left (by rw [← hcross]; exact dvd_mul_left R A)
  have heq : Q=R := Nat.dvd_antisymm hQR hRQ
  subst R
  have hab : A=B := Nat.eq_of_mul_eq_mul_right hq hcross
  exact hneq (by rw [hab])

/-- The determinant spacing holds for every integer translate. -/
theorem major_fraction_spacing {A Q B R : ℕ}
    (hQ : Q ∈ denoms) (hR : R ∈ denoms)
    (hA : A ∈ reducedNumerators Q) (hB : B ∈ reducedNumerators R)
    (hneq : (A,Q) ≠ (B,R)) (z : ℤ) :
    (1:ℝ)/(348840^2) ≤ |(A:ℝ)/Q - (B:ℝ)/R - z| := by
  have hq := (mem_denoms.mp hQ).1
  have hr := (mem_denoms.mp hR).1
  have hqr : (0:ℝ)<Q := by exact_mod_cast hq
  have hrr : (0:ℝ)<R := by exact_mod_cast hr
  let det : ℤ := (A:ℤ)*R - (B:ℤ)*Q - z*Q*R
  have hd : (det:ℝ) = (Q:ℝ)*R*((A:ℝ)/Q - (B:ℝ)/R - z) := by
    unfold det
    push_cast
    field_simp
  have hdet : det ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hd
    exact reduced_fraction_ne hA hB hneq z
      ((mul_eq_zero.mp hd.symm).resolve_left (mul_ne_zero hqr.ne' hrr.ne'))
  have hi : (1:ℤ) ≤ |det| := Int.one_le_abs hdet
  have hreal : (1:ℝ) ≤ |(det:ℝ)| := by exact_mod_cast hi
  rw [hd,abs_mul,abs_of_pos (mul_pos hqr hrr)] at hreal
  have hprod : (Q:ℝ)*R ≤ 348840^2 := by
    have h1 : (Q:ℝ) ≤ 348840 := by exact_mod_cast denoms_bound hQ
    have h2 : (R:ℝ) ≤ 348840 := by exact_mod_cast denoms_bound hR
    simpa [pow_two] using mul_le_mul h1 h2 hrr.le (by norm_num : (0:ℝ)≤348840)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<348840^2)).mpr
  rw [mul_comm]
  exact hreal.trans (mul_le_mul_of_nonneg_right hprod (abs_nonneg _))

/-- Radius 30/N arcs cannot intersect, even across the wrap at 0. -/
theorem major_arcs_disjoint {A Q B R : ℕ}
    (hQ : Q ∈ denoms) (hR : R ∈ denoms)
    (hA : A ∈ reducedNumerators Q) (hB : B ∈ reducedNumerators R)
    (hneq : (A,Q) ≠ (B,R)) {N x : ℝ} (hN : 10^14 ≤ N) (z : ℤ) :
    ¬ (|x-(A:ℝ)/Q|≤30/N ∧ |x-(B:ℝ)/R-z|≤30/N) := by
  rintro ⟨ha,hb⟩
  have hdiff : (A:ℝ)/Q - (B:ℝ)/R - z = (x-(B:ℝ)/R-z) - (x-(A:ℝ)/Q) := by ring
  have h := (major_fraction_spacing hQ hR hA hB hneq z).trans
    (show |(A:ℝ)/Q - (B:ℝ)/R - z| ≤ 60/N by
      rw [hdiff]
      exact (abs_sub _ _).trans (calc _ ≤ 30/N + 30/N := add_le_add hb ha
        _ = _ := by ring))
  have hp : (0:ℝ)<N := by linarith
  have small : (60:ℝ)/N < 1/348840^2 :=
    (div_lt_iff₀ hp).mpr (by nlinarith)
  exact (not_lt_of_ge h) small

#print axioms reduced_fraction_ne
#print axioms major_fraction_spacing
#print axioms major_arcs_disjoint
end Kourovka.Analytic
