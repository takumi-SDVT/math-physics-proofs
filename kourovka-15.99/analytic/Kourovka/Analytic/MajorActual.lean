import Kourovka.Analytic.MajorCoeffJoin
import Kourovka.Analytic.FourierSJoin
import A18Final

noncomputable section
namespace Kourovka.Analytic.MajorActual
open MeasureTheory FourierTransform ReducedDenominator

/-- Normalize the actual A18 Gaussian estimate by the actual L1 mass and scale. -/
theorem rationalB_normalized {m c A Q : ℕ} (hm : 0<m) (hQ : 0<Q)
    (major : A17.R12Major) {X δ T : ℝ}
    (hx : 1≤X) (ht : max (10*Real.pi*|δ|) 50≤T) :
    letI : NeZero m := ⟨hm.ne'⟩
    letI := A18.dpos m c Q hQ
    let h : m ∣ A18.D m c Q := Nat.dvd_lcm_left _ _
    let β := (c:ℝ)*A/Q
    ‖A18.S m A17.b X (β+δ/X)/(L1*X:ℝ) -
      localCoeff m c A Q * A18.hat δ/L1‖ ≤
      A18.E h β T X δ/(L1*X) := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI := A18.dpos m c Q hQ
  have hp : 0<X := by linarith
  have hh := A18.rationalB (m:=m) major c A Q hQ hx ht
  have hC := MajorCoeffJoin.principal_eq_local (c:=c) (A:=A) hm hQ
  have hd : 0 < L1*X := mul_pos L1_pos hp
  have hX : (X:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hL : (L1:ℂ) ≠ 0 := by exact_mod_cast L1_pos.ne'
  let h : m ∣ A18.D m c Q := Nat.dvd_lcm_left _ _
  let β := (c:ℝ)*A/Q
  change ‖A18.S m A17.b X (β+δ/X) - (X:ℂ)* A18.C h β * A18.hat δ‖ ≤ A18.E h β T X δ at hh
  have hC' : A18.C h β = localCoeff m c A Q := hC
  rw [hC'] at hh
  change ‖A18.S m A17.b X (β+δ/X)/(L1*X:ℝ) -
      localCoeff m c A Q * A18.hat δ/L1‖ ≤ _
  have he : A18.S m A17.b X (β+δ/X)/(L1*X:ℝ) -
      localCoeff m c A Q * A18.hat δ/L1 =
      (A18.S m A17.b X (β+δ/X) - (X:ℂ)*localCoeff m c A Q*A18.hat δ)/(L1*X:ℝ) := by
    push_cast
    field_simp
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact div_le_div_of_nonneg_right hh hd.le

/-- Same exact normalization for the smoothed weight. -/
theorem rationalS_normalized {m c A Q : ℕ} (hm : 0<m) (hQ : 0<Q)
    (major : A17.R12Major) {X δ T : ℝ}
    (hx : 4≤X) (ht : max (10*Real.pi*|δ|) 50≤T) :
    letI : NeZero m := ⟨hm.ne'⟩
    letI := A18.dpos m c Q hQ
    let h : m ∣ A18.D m c Q := Nat.dvd_lcm_left _ _
    let β := (c:ℝ)*A/Q
    ‖A18.S m A18.s X (β+δ/X)/(L1*X:ℝ) -
      localCoeff m c A Q * 𝓕 (fun x => (A18.s x:ℂ)) (-δ)/L1‖ ≤
      (∫ u in A18.I, A18.r u * A18.E h β T (X*u) (δ*u))/(L1*X) := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI := A18.dpos m c Q hQ
  have hp : 0<X := by linarith
  have hh := A18.rationalS (m:=m) major c A Q hQ hx ht
  have hC := MajorCoeffJoin.principal_eq_local (c:=c) (A:=A) hm hQ
  have hd : 0 < L1*X := mul_pos L1_pos hp
  have hX : (X:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hL : (L1:ℂ) ≠ 0 := by exact_mod_cast L1_pos.ne'
  let h : m ∣ A18.D m c Q := Nat.dvd_lcm_left _ _
  let β := (c:ℝ)*A/Q
  let F := 𝓕 (fun x => (A18.s x:ℂ)) (-δ)
  change ‖A18.S m A18.s X (β+δ/X) - (X:ℂ)*A18.C h β*F‖ ≤ (∫ u in A18.I, A18.r u * A18.E h β T (X*u) (δ*u)) at hh
  have hC' : A18.C h β = localCoeff m c A Q := hC
  rw [hC'] at hh
  change ‖A18.S m A18.s X (β+δ/X)/(L1*X:ℝ) -
      localCoeff m c A Q * F/L1‖ ≤ _
  have he : A18.S m A18.s X (β+δ/X)/(L1*X:ℝ) -
      localCoeff m c A Q * F/L1 =
      (A18.S m A18.s X (β+δ/X) - (X:ℂ)*localCoeff m c A Q*F)/(L1*X:ℝ) := by
    push_cast
    field_simp
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact div_le_div_of_nonneg_right hh hd.le

#print axioms rationalB_normalized
#print axioms rationalS_normalized
end Kourovka.Analytic.MajorActual
