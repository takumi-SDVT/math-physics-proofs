import Kourovka.Analytic.MajorActual
import MajorRawBounds

noncomputable section
namespace Kourovka.Analytic
open Real DirichletCharacter
open scoped BigOperators

lemma major_B_cap {d : ℕ} (hd : d ≤ 36720) : A18.B d ≤ 1200000 := by
  have hp (p : ℕ) (h : p ∈ d.primeFactors) : Real.log (p:ℝ) ≤ 12 := by
    have hprime := (Nat.mem_primeFactors.mp h).1
    have hd0 := (Nat.mem_primeFactors.mp h).2.2
    have hpd := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.mem_primeFactors.mp h).2.1
    have hpow : (p:ℝ) ≤ (2:ℝ)^16 := by
      have hh : (p:ℝ) ≤ 36720 := by exact_mod_cast (hpd.trans hd)
      linarith
    have hl := Real.log_le_log (by exact_mod_cast hprime.pos) hpow
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_two_lt_d9]
  have hcard : d.primeFactors.card ≤ 36720 := by
    apply le_trans (Finset.card_le_card (show d.primeFactors ⊆ Finset.Icc 1 36720 from ?_))
    · simp
    intro p h
    have hh := Nat.mem_primeFactors.mp h
    exact Finset.mem_Icc.mpr ⟨hh.1.pos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hh.2.2) hh.2.1).trans hd⟩
  unfold A18.B
  calc
    _ ≤ ∑ _p ∈ d.primeFactors, (32:ℝ) := Finset.sum_le_sum fun p h => by linarith [hp p h]
    _ ≤ 1200000 := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hh : (d.primeFactors.card:ℝ) ≤ 36720 := by exact_mod_cast hcard
      linarith

lemma major_multiplier_cap {m d : ℕ} [NeZero m] [NeZero d] (h : m∣d)
    (β : ℝ) {D : ℕ} (hd : d ≤ D) :
    ∑ χ : A18.Ch d, ‖A18.coef h (A18.phase h β) χ‖ ≤ Real.sqrt (D:ℝ) := by
  apply (A18.multiplier h β).trans
  apply Real.sqrt_le_sqrt
  have hm : (1:ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hh : (d.totient:ℝ) ≤ D := by exact_mod_cast (Nat.totient_le d).trans hd
  apply (div_le_iff₀ (by linarith : 0 < (m.totient:ℝ))).2
  nlinarith [mul_nonneg (show (0:ℝ)≤D by positivity) (sub_nonneg.mpr hm)]

/-- Connect the certified raw estimates to the actual A18 projection error,
including the prime-power correction and the character coefficient mass. -/
theorem major_E_le_eps {m d : ℕ} [NeZero m] [NeZero d] (h : m∣d)
    (i : Fin 5) (hd : d ≤ MajorRaw.dmax i) (β X δ : ℝ)
    (hx : MajorRaw.Nmin * MajorRaw.w i / ((MajorRaw.c i:ℝ)*MajorRaw.sFactor i) ≤ X)
    (hx' : 7e20 ≤ X) (hδ : |δ| ≤ 30*MajorRaw.w i) :
    A18.E h β 500 X δ ≤ MajorRaw.eps i * (L1*X) := by
  classical
  let D := MajorRaw.dmax i
  let e := MajorRaw.eps i
  let C := (e-1e-12)*L1/Real.sqrt (D:ℝ)
  have hDpos : 0<D := by fin_cases i <;> norm_num [D, MajorRaw.dmax]
  have hDmax : D≤36720 := by fin_cases i <;> norm_num [D, MajorRaw.dmax]
  have he : 0≤e-1e-12 := by fin_cases i <;> norm_num [e, MajorRaw.eps]
  have hSpos : 0<Real.sqrt (D:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hDpos)
  have hSmax : Real.sqrt (D:ℝ)≤200 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · have hh : (D:ℝ)≤36720 := by exact_mod_cast hDmax
      norm_num
      linarith
  have hL : 1≤L1 := by
    unfold L1
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith [Real.pi_gt_three]
  have hX : 0<X := by linarith
  have hC : 0≤C := div_nonneg (mul_nonneg he L1_pos.le) hSpos.le
  have hh (χ : A18.Ch d) : A17.Raw.err932N χ.conductor 500 δ X ≤ C := by
    have hc1 : 1≤χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hc2 : χ.conductor ≤ D := (Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level).trans hd
    have hg := MajorRaw.major_raw_bounds i χ.conductor hc1 hc2 X hx δ hδ
    change Real.sqrt (D:ℝ)*A17.Raw.err932N χ.conductor 500 δ X/L1+1e-12<e at hg
    have hg' : Real.sqrt (D:ℝ)*A17.Raw.err932N χ.conductor 500 δ X ≤ (e-1e-12)*L1 :=
      (div_le_iff₀ L1_pos).1 (by linarith)
    unfold C
    exact (le_div_iff₀ hSpos).2 (by rw [mul_comm]; exact hg')
  have hB := major_B_cap (hd.trans hDmax)
  have hM := major_multiplier_cap h β hd
  have hs : (∑ χ : A18.Ch d, ‖A18.coef h (A18.phase h β) χ‖ *
    (A18.B d + A17.Raw.err932N χ.conductor 500 δ X * X)) ≤
      Real.sqrt (D:ℝ) * (1200000+C*X) := by
    calc
      _ ≤ ∑ χ : A18.Ch d, ‖A18.coef h (A18.phase h β) χ‖*(1200000+C*X) := by
        apply Finset.sum_le_sum
        intro χ _
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact add_le_add hB (mul_le_mul_of_nonneg_right (hh χ) hX.le)
      _ = (∑ χ : A18.Ch d, ‖A18.coef h (A18.phase h β) χ‖)*(1200000+C*X) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)
  have hp : 1200000*(1+Real.sqrt (D:ℝ)) ≤ 1e-12*(L1*X) := by
    have hLX : X≤L1*X := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hX.le]
    linarith
  have hSC : Real.sqrt (D:ℝ)*C = (e-1e-12)*L1 := by
    unfold C
    field_simp
  unfold A18.E
  change A18.B d + _ ≤ e*(L1*X)
  apply (add_le_add hB hs).trans
  calc
    _ = 1200000*(1+Real.sqrt (D:ℝ)) + (Real.sqrt (D:ℝ)*C)*X := by ring
    _ ≤ 1e-12*(L1*X) + ((e-1e-12)*L1)*X := by rw [hSC]; exact add_le_add hp le_rfl
    _ = _ := by ring

#print axioms major_E_le_eps
#print axioms major_B_cap
#print axioms major_multiplier_cap
end Kourovka.Analytic
