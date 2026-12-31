import Kourovka.Analytic.APDensityCRT
import Mathlib.GroupTheory.Index

/-!
# Exact finite reduced-denominator regrouping of the R12b §1 singular series

For a positive modulus `M`, index type `ι`, AP moduli `m : ι → ℕ` with `∀ i, m i ∣ M`,
coefficients `c : ι → ℕ` (allowing `c i = 0`), and any integer `N : ℤ`, we prove the exact
finite identity
```
∑ Q ∈ M.divisors, ∑ A ∈ reducedNumerators Q,
    Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (A : ℂ) / (Q : ℂ))) *
      ∏ i, localCoeff (m i) (c i) A Q
  = ((M : ℂ) * (tupleCount (apAllowed M m) (fun i => (c i : ZMod M)) (N : ZMod M) : ℂ)) /
      (M.totient : ℂ) ^ (Fintype.card ι)
```
and specialize it to the R12b §1 parameters `m = (4, 6, 12, 12, 4)`,
`c = (969, 152, 38, 136, 204)`.
-/

namespace Kourovka.Analytic.ReducedDenominator

open scoped BigOperators
open Kourovka.Analytic.FiniteFourier

/-- Reduced numerators `0 ≤ A < Q` with `gcd(A, Q) = 1`.
For `Q = 1`, this is `{0}` since `Nat.Coprime 0 1`. -/
def reducedNumerators (Q : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun A => Nat.Coprime A Q)

/-- Reduced denominator `q_i = Q / gcd(Q, c_i)`. -/
def qMod (c Q : ℕ) : ℕ :=
  Q / Nat.gcd Q c

/-- Combined local modulus `d_i = lcm(m_i, Q / gcd(Q, c_i))`. -/
def dMod (m c Q : ℕ) : ℕ :=
  Nat.lcm m (qMod c Q)

/-- Local exponential-sum coefficient `C_i(A, Q)` as defined in R12b §1:
`φ(d_i)⁻¹ * ∑_{r mod d_i, gcd(r, d_i) = 1, r ≡ 1 (mod m_i)} exp(2π i c_i A r / Q)`. -/
noncomputable def localCoeff (m c A Q : ℕ) : ℂ :=
  let d := dMod m c Q
  (d.totient : ℂ)⁻¹ *
    ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d ∧ Nat.ModEq m r 1),
      Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * (r : ℂ) / (Q : ℂ)))

/-- The five R12b §1 AP moduli `(4, 6, 12, 12, 4)`. -/
def r12bModuli : Fin 5 → ℕ := ![4, 6, 12, 12, 4]

/-- The five R12b §1 linear-form coefficients `(969, 152, 38, 136, 204)`. -/
def r12bCoeffs : Fin 5 → ℕ := ![969, 152, 38, 136, 204]

/-! ### Part 1: Bijection between `0 ≤ a < M` (and `ZMod M`) and reduced pairs `(Q, A)` -/

theorem mem_reducedNumerators {Q A : ℕ} :
    A ∈ reducedNumerators Q ↔ A < Q ∧ Nat.Coprime A Q := by
  simp [reducedNumerators]

theorem reducedNumerators_one : reducedNumerators 1 = {0} := by
  ext A
  simp only [mem_reducedNumerators, Finset.mem_singleton]
  constructor
  · rintro ⟨hlt, _⟩
    omega
  · rintro rfl
    exact ⟨Nat.zero_lt_one, Nat.coprime_one_right 0⟩

/-- Bijective regrouping of a sum over `0 ≤ a < M` into reduced denominator-numerator pairs
`(Q, A)` with `Q ∣ M`, `0 ≤ A < Q`, `gcd(A, Q) = 1` via `a = A * (M / Q)`. -/
theorem sum_range_eq_sum_reducedPairs {α : Type*} [AddCommMonoid α]
    {M : ℕ} (hM : 0 < M) (f : ℕ → α) :
    ∑ a ∈ Finset.range M, f a =
      ∑ Q ∈ M.divisors, ∑ A ∈ reducedNumerators Q, f (A * (M / Q)) := by
  have hsig :
      ∑ Q ∈ M.divisors, ∑ A ∈ reducedNumerators Q, f (A * (M / Q)) =
        ∑ p ∈ M.divisors.sigma reducedNumerators, f (p.2 * (M / p.1)) :=
    Finset.sum_sigma' M.divisors reducedNumerators (fun Q A => f (A * (M / Q)))
  rw [hsig]
  symm
  refine Finset.sum_bij (fun p _ => p.2 * (M / p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hQ, hA⟩
    rcases Nat.mem_divisors.mp hQ with ⟨hQdvd, _⟩
    rcases mem_reducedNumerators.mp hA with ⟨hAlt, _⟩
    rw [Finset.mem_range]
    have hMQpos : 0 < M / p.1 := Nat.div_pos (Nat.le_of_dvd hM hQdvd) (Nat.pos_of_dvd_of_pos hQdvd hM)
    calc p.2 * (M / p.1) < p.1 * (M / p.1) := Nat.mul_lt_mul_of_pos_right hAlt hMQpos
      _ = M := Nat.mul_div_cancel' hQdvd
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨hQ₁, hA₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hQ₂, hA₂⟩
    rcases Nat.mem_divisors.mp hQ₁ with ⟨hQdvd₁, _⟩
    rcases Nat.mem_divisors.mp hQ₂ with ⟨hQdvd₂, _⟩
    rcases mem_reducedNumerators.mp hA₁ with ⟨_, hcop₁⟩
    rcases mem_reducedNumerators.mp hA₂ with ⟨_, hcop₂⟩
    have hgcd₁ : Nat.gcd (p₁.2 * (M / p₁.1)) M = M / p₁.1 := by
      conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hQdvd₁]
      rw [Nat.gcd_mul_right, hcop₁.gcd_eq_one, one_mul]
    have hgcd₂ : Nat.gcd (p₂.2 * (M / p₂.1)) M = M / p₂.1 := by
      conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hQdvd₂]
      rw [Nat.gcd_mul_right, hcop₂.gcd_eq_one, one_mul]
    have hdivEq : M / p₁.1 = M / p₂.1 := by
      rw [← hgcd₁, heq, hgcd₂]
    have hQpos₁ : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hQdvd₁ hM
    have hMQpos₁ : 0 < M / p₁.1 := Nat.div_pos (Nat.le_of_dvd hM hQdvd₁) hQpos₁
    have hQeq : p₁.1 = p₂.1 := by
      have h1 : p₁.1 * (M / p₁.1) = p₂.1 * (M / p₁.1) := by
        rw [Nat.mul_div_cancel' hQdvd₁, hdivEq, Nat.mul_div_cancel' hQdvd₂]
      exact Nat.eq_of_mul_eq_mul_right hMQpos₁ h1
    have hAeq : p₁.2 = p₂.2 := by
      rw [← hdivEq] at heq
      exact Nat.eq_of_mul_eq_mul_right hMQpos₁ heq
    exact Sigma.ext hQeq (heq_of_eq hAeq)
  · intro a ha
    rw [Finset.mem_range] at ha
    set g := Nat.gcd a M
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right a hM
    have hgdvdM : g ∣ M := Nat.gcd_dvd_right a M
    have hgdvda : g ∣ a := Nat.gcd_dvd_left a M
    refine ⟨⟨M / g, a / g⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hgdvdM, hM.ne'⟩
      · refine mem_reducedNumerators.mpr ⟨?_, ?_⟩
        · by_contra hle
          push Not at hle
          have hMa : M ≤ a := by
            calc M = (M / g) * g := (Nat.div_mul_cancel hgdvdM).symm
              _ ≤ (a / g) * g := Nat.mul_le_mul_right g hle
              _ = a := Nat.div_mul_cancel hgdvda
          omega
        · exact Nat.coprime_div_gcd_div_gcd hgpos
    · dsimp
      rw [Nat.div_div_self hgdvdM hM.ne', Nat.div_mul_cancel hgdvda]
  · intro p _
    rfl

/-- Bijective regrouping of a sum over `ZMod M` into reduced pairs `(Q, A)` with `Q ∣ M`,
`0 ≤ A < Q`, `gcd(A, Q) = 1` via `a = (A * (M / Q) : ZMod M)`. -/
theorem sum_zmod_eq_sum_reducedPairs {α : Type*} [AddCommMonoid α]
    {M : ℕ} [NeZero M] (f : ZMod M → α) :
    ∑ a : ZMod M, f a =
      ∑ Q ∈ M.divisors, ∑ A ∈ reducedNumerators Q, f ((A * (M / Q) : ℕ) : ZMod M) := by
  have h1 : ∑ a : ZMod M, f a = ∑ a ∈ Finset.range M, f (a : ZMod M) := by
    refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a₁ _ a₂ _ h
      exact ZMod.val_injective M h
    · intro n hn
      refine ⟨(n : ZMod M), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
    · intro a _
      rw [ZMod.natCast_zmod_val]
  rw [h1, sum_range_eq_sum_reducedPairs (NeZero.pos M) (fun n => f (n : ZMod M))]

/-! ### Part 2: Divisibility, rational phase, unit-fiber projection, and `C_i(A, Q)` -/

theorem qMod_dvd_self (c Q : ℕ) : qMod c Q ∣ Q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left Q c)

theorem qMod_pos (c : ℕ) {Q : ℕ} (hQ : 0 < Q) : 0 < qMod c Q :=
  Nat.div_pos (Nat.le_of_dvd hQ (Nat.gcd_dvd_left Q c)) (Nat.gcd_pos_of_pos_left c hQ)

theorem dvd_dMod_left (m c Q : ℕ) : m ∣ dMod m c Q :=
  Nat.dvd_lcm_left m (qMod c Q)

theorem qMod_dvd_dMod (m c Q : ℕ) : qMod c Q ∣ dMod m c Q :=
  Nat.dvd_lcm_right m (qMod c Q)

theorem dMod_dvd {M m c Q : ℕ} (hm : m ∣ M) (hQ : Q ∣ M) : dMod m c Q ∣ M :=
  Nat.lcm_dvd hm (dvd_trans (qMod_dvd_self c Q) hQ)

theorem dMod_pos {m Q : ℕ} (hm : 0 < m) (c : ℕ) (hQ : 0 < Q) : 0 < dMod m c Q :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' (qMod_pos c hQ).ne')

/-- Integer phase multiplier: `c * d_i = (c / gcd(Q, c)) * (d_i / q_i) * Q`. -/
theorem mul_dMod_eq (m c Q : ℕ) :
    c * dMod m c Q = (c / Nat.gcd Q c) * (dMod m c Q / qMod c Q) * Q := by
  have hgQ : Nat.gcd Q c ∣ Q := Nat.gcd_dvd_left Q c
  have hgc : Nat.gcd Q c ∣ c := Nat.gcd_dvd_right Q c
  have hqd : qMod c Q ∣ dMod m c Q := qMod_dvd_dMod m c Q
  calc
    c * dMod m c Q
      = ((c / Nat.gcd Q c) * Nat.gcd Q c) * ((dMod m c Q / qMod c Q) * qMod c Q) := by
        rw [Nat.div_mul_cancel hgc, Nat.div_mul_cancel hqd]
    _ = (c / Nat.gcd Q c) * (dMod m c Q / qMod c Q) * (qMod c Q * Nat.gcd Q c) := by ring
    _ = (c / Nat.gcd Q c) * (dMod m c Q / qMod c Q) * Q := by
        rw [qMod, Nat.div_mul_cancel hgQ]

/-- Rational phase equality at modulus `d_i`: `exp(2πi c A r / Q)` equals `ZMod.stdAddChar`
evaluated at `A * (c / gcd(Q, c)) * (d_i / q_i) * r` in `ZMod d_i`. -/
theorem exp_phase_eq_stdAddChar {m c A Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (r : ZMod (dMod m c Q)) :
    have : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
    Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * (r.val : ℂ) / (Q : ℂ))) =
      ZMod.stdAddChar
        (((A * (c / Nat.gcd Q c) * (dMod m c Q / qMod c Q) : ℕ) : ZMod (dMod m c Q)) * r) := by
  dsimp only
  have : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
  have hdpos : 0 < dMod m c Q := dMod_pos hm c hQ
  have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hdne : (dMod m c Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  have hcast :
      (((A * (c / Nat.gcd Q c) * (dMod m c Q / qMod c Q) : ℕ) : ZMod (dMod m c Q)) * r) =
        (((A * (c / Nat.gcd Q c) * (dMod m c Q / qMod c Q) * r.val : ℕ) : ℤ) : ZMod (dMod m c Q)) := by
    rw [Int.cast_natCast, Nat.cast_mul (A * (c / Nat.gcd Q c) * (dMod m c Q / qMod c Q)) r.val,
      ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  have hmul :
      (c : ℂ) * (dMod m c Q : ℂ) =
        ((c / Nat.gcd Q c : ℕ) : ℂ) * ((dMod m c Q / qMod c Q : ℕ) : ℂ) * (Q : ℂ) := by
    exact_mod_cast mul_dMod_eq m c Q
  have hfrac :
      (c : ℂ) * (A : ℂ) * (r.val : ℂ) / (Q : ℂ) =
        (((A * (c / Nat.gcd Q c) * (dMod m c Q / qMod c Q) * r.val : ℕ) : ℤ) : ℂ) /
          (dMod m c Q : ℂ) := by
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, div_eq_div_iff hQne hdne]
    linear_combination (A : ℂ) * (r.val : ℂ) * hmul
  rw [hfrac, mul_div_assoc]

/-- Periodicity of `exp(2πi c A r / Q)` modulo `d_i = lcm(m_i, Q / gcd(Q, c_i))`. -/
theorem exp_phase_mod_dMod {m c A Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * (n : ℂ) / (Q : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * ((n % dMod m c Q : ℕ) : ℂ) / (Q : ℂ))) := by
  set d := dMod m c Q
  have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hsplit : (n : ℂ) = ((n % d : ℕ) : ℂ) + (d : ℂ) * ((n / d : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n d).symm
  have hmul : (c : ℂ) * (d : ℂ) = ((c / Nat.gcd Q c : ℕ) : ℂ) * ((d / qMod c Q : ℕ) : ℂ) * (Q : ℂ) := by
    exact_mod_cast mul_dMod_eq m c Q
  set k : ℕ := A * (c / Nat.gcd Q c) * (d / qMod c Q) * (n / d)
  have hfrac :
      (c : ℂ) * (A : ℂ) * (n : ℂ) / (Q : ℂ) =
        (c : ℂ) * (A : ℂ) * ((n % d : ℕ) : ℂ) / (Q : ℂ) + (k : ℂ) := by
    rw [hsplit]
    have hk : (k : ℂ) = (A : ℂ) * ((c / Nat.gcd Q c : ℕ) : ℂ) * ((d / qMod c Q : ℕ) : ℂ) * ((n / d : ℕ) : ℂ) := by
      simp [k]
    rw [hk]
    field_simp [hQne]
    linear_combination (A : ℂ) * ((n / d : ℕ) : ℂ) * hmul
  have harg :
      2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * (n : ℂ) / (Q : ℂ)) =
        2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * ((n % d : ℕ) : ℂ) / (Q : ℂ)) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hfrac]
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Equivalence of `localCoeff` with the `ZMod d_i` unit-and-AP exponential sum. -/
theorem localCoeff_eq_zmod_sum {m c A Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) :
    have : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
    localCoeff m c A Q =
      ((dMod m c Q).totient : ℂ)⁻¹ *
        ∑ r ∈ Finset.univ.filter (fun r : ZMod (dMod m c Q) => IsUnit r ∧ Nat.ModEq m r.val 1),
          Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * (r.val : ℂ) / (Q : ℂ))) := by
  dsimp only
  have : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
  unfold localCoeff
  dsimp only
  congr 1
  symm
  refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hu, hmod⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt r), ?_, hmod⟩
    exact (ZMod.isUnit_iff_coprime r.val (dMod m c Q)).mp (by simpa [ZMod.natCast_zmod_val] using hu)
  · intro r₁ _ r₂ _ h
    exact ZMod.val_injective _ h
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnlt, hcop, hmod⟩
    have hval : ((n : ZMod (dMod m c Q))).val = n := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hnlt)]
    refine ⟨(n : ZMod (dMod m c Q)), ?_, hval⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact (ZMod.isUnit_iff_coprime n (dMod m c Q)).mpr hcop
    · rwa [hval]
  · intro r _
    rfl

/-- Explicit equality between `localCoeff` (defined via `Complex.exp` with rational phase
`c A r / Q`) and the `ZMod.stdAddChar` formulation at modulus `d_i`. -/
theorem localCoeff_eq_stdAddChar {m c A Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) :
    have : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
    localCoeff m c A Q =
      ((dMod m c Q).totient : ℂ)⁻¹ *
        ∑ r ∈ Finset.univ.filter (fun r : ZMod (dMod m c Q) => IsUnit r ∧ Nat.ModEq m r.val 1),
          ZMod.stdAddChar
            (((A * (c / Nat.gcd Q c) * (dMod m c Q / qMod c Q) : ℕ) : ZMod (dMod m c Q)) * r) := by
  dsimp only
  have : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
  rw [localCoeff_eq_zmod_sum hm hQ]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro r _
  exact exp_phase_eq_stdAddChar hm hQ r

/-- Connection to the A18 kernel formulation `(ZMod.unitsMap (m ∣ d_i)).ker`
(matching `A18Phase.C` / `A18Projection.H` mathematically). -/
theorem localCoeff_eq_unitsMap_ker {m c A Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) :
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
    localCoeff m c A Q =
      ((dMod m c Q).totient : ℂ)⁻¹ *
        ∑ r : (ZMod.unitsMap (dvd_dMod_left m c Q)).ker,
          Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * ((r.val.val : ZMod (dMod m c Q)).val : ℂ) / (Q : ℂ))) := by
  dsimp only
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
  set d := dMod m c Q
  have hmd : m ∣ d := dvd_dMod_left m c Q
  rw [localCoeff_eq_zmod_sum hm hQ]
  congr 1
  symm
  refine Finset.sum_bij (fun r _ => (r.val : ZMod d)) ?_ ?_ ?_ ?_
  · intro r _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.val.isUnit, ?_⟩
    have hker : ZMod.unitsMap hmd r.val = 1 := r.property
    have hcast : (ZMod.castHom hmd (ZMod m)) (r.val : ZMod d) = (1 : ZMod m) :=
      congrArg Units.val hker
    have hval : ((r.val : ZMod d).val : ZMod m) = (1 : ℕ) := by
      simpa [ZMod.natCast_zmod_val] using hcast
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
  · intro r₁ _ r₂ _ h
    exact Subtype.ext (Units.ext h)
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hu, hmod⟩
    let u : (ZMod d)ˣ := hu.unit
    have huval : (u : ZMod d) = x := hu.unit_spec
    have hker : u ∈ (ZMod.unitsMap hmd).ker := by
      change ZMod.unitsMap hmd u = 1
      apply Units.ext
      change (ZMod.castHom hmd (ZMod m)) (u : ZMod d) = (1 : ZMod m)
      have h1 : (x.val : ZMod m) = (1 : ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      rw [huval, ← ZMod.natCast_zmod_val x, map_natCast]
      simpa using h1
    exact ⟨⟨u, hker⟩, Finset.mem_univ _, huval⟩
  · intro r _
    rfl

/-- Every fiber of the surjective unit reduction map `ZMod.unitsMap hd : (ZMod M)ˣ →* (ZMod d)ˣ`
has the same cardinality `Fintype.card (ZMod.unitsMap hd).ker`, with no coprimality assumption
between `d` and `M / d`. -/
theorem card_unitsMap_fiber {M d : ℕ} [NeZero M] [NeZero d] (hd : d ∣ M) (v : (ZMod d)ˣ) :
    (Finset.univ.filter (fun u : (ZMod M)ˣ => ZMod.unitsMap hd u = v)).card =
      Fintype.card (ZMod.unitsMap hd).ker := by
  obtain ⟨u₀, hu₀⟩ := ZMod.unitsMap_surjective hd v
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun k _ => k.val * u₀) ?_ ?_ ?_
  · intro k _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_mul, k.property, one_mul, hu₀]
  · intro k₁ _ k₂ _ h
    exact Subtype.ext (mul_right_cancel h)
  · intro u hu
    have hmap : ZMod.unitsMap hd u = v := (Finset.mem_filter.mp hu).2
    refine ⟨⟨u * u₀⁻¹, ?_⟩, Finset.mem_univ _, ?_⟩
    · change ZMod.unitsMap hd (u * u₀⁻¹) = 1
      rw [map_mul, map_inv, hmap, hu₀, mul_inv_cancel]
    · simp

/-- Exact fiber-cardinality product identity:
`Fintype.card (ZMod.unitsMap hd).ker * φ(d) = φ(M)`. -/
theorem card_unitsMap_ker_mul_totient {M d : ℕ} [NeZero M] [NeZero d] (hd : d ∣ M) :
    Fintype.card (ZMod.unitsMap hd).ker * d.totient = M.totient := by
  simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using
    Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective hd)

/-- Core sublemma (ii): for `m ∣ M`, `Q ∣ M`, `a = A * (M / Q)`, the normalized full-modulus
exponential sum over units `r mod M` with `r ≡ 1 (mod m)` equals `localCoeff m c A Q`
(with no coprimality assumption between `d_i` and `M / d_i`, and allowing `c = 0`). -/
theorem normalized_full_coeff_eq_localCoeff
    {M m c A Q : ℕ} [NeZero M] (hm : m ∣ M) (hQ : Q ∣ M) :
    (∑ r ∈ Finset.univ.filter (fun r : ZMod M => IsUnit r ∧ Nat.ModEq m r.val 1),
        ZMod.stdAddChar (((A * (M / Q) : ℕ) : ZMod M) * ((c : ZMod M) * r))) /
        (M.totient : ℂ) =
      localCoeff m c A Q := by
  have hMpos : 0 < M := NeZero.pos M
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm hMpos
  have hQpos : 0 < Q := Nat.pos_of_dvd_of_pos hQ hMpos
  set d := dMod m c Q
  have hdpos : 0 < d := dMod_pos hmpos c hQpos
  have : NeZero d := ⟨hdpos.ne'⟩
  have hdM : d ∣ M := dMod_dvd hm hQ
  have hmd : m ∣ d := dvd_dMod_left m c Q
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQpos.ne'
  have hphiMne : (M.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hMpos).ne'
  have hphidne : (d.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hdpos).ne'
  -- Step 1: rewrite the full-modulus phase `ZMod.stdAddChar` as `exp(2πi c A r.val / Q)`.
  have hphase : ∀ r : ZMod M,
      ZMod.stdAddChar (((A * (M / Q) : ℕ) : ZMod M) * ((c : ZMod M) * r)) =
        Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * (r.val : ℂ) / (Q : ℂ))) := by
    intro r
    have hcast :
        (((A * (M / Q) : ℕ) : ZMod M) * ((c : ZMod M) * r)) =
          (((A * (M / Q) * c * r.val : ℕ) : ℤ) : ZMod M) := by
      rw [Int.cast_natCast, Nat.cast_mul (A * (M / Q) * c) r.val, ZMod.natCast_zmod_val,
        Nat.cast_mul (A * (M / Q)) c, mul_assoc]
    rw [hcast, ZMod.stdAddChar_coe]
    congr 1
    have hMQ : ((M / Q : ℕ) : ℂ) * (Q : ℂ) = (M : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hQ
    have hfrac :
        (((A * (M / Q) * c * r.val : ℕ) : ℤ) : ℂ) / (M : ℂ) =
          (c : ℂ) * (A : ℂ) * (r.val : ℂ) / (Q : ℂ) := by
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, div_eq_div_iff hMne hQne]
      linear_combination (A : ℂ) * (c : ℂ) * (r.val : ℂ) * hMQ
    rw [mul_div_assoc, hfrac]
  -- Step 2: pass from `ZMod M` filtered by `IsUnit` to `(ZMod M)ˣ`.
  have hsum_units_M :
      ∑ r ∈ Finset.univ.filter (fun r : ZMod M => IsUnit r ∧ Nat.ModEq m r.val 1),
          ZMod.stdAddChar (((A * (M / Q) : ℕ) : ZMod M) * ((c : ZMod M) * r)) =
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod M)ˣ => Nat.ModEq m (u : ZMod M).val 1),
          Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * ((u : ZMod M).val : ℂ) / (Q : ℂ))) := by
    symm
    refine Finset.sum_bij (fun u _ => (u : ZMod M)) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit, (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hu, hmod⟩
      refine ⟨hu.unit, ?_, hu.unit_spec⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [hu.unit_spec] using hmod
    · intro u _
      exact (hphase (u : ZMod M)).symm
  -- Step 3: reduce both the AP condition and the phase along `ZMod.unitsMap hdM : (ZMod M)ˣ →* (ZMod d)ˣ`.
  have hval_unitsMap : ∀ u : (ZMod M)ˣ,
      ((ZMod.unitsMap hdM u : ZMod d)).val = (u : ZMod M).val % d := by
    intro u
    calc
      ((ZMod.unitsMap hdM u : ZMod d)).val
        = (ZMod.castHom hdM (ZMod d) ((u : ZMod M).val : ZMod M)).val := by
          rw [ZMod.natCast_zmod_val]; rfl
      _ = (u : ZMod M).val % d := by
          rw [map_natCast, ZMod.val_natCast]
  have hmod_iff : ∀ u : (ZMod M)ˣ,
      Nat.ModEq m (u : ZMod M).val 1 ↔ Nat.ModEq m ((ZMod.unitsMap hdM u : ZMod d)).val 1 := by
    intro u
    rw [hval_unitsMap u]
    have hmod : Nat.ModEq m ((u : ZMod M).val % d) (u : ZMod M).val :=
      (Nat.mod_modEq (u : ZMod M).val d).of_dvd hmd
    exact ⟨fun h => hmod.trans h, fun h => hmod.symm.trans h⟩
  -- Step 4: collapse fibers of `ZMod.unitsMap hdM`.
  set SM : Finset (ZMod M)ˣ := Finset.univ.filter (fun u : (ZMod M)ˣ => Nat.ModEq m (u : ZMod M).val 1)
  set Sd : Finset (ZMod d)ˣ := Finset.univ.filter (fun v : (ZMod d)ˣ => Nat.ModEq m (v : ZMod d).val 1)
  have hfiber_sum :
      ∑ u ∈ SM, Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * ((u : ZMod M).val : ℂ) / (Q : ℂ))) =
        (Fintype.card (ZMod.unitsMap hdM).ker : ℂ) *
          ∑ v ∈ Sd, Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * ((v : ZMod d).val : ℂ) / (Q : ℂ))) := by
    have h1 :
        ∑ u ∈ SM, Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * ((u : ZMod M).val : ℂ) / (Q : ℂ))) =
          ∑ u ∈ SM, Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * (((ZMod.unitsMap hdM u : ZMod d)).val : ℂ) / (Q : ℂ))) := by
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [hval_unitsMap u]
      exact exp_phase_mod_dMod (m := m) hQpos (u : ZMod M).val
    rw [h1]
    have hmaps : ∀ u ∈ SM, ZMod.unitsMap hdM u ∈ Sd := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmod_iff u).mp (Finset.mem_filter.mp hu).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v hv
    have hfilt : SM.filter (fun u => ZMod.unitsMap hdM u = v) =
        Finset.univ.filter (fun u : (ZMod M)ˣ => ZMod.unitsMap hdM u = v) := by
      ext u
      simp only [SM, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨(hmod_iff u).mpr ?_, h⟩
        rw [h]
        exact (Finset.mem_filter.mp hv).2
    rw [hfilt]
    have hconst :
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod M)ˣ => ZMod.unitsMap hdM u = v),
            Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * (((ZMod.unitsMap hdM u : ZMod d)).val : ℂ) / (Q : ℂ))) =
          ∑ _u ∈ Finset.univ.filter (fun u : (ZMod M)ˣ => ZMod.unitsMap hdM u = v),
            Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * ((v : ZMod d).val : ℂ) / (Q : ℂ))) := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      rw [(Finset.mem_filter.mp hu).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_unitsMap_fiber hdM v]
  -- Step 5: pass from `(ZMod d)ˣ` back to `ZMod d` filtered by `IsUnit` and cancel `φ(M)` / `φ(d)`.
  have hsum_units_d :
      ∑ v ∈ Sd, Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * ((v : ZMod d).val : ℂ) / (Q : ℂ))) =
        ∑ r ∈ Finset.univ.filter (fun r : ZMod d => IsUnit r ∧ Nat.ModEq m r.val 1),
          Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) * (A : ℂ) * (r.val : ℂ) / (Q : ℂ))) := by
    refine Finset.sum_bij (fun v _ => (v : ZMod d)) ?_ ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isUnit, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ h
      exact Units.ext h
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hu, hmod⟩
      refine ⟨hu.unit, ?_, hu.unit_spec⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [hu.unit_spec] using hmod
    · intro v _
      rfl
  rw [hsum_units_M, hfiber_sum, hsum_units_d, localCoeff_eq_zmod_sum hmpos hQpos]
  have hker_mul : (Fintype.card (ZMod.unitsMap hdM).ker : ℂ) * (d.totient : ℂ) = (M.totient : ℂ) := by
    exact_mod_cast card_unitsMap_ker_mul_totient hdM
  have hratio : (Fintype.card (ZMod.unitsMap hdM).ker : ℂ) / (M.totient : ℂ) = (d.totient : ℂ)⁻¹ := by
    rw [div_eq_iff hphiMne, eq_inv_mul_iff_mul_eq₀ hphidne, mul_comm]
    exact hker_mul
  rw [mul_div_right_comm, hratio]

/-! ### Part 3: Final finite identity (general and R12b §1 specialization) -/

/-- Phase conversion for the `N`-twist at `a = A * (M / Q)`. -/
theorem stdAddChar_neg_mul_eq_exp {M A Q : ℕ} [NeZero M] (hQ : Q ∣ M) (N : ℤ) :
    ZMod.stdAddChar (-(((A * (M / Q) : ℕ) : ZMod M) * (N : ZMod M))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (A : ℂ) / (Q : ℂ))) := by
  have hMpos : 0 < M := NeZero.pos M
  have hQpos : 0 < Q := Nat.pos_of_dvd_of_pos hQ hMpos
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQpos.ne'
  have hcast :
      -(((A * (M / Q) : ℕ) : ZMod M) * (N : ZMod M)) =
        (((-((A * (M / Q) : ℕ) : ℤ) * N : ℤ)) : ZMod M) := by
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, neg_mul]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  have hMQ : ((M / Q : ℕ) : ℂ) * (Q : ℂ) = (M : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel hQ
  have hfrac :
      (((-((A * (M / Q) : ℕ) : ℤ) * N : ℤ)) : ℂ) / (M : ℂ) =
        -((N : ℂ) * (A : ℂ) / (Q : ℂ)) := by
    rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_mul, neg_mul, neg_div, neg_inj,
      div_eq_div_iff hMne hQne]
    linear_combination (A : ℂ) * (N : ℂ) * hMQ
  rw [mul_div_assoc, hfrac]
  ring

/-- Exact finite reduced-denominator regrouping of the singular series for general finite
index type `ι`, positive modulus `M` divisible by all `m i`, arbitrary `c : ι → ℕ`
(including `c i = 0`), and arbitrary `N : ℤ`. -/
theorem finite_reduced_denominator_identity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} [NeZero M] (m : ι → ℕ) (hm : ∀ i, m i ∣ M) (c : ι → ℕ) (N : ℤ) :
    (∑ Q ∈ M.divisors, ∑ A ∈ reducedNumerators Q,
      Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (A : ℂ) / (Q : ℂ))) *
        ∏ i, localCoeff (m i) (c i) A Q) =
    ((M : ℂ) * (tupleCount (apAllowed M m) (fun i => (c i : ZMod M)) (N : ZMod M) : ℂ)) /
      (M.totient : ℂ) ^ (Fintype.card ι) := by
  have hnf := normalized_fourier_count (q := M)
    (apAllowed M m) (fun i => (c i : ZMod M)) (N : ZMod M) (M.totient : ℂ)
  rw [← hnf, sum_zmod_eq_sum_reducedPairs]
  refine Finset.sum_congr rfl ?_
  intro Q hQmem
  have hQdvd : Q ∣ M := (Nat.mem_divisors.mp hQmem).1
  refine Finset.sum_congr rfl ?_
  intro A _
  rw [stdAddChar_neg_mul_eq_exp hQdvd N]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i _
  have hap : apAllowed M m i =
      Finset.univ.filter (fun r : ZMod M => IsUnit r ∧ Nat.ModEq (m i) r.val 1) := by
    ext r
    rw [mem_apAllowed, Finset.mem_filter, Nat.gcd_eq_right (hm i)]
    simp
  have hsum_sub :
      ∑ r : Allowed (apAllowed M m) i,
          ZMod.stdAddChar (((A * (M / Q) : ℕ) : ZMod M) * ((c i : ZMod M) * r.val)) =
        ∑ r ∈ apAllowed M m i,
          ZMod.stdAddChar (((A * (M / Q) : ℕ) : ZMod M) * ((c i : ZMod M) * r)) := by
    exact Finset.sum_attach (apAllowed M m i)
      (fun r => ZMod.stdAddChar (((A * (M / Q) : ℕ) : ZMod M) * ((c i : ZMod M) * r)))
  rw [hsum_sub, hap, normalized_full_coeff_eq_localCoeff (hm i) hQdvd]

/-- Direct equality with the cast of `FiniteFourier.density` (whose CRT multiplicativity is
proved separately in `APDensityCRT.ap_density_crt`). -/
theorem finite_reduced_denominator_eq_density
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} [NeZero M] (m : ι → ℕ) (hm : ∀ i, m i ∣ M) (c : ι → ℕ) (N : ℤ) :
    (∑ Q ∈ M.divisors, ∑ A ∈ reducedNumerators Q,
      Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (A : ℂ) / (Q : ℂ))) *
        ∏ i, localCoeff (m i) (c i) A Q) =
    (density (apAllowed M m) (fun i => (c i : ZMod M)) (N : ZMod M) : ℂ) := by
  rw [finite_reduced_denominator_identity m hm c N]
  unfold density
  push_cast
  rfl

/-- Exact R12b §1 five-variable specialization: `m = (4, 6, 12, 12, 4)`,
`c = (969, 152, 38, 136, 204)`, positive `M` divisible by all five `m_i`, arbitrary `N : ℤ`. -/
theorem r12b_finite_reduced_denominator_identity
    {M : ℕ} [NeZero M] (hm : ∀ i : Fin 5, r12bModuli i ∣ M) (N : ℤ) :
    (∑ Q ∈ M.divisors, ∑ A ∈ reducedNumerators Q,
      Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (A : ℂ) / (Q : ℂ))) *
        ∏ i : Fin 5, localCoeff (r12bModuli i) (r12bCoeffs i) A Q) =
    ((M : ℂ) * (tupleCount (apAllowed M r12bModuli) (fun i => (r12bCoeffs i : ZMod M)) (N : ZMod M) : ℂ)) /
      (M.totient : ℂ) ^ 5 := by
  simpa [Fintype.card_fin] using
    finite_reduced_denominator_identity r12bModuli hm r12bCoeffs N

/-- Equivalent R12b §1 specialization taking `12 ∣ M` directly (since `lcm(4, 6, 12, 12, 4) = 12`). -/
theorem r12b_finite_reduced_denominator_identity_of_dvd12
    {M : ℕ} [NeZero M] (h12 : 12 ∣ M) (N : ℤ) :
    (∑ Q ∈ M.divisors, ∑ A ∈ reducedNumerators Q,
      Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (A : ℂ) / (Q : ℂ))) *
        ∏ i : Fin 5, localCoeff (r12bModuli i) (r12bCoeffs i) A Q) =
    ((M : ℂ) * (tupleCount (apAllowed M r12bModuli) (fun i => (r12bCoeffs i : ZMod M)) (N : ZMod M) : ℂ)) /
      (M.totient : ℂ) ^ 5 := by
  refine r12b_finite_reduced_denominator_identity (fun i => ?_) N
  fin_cases i
  · exact dvd_trans (by decide : 4 ∣ 12) h12
  · exact dvd_trans (by decide : 6 ∣ 12) h12
  · exact h12
  · exact h12
  · exact dvd_trans (by decide : 4 ∣ 12) h12

end Kourovka.Analytic.ReducedDenominator
