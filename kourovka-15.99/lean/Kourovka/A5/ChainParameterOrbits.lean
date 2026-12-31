import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A15/G6. Algebraic four-orbit classification of Branch II frame parameters

For a prime `p > 3` (in fact for any odd prime `p`), this module classifies the parameter
space `(s, t) ∈ (ZMod p) × (ZMod p)` under the exact A15 frame-change relation from
`Kourovka1599.A5.ChainChange.exists_frame_iff`:

```lean
∃ (u w : (ZMod p)ˣ) (k : ZMod p),
  t' * (u : ZMod p) ^ 2 = t ∧
  s' * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * s + k * t
```

The parameter space partitions into exactly four orbits:
- `OrbitTag.M0`: `t = 0 ∧ s = 0`, represented by `(0, 0)`,
- `OrbitTag.M1`: `t = 0 ∧ s ≠ 0`, represented by `(1, 0)`,
- `OrbitTag.MPlus`: `t ≠ 0 ∧ IsSquare t`, represented by `(0, 1)`,
- `OrbitTag.MMinus`: `¬ IsSquare t` (hence `t ≠ 0`), represented by `(0, nonSquare p)`.

We prove that `ParamRel p` is an equivalence relation, that two parameter pairs are related
if and only if they have the same `orbitTag`, that every pair is related to a unique
representative, that no two distinct representatives are related, and that the orbit quotient
is equivalent to `OrbitTag` and to `Fin 4`.
-/

noncomputable section

namespace Kourovka1599.A5.ChainParameterOrbits

/-! ### Section 1. The exact A15 parameter relation and its equivalence-relation structure -/

/-- The exact A15 frame-parameter change relation from `ChainChange.exists_frame_iff`,
relating `x = (s, t)` to `y = (s', t')` in `(ZMod p) × (ZMod p)`. -/
def ParamRel (p : ℕ) (x y : ZMod p × ZMod p) : Prop :=
  ∃ (u w : (ZMod p)ˣ) (k : ZMod p),
    y.2 * (u : ZMod p) ^ 2 = x.2 ∧
    y.1 * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * x.1 + k * x.2

/-- Unfolded form of `ParamRel` on explicit pairs `(s, t)` and `(s', t')`, matching
`Kourovka1599.A5.ChainChange.exists_frame_iff` verbatim. -/
theorem paramRel_mk_iff (p : ℕ) (s t s' t' : ZMod p) :
    ParamRel p (s, t) (s', t') ↔
      ∃ (u w : (ZMod p)ˣ) (k : ZMod p),
        t' * (u : ZMod p) ^ 2 = t ∧
        s' * (u : ZMod p) ^ 2 * (w : ZMod p) = (u : ZMod p) * s + k * t :=
  Iff.rfl

/-- `ParamRel p` is reflexive (for every `p : ℕ`). -/
theorem paramRel_refl (p : ℕ) (x : ZMod p × ZMod p) : ParamRel p x x :=
  ⟨1, 1, 0, by simp, by simp⟩

/-- `ParamRel p` is symmetric (for every `p : ℕ`). -/
theorem paramRel_symm {p : ℕ} {x y : ZMod p × ZMod p} (h : ParamRel p x y) :
    ParamRel p y x := by
  rcases h with ⟨u, w, k, ht, hs⟩
  refine ⟨u⁻¹, w⁻¹, -(k * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)), ?_, ?_⟩
  · have hu : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      x.2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2
          = (y.2 * (u : ZMod p) ^ 2) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by rw [ht]
      _ = y.2 * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 := by ring
      _ = y.2 := by rw [hu, one_pow, mul_one]
  · have hu : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hw : (w : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmul := congrArg (fun z : ZMod p =>
      z * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 3 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)) hs
    have hlhs :
        (y.1 * (u : ZMod p) ^ 2 * (w : ZMod p)) *
            ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 3 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) =
          ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * y.1 := by
      calc
        (y.1 * (u : ZMod p) ^ 2 * (w : ZMod p)) *
            ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 3 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)
            = ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * y.1 *
                ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 *
                ((w : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)) := by ring
        _ = ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * y.1 := by rw [hu, hw]; ring
    have hrhs :
        ((u : ZMod p) * x.1 + k * x.2) *
            ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 3 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) =
          x.1 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) +
            k * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) * y.2 := by
      rw [← ht]
      calc
        ((u : ZMod p) * x.1 + k * (y.2 * (u : ZMod p) ^ 2)) *
            ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 3 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)
            = x.1 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) *
                ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) +
              k * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) * y.2 *
                ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 := by ring
        _ = x.1 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) +
              k * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) * y.2 := by
          rw [hu]; ring
    rw [hlhs, hrhs] at hmul
    linear_combination -hmul

/-- `ParamRel p` is transitive (for every `p : ℕ`). -/
theorem paramRel_trans {p : ℕ} {x y z : ZMod p × ZMod p}
    (hxy : ParamRel p x y) (hyz : ParamRel p y z) : ParamRel p x z := by
  rcases hxy with ⟨u₁, w₁, k₁, ht₁, hs₁⟩
  rcases hyz with ⟨u₂, w₂, k₂, ht₂, hs₂⟩
  refine ⟨u₁ * u₂, w₁ * w₂, (u₂ : ZMod p) * k₁ + k₂ * (w₁ : ZMod p), ?_, ?_⟩
  · simp only [Units.val_mul]
    calc
      z.2 * ((u₁ : ZMod p) * (u₂ : ZMod p)) ^ 2
          = (z.2 * (u₂ : ZMod p) ^ 2) * (u₁ : ZMod p) ^ 2 := by ring
      _ = y.2 * (u₁ : ZMod p) ^ 2 := by rw [ht₂]
      _ = x.2 := ht₁
  · simp only [Units.val_mul]
    calc
      z.1 * ((u₁ : ZMod p) * (u₂ : ZMod p)) ^ 2 * ((w₁ : ZMod p) * (w₂ : ZMod p))
          = (z.1 * (u₂ : ZMod p) ^ 2 * (w₂ : ZMod p)) * ((u₁ : ZMod p) ^ 2 * (w₁ : ZMod p)) := by
            ring
      _ = ((u₂ : ZMod p) * y.1 + k₂ * y.2) * ((u₁ : ZMod p) ^ 2 * (w₁ : ZMod p)) := by rw [hs₂]
      _ = (u₂ : ZMod p) * (y.1 * (u₁ : ZMod p) ^ 2 * (w₁ : ZMod p)) +
            k₂ * (y.2 * (u₁ : ZMod p) ^ 2) * (w₁ : ZMod p) := by ring
      _ = (u₂ : ZMod p) * ((u₁ : ZMod p) * x.1 + k₁ * x.2) +
            k₂ * x.2 * (w₁ : ZMod p) := by rw [hs₁, ht₁]
      _ = (u₁ : ZMod p) * (u₂ : ZMod p) * x.1 +
            ((u₂ : ZMod p) * k₁ + k₂ * (w₁ : ZMod p)) * x.2 := by ring

/-- `ParamRel p` is an equivalence relation on `(ZMod p) × (ZMod p)`. -/
theorem paramRel_equivalence (p : ℕ) : Equivalence (ParamRel p) :=
  ⟨paramRel_refl p, fun h => paramRel_symm h, fun h₁ h₂ => paramRel_trans h₁ h₂⟩

/-- Setoid on `(ZMod p) × (ZMod p)` induced by `ParamRel p`. -/
def paramSetoid (p : ℕ) : Setoid (ZMod p × ZMod p) where
  r := ParamRel p
  iseqv := paramRel_equivalence p

/-! ### Section 2. Non-square choice and quadratic residue algebra in `ZMod p` -/

/-- Every odd prime field `ZMod p` contains a non-square element. -/
theorem exists_nonSquare_of_ne_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ ν : ZMod p, ¬ IsSquare ν := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  exact FiniteField.exists_nonsquare hchar

/-- A chosen non-square element `ν : ZMod p` for odd prime `p` (and `0` otherwise). -/
def nonSquare (p : ℕ) : ZMod p :=
  if h : p.Prime ∧ p ≠ 2 then
    letI : Fact p.Prime := ⟨h.1⟩
    Classical.choose (exists_nonSquare_of_ne_two p h.2)
  else
    0

/-- For an odd prime `p`, `nonSquare p` is not a square in `ZMod p`. -/
theorem nonSquare_not_isSquare_of_ne_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ IsSquare (nonSquare p) := by
  unfold nonSquare
  split_ifs with h
  · exact Classical.choose_spec (exists_nonSquare_of_ne_two p h.2)
  · exact False.elim (h ⟨hp.out, hp2⟩)

/-- For prime `p > 3`, `nonSquare p` is not a square in `ZMod p`. -/
theorem nonSquare_not_isSquare (p : ℕ) [hp : Fact p.Prime] (big : 3 < p) :
    ¬ IsSquare (nonSquare p) :=
  nonSquare_not_isSquare_of_ne_two p (by omega)

/-- Every non-square element of `ZMod p` is nonzero. -/
theorem ne_zero_of_not_isSquare {p : ℕ} {a : ZMod p} (ha : ¬ IsSquare a) : a ≠ 0 := by
  intro h0
  exact ha (h0 ▸ ⟨0, by ring⟩)

/-- For an odd prime `p`, `nonSquare p` is nonzero. -/
theorem nonSquare_ne_zero_of_ne_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    nonSquare p ≠ 0 :=
  ne_zero_of_not_isSquare (nonSquare_not_isSquare_of_ne_two p hp2)

/-- For prime `p > 3`, `nonSquare p` is nonzero. -/
theorem nonSquare_ne_zero (p : ℕ) [hp : Fact p.Prime] (big : 3 < p) :
    nonSquare p ≠ 0 :=
  nonSquare_ne_zero_of_ne_two p (by omega)

/-- Multiplying by the square of a unit preserves `IsSquare`. -/
theorem isSquare_mul_unit_sq_iff {p : ℕ} (a : ZMod p) (u : (ZMod p)ˣ) :
    IsSquare (a * (u : ZMod p) ^ 2) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r * ((u⁻¹ : (ZMod p)ˣ) : ZMod p), ?_⟩
    have hu : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      a = a * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 := by rw [hu, one_pow, mul_one]
      _ = (a * (u : ZMod p) ^ 2) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by ring
      _ = (r * r) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by rw [hr]
      _ = (r * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) * (r * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by ring
  · rintro ⟨r, hr⟩
    refine ⟨r * (u : ZMod p), ?_⟩
    rw [hr]
    ring

/-- In `ZMod p` (`p` prime), the quotient of two non-squares is a square. -/
theorem isSquare_div_of_not_isSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a / b) := by
  have ha0 : a ≠ 0 := ne_zero_of_not_isSquare ha
  have hb0 : b ≠ 0 := ne_zero_of_not_isSquare hb
  have hab0 : a / b ≠ 0 := div_ne_zero ha0 hb0
  rw [← quadraticChar_one_iff_isSquare hab0, div_eq_mul_inv, map_mul]
  have hqa : quadraticChar (ZMod p) a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have hqb : quadraticChar (ZMod p) b = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hb
  have hqinv : quadraticChar (ZMod p) b⁻¹ = -1 := by
    have h1 : quadraticChar (ZMod p) b * quadraticChar (ZMod p) b⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
    rw [hqb] at h1
    omega
  rw [hqa, hqinv]
  norm_num

/-! ### Section 3. Four-orbit tags, representatives, and exact classification -/

/-- The four Branch II orbit tags for frame parameters `(s, t) ∈ (ZMod p) × (ZMod p)`. -/
inductive OrbitTag : Type
  | M0
  | M1
  | MPlus
  | MMinus
  deriving DecidableEq, Repr

/-- Explicit canonical representatives `(0, 0), (1, 0), (0, 1), (0, nonSquare p)`. -/
def rep (p : ℕ) : OrbitTag → ZMod p × ZMod p
  | .M0     => (0, 0)
  | .M1     => (1, 0)
  | .MPlus  => (0, 1)
  | .MMinus => (0, nonSquare p)

/-- Complete four-case orbit classifier on `(ZMod p) × (ZMod p)`. -/
def orbitTag (p : ℕ) (x : ZMod p × ZMod p) : OrbitTag := by
  classical
  exact if x.2 = 0 then
    if x.1 = 0 then .M0 else .M1
  else if IsSquare x.2 then
    .MPlus
  else
    .MMinus

theorem orbitTag_eq_M0_iff (p : ℕ) (x : ZMod p × ZMod p) :
    orbitTag p x = .M0 ↔ x.2 = 0 ∧ x.1 = 0 := by
  unfold orbitTag
  split_ifs <;> simp_all

theorem orbitTag_eq_M1_iff (p : ℕ) (x : ZMod p × ZMod p) :
    orbitTag p x = .M1 ↔ x.2 = 0 ∧ x.1 ≠ 0 := by
  unfold orbitTag
  split_ifs <;> simp_all

theorem orbitTag_eq_MPlus_iff (p : ℕ) (x : ZMod p × ZMod p) :
    orbitTag p x = .MPlus ↔ x.2 ≠ 0 ∧ IsSquare x.2 := by
  unfold orbitTag
  split_ifs <;> simp_all

theorem orbitTag_eq_MMinus_iff (p : ℕ) (x : ZMod p × ZMod p) :
    orbitTag p x = .MMinus ↔ ¬ IsSquare x.2 := by
  unfold orbitTag
  split_ifs with h0 h1 hsq
  · simp [h0]
  · simp [h0]
  · simp [hsq]
  · simp [hsq]

/-- Necessity: `ParamRel p` preserves the zero status of `t`. -/
theorem snd_eq_zero_iff_of_paramRel {p : ℕ} {x y : ZMod p × ZMod p} (h : ParamRel p x y) :
    x.2 = 0 ↔ y.2 = 0 := by
  rcases h with ⟨u, _, _, ht, _⟩
  have hu : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  constructor
  · intro hx
    calc
      y.2 = (y.2 * (u : ZMod p) ^ 2) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by
            calc
              y.2 = y.2 * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 := by
                    rw [hu, one_pow, mul_one]
              _ = (y.2 * (u : ZMod p) ^ 2) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by ring
      _ = x.2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by rw [ht]
      _ = 0 := by rw [hx, zero_mul]
  · intro hy
    rw [← ht, hy, zero_mul]

/-- Necessity: when `t = 0`, `ParamRel p` preserves the zero status of `s`. -/
theorem fst_eq_zero_iff_of_paramRel_of_snd_zero {p : ℕ} {x y : ZMod p × ZMod p}
    (h : ParamRel p x y) (hx2 : x.2 = 0) : x.1 = 0 ↔ y.1 = 0 := by
  rcases h with ⟨u, w, k, _, hs⟩
  rw [hx2, mul_zero, add_zero] at hs
  have hu : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (w : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  constructor
  · intro hx1
    rw [hx1, mul_zero] at hs
    calc
      y.1 = (y.1 * (u : ZMod p) ^ 2 * (w : ZMod p)) *
              ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) := by
            calc
              y.1 = y.1 * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 *
                      ((w : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
                    rw [hu, hw]; ring
              _ = (y.1 * (u : ZMod p) ^ 2 * (w : ZMod p)) *
                    ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) := by ring
      _ = 0 := by rw [hs]; ring
  · intro hy1
    rw [hy1, zero_mul, zero_mul] at hs
    calc
      x.1 = ((u : ZMod p) * x.1) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
            calc
              x.1 = x.1 * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by rw [hu, mul_one]
              _ = ((u : ZMod p) * x.1) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by ring
      _ = 0 := by rw [← hs, zero_mul]

/-- Necessity: `ParamRel p` preserves the square status of `t`. -/
theorem isSquare_snd_iff_of_paramRel {p : ℕ} {x y : ZMod p × ZMod p} (h : ParamRel p x y) :
    IsSquare x.2 ↔ IsSquare y.2 := by
  rcases h with ⟨u, _, _, ht, _⟩
  rw [← ht]
  exact isSquare_mul_unit_sq_iff y.2 u

/-- Necessity: `ParamRel p x y` implies `orbitTag p x = orbitTag p y`. -/
theorem orbitTag_eq_of_paramRel {p : ℕ} {x y : ZMod p × ZMod p} (h : ParamRel p x y) :
    orbitTag p x = orbitTag p y := by
  have h2 : x.2 = 0 ↔ y.2 = 0 := snd_eq_zero_iff_of_paramRel h
  have hsq : IsSquare x.2 ↔ IsSquare y.2 := isSquare_snd_iff_of_paramRel h
  unfold orbitTag
  by_cases hx2 : x.2 = 0
  · have hy2 : y.2 = 0 := h2.mp hx2
    have h1 : x.1 = 0 ↔ y.1 = 0 := fst_eq_zero_iff_of_paramRel_of_snd_zero h hx2
    simp [hx2, hy2, h1]
  · have hy2 : y.2 ≠ 0 := fun hy => hx2 (h2.mpr hy)
    by_cases hxs : IsSquare x.2
    · have hys : IsSquare y.2 := hsq.mp hxs
      simp [hx2, hy2, hxs, hys]
    · have hys : ¬ IsSquare y.2 := fun hy => hxs (hsq.mpr hy)
      simp [hx2, hy2, hxs, hys]

/-- Each canonical representative has its own `orbitTag` (for odd prime `p`). -/
theorem orbitTag_rep_of_ne_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (i : OrbitTag) :
    orbitTag p (rep p i) = i := by
  cases i with
  | M0 =>
    simp [rep, orbitTag]
  | M1 =>
    simp [rep, orbitTag]
  | MPlus =>
    simp [rep, orbitTag]
  | MMinus =>
    have hns : ¬ IsSquare (nonSquare p) := nonSquare_not_isSquare_of_ne_two p hp2
    have hne : nonSquare p ≠ 0 := ne_zero_of_not_isSquare hns
    simp [rep, orbitTag, hne, hns]

/-- Each canonical representative has its own `orbitTag` (for prime `p > 3`). -/
theorem orbitTag_rep (p : ℕ) [hp : Fact p.Prime] (big : 3 < p) (i : OrbitTag) :
    orbitTag p (rep p i) = i :=
  orbitTag_rep_of_ne_two p (by omega) i

/-- Sufficiency: every parameter pair `(s, t)` is related by `ParamRel p` to its canonical
representative `rep p (orbitTag p (s, t))` (for odd prime `p`). -/
theorem paramRel_rep_orbitTag_of_ne_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (x : ZMod p × ZMod p) : ParamRel p x (rep p (orbitTag p x)) := by
  rcases x with ⟨s, t⟩
  by_cases ht : t = 0
  · subst ht
    by_cases hs : s = 0
    · subst hs
      simpa [orbitTag, rep] using paramRel_refl p (0, 0)
    · have htag : orbitTag p (s, 0) = .M1 := by simp [orbitTag, hs]
      rw [htag, rep]
      refine ⟨1, Units.mk0 s hs, 0, ?_, ?_⟩
      · simp
      · simp
  · by_cases hsq : IsSquare t
    · have htag : orbitTag p (s, t) = .MPlus := by simp [orbitTag, ht, hsq]
      rw [htag, rep]
      rcases hsq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h0
        apply ht
        rw [hr, h0, mul_zero]
      let u : (ZMod p)ˣ := Units.mk0 r hr0
      refine ⟨u, 1, -((u : ZMod p) * s) * t⁻¹, ?_, ?_⟩
      · change 1 * r ^ 2 = t
        rw [one_mul, sq, hr]
      · change 0 * r ^ 2 * 1 = r * s + -(r * s) * t⁻¹ * t
        rw [zero_mul, zero_mul, mul_assoc (-(r * s)), inv_mul_cancel₀ ht, mul_one, add_neg_cancel]
    · have htag : orbitTag p (s, t) = .MMinus := by simp [orbitTag, ht, hsq]
      rw [htag, rep]
      have hν_ns : ¬ IsSquare (nonSquare p) := nonSquare_not_isSquare_of_ne_two p hp2
      have hν0 : nonSquare p ≠ 0 := ne_zero_of_not_isSquare hν_ns
      have hdiv_sq : IsSquare (t / nonSquare p) := isSquare_div_of_not_isSquare hsq hν_ns
      rcases hdiv_sq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h0
        have hdiv0 : t / nonSquare p = 0 := by rw [hr, h0, mul_zero]
        exact div_ne_zero ht hν0 hdiv0
      let u : (ZMod p)ˣ := Units.mk0 r hr0
      refine ⟨u, 1, -((u : ZMod p) * s) * t⁻¹, ?_, ?_⟩
      · change nonSquare p * r ^ 2 = t
        rw [sq, ← hr, mul_div_cancel₀ _ hν0]
      · change 0 * r ^ 2 * 1 = r * s + -(r * s) * t⁻¹ * t
        rw [zero_mul, zero_mul, mul_assoc (-(r * s)), inv_mul_cancel₀ ht, mul_one, add_neg_cancel]

/-- Sufficiency: every parameter pair `(s, t)` is related by `ParamRel p` to its canonical
representative `rep p (orbitTag p (s, t))` (for prime `p > 3`). -/
theorem paramRel_rep_orbitTag (p : ℕ) [hp : Fact p.Prime] (big : 3 < p)
    (x : ZMod p × ZMod p) : ParamRel p x (rep p (orbitTag p x)) :=
  paramRel_rep_orbitTag_of_ne_two p (by omega) x

/-- Complete algebraic classification: two parameter pairs are related by the A15 equations
if and only if they have the same `orbitTag`. -/
theorem paramRel_iff_orbitTag_eq (p : ℕ) [hp : Fact p.Prime] (big : 3 < p)
    (x y : ZMod p × ZMod p) :
    ParamRel p x y ↔ orbitTag p x = orbitTag p y := by
  constructor
  · exact orbitTag_eq_of_paramRel
  · intro htag
    have hx : ParamRel p x (rep p (orbitTag p x)) := paramRel_rep_orbitTag p big x
    have hy : ParamRel p y (rep p (orbitTag p y)) := paramRel_rep_orbitTag p big y
    rw [htag] at hx
    exact paramRel_trans hx (paramRel_symm hy)

/-- A parameter pair `x` is related to `rep p i` if and only if `orbitTag p x = i`. -/
theorem paramRel_rep_iff (p : ℕ) [hp : Fact p.Prime] (big : 3 < p)
    (x : ZMod p × ZMod p) (i : OrbitTag) :
    ParamRel p x (rep p i) ↔ orbitTag p x = i := by
  rw [paramRel_iff_orbitTag_eq p big x (rep p i), orbitTag_rep p big i]

/-- Every parameter pair `(s, t)` is related to a unique canonical representative. -/
theorem existsUnique_rep (p : ℕ) [hp : Fact p.Prime] (big : 3 < p)
    (x : ZMod p × ZMod p) :
    ∃! i : OrbitTag, ParamRel p x (rep p i) := by
  refine ⟨orbitTag p x, paramRel_rep_orbitTag p big x, ?_⟩
  intro i hi
  exact ((paramRel_rep_iff p big x i).mp hi).symm

/-- No two distinct canonical representatives are related by `ParamRel p`. -/
theorem not_paramRel_rep_of_ne (p : ℕ) [hp : Fact p.Prime] (big : 3 < p)
    {i j : OrbitTag} (hij : i ≠ j) : ¬ ParamRel p (rep p i) (rep p j) := by
  intro h
  have htag := orbitTag_eq_of_paramRel h
  rw [orbitTag_rep p big i, orbitTag_rep p big j] at htag
  exact hij htag

/-- Two canonical representatives are related if and only if they are equal. -/
theorem paramRel_rep_rep_iff (p : ℕ) [hp : Fact p.Prime] (big : 3 < p)
    (i j : OrbitTag) :
    ParamRel p (rep p i) (rep p j) ↔ i = j := by
  rw [paramRel_iff_orbitTag_eq p big, orbitTag_rep p big i, orbitTag_rep p big j]

/-! ### Section 4. Quotient equivalences to `OrbitTag` and `Fin 4` -/

/-- Explicit equivalence between `OrbitTag` and `Fin 4`. -/
def orbitTagEquivFin4 : OrbitTag ≃ Fin 4 where
  toFun
    | .M0     => 0
    | .M1     => 1
    | .MPlus  => 2
    | .MMinus => 3
  invFun
    | ⟨0, _⟩ => .M0
    | ⟨1, _⟩ => .M1
    | ⟨2, _⟩ => .MPlus
    | ⟨3, _⟩ => .MMinus
  left_inv i := by cases i <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- `OrbitTag` is finite of cardinality `4`. -/
instance : Fintype OrbitTag := Fintype.ofEquiv (Fin 4) orbitTagEquivFin4.symm

/-- Explicit equivalence between the A15 parameter-orbit quotient and `OrbitTag`. -/
def orbitQuotientEquivOrbitTag (p : ℕ) [hp : Fact p.Prime] (big : 3 < p) :
    Quotient (paramSetoid p) ≃ OrbitTag where
  toFun := Quotient.lift (orbitTag p) (fun _ _ h => orbitTag_eq_of_paramRel h)
  invFun i := Quotient.mk (paramSetoid p) (rep p i)
  left_inv q := by
    refine Quotient.inductionOn q fun x => ?_
    exact Quotient.sound (paramRel_symm (paramRel_rep_orbitTag p big x))
  right_inv i := orbitTag_rep p big i

/-- Explicit equivalence between the A15 parameter-orbit quotient and `Fin 4`. -/
def orbitQuotientEquivFin4 (p : ℕ) [hp : Fact p.Prime] (big : 3 < p) :
    Quotient (paramSetoid p) ≃ Fin 4 :=
  (orbitQuotientEquivOrbitTag p big).trans orbitTagEquivFin4

/-- The number of A15 parameter orbits for any prime `p > 3` is exactly `4`. -/
theorem card_orbitQuotient (p : ℕ) [hp : Fact p.Prime] (big : 3 < p) :
    Nat.card (Quotient (paramSetoid p)) = 4 := by
  rw [Nat.card_congr (orbitQuotientEquivFin4 p big), Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Section 5. Sanity checks for `p = 5` and `p = 7` -/

private theorem not_isSquare_two_zmod5 : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> contradiction

private theorem not_isSquare_three_zmod7 : ¬ IsSquare (3 : ZMod 7) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> contradiction

theorem sanity_p5_orbit_card :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nat.card (Quotient (paramSetoid 5)) = 4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact card_orbitQuotient 5 (by decide)

theorem sanity_p5_examples :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ParamRel 5 (0, 0) (rep 5 .M0) ∧
    ParamRel 5 (3, 0) (rep 5 .M1) ∧
    ParamRel 5 (3, 4) (rep 5 .MPlus) ∧
    ParamRel 5 (1, 2) (rep 5 .MMinus) ∧
    ¬ ParamRel 5 (0, 1) (0, 2) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : 3 < 5 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact paramRel_refl 5 (0, 0)
  · rw [paramRel_rep_iff 5 h5]
    rw [orbitTag_eq_M1_iff]
    exact ⟨rfl, by decide⟩
  · rw [paramRel_rep_iff 5 h5]
    rw [orbitTag_eq_MPlus_iff]
    exact ⟨by decide, ⟨2, by decide⟩⟩
  · rw [paramRel_rep_iff 5 h5]
    rw [orbitTag_eq_MMinus_iff]
    exact not_isSquare_two_zmod5
  · intro h
    have hsq := (isSquare_snd_iff_of_paramRel h).mp ⟨1, by ring⟩
    exact not_isSquare_two_zmod5 hsq

theorem sanity_p7_orbit_card :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    Nat.card (Quotient (paramSetoid 7)) = 4 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact card_orbitQuotient 7 (by decide)

theorem sanity_p7_nonsquare :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ParamRel 7 (2, 3) (rep 7 .MMinus) ∧ ¬ ParamRel 7 (0, 1) (0, 3) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 : 3 < 7 := by decide
  refine ⟨?_, ?_⟩
  · rw [paramRel_rep_iff 7 h7]
    rw [orbitTag_eq_MMinus_iff]
    exact not_isSquare_three_zmod7
  · intro h
    have hsq := (isSquare_snd_iff_of_paramRel h).mp ⟨1, by ring⟩
    exact not_isSquare_three_zmod7 hsq

end Kourovka1599.A5.ChainParameterOrbits
