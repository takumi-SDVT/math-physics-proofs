import Growth
-- Extracts from calr3/ternary-goldbach, Apache 2.0. See upstream/LICENSE-TG.
-- Reordered and relocated under a fresh namespace with narrowed imports.
open Real
namespace A17.Raw
-- Explicit/ZeroSums
noncomputable def BP (N : ℕ) (T : ℝ) : ℝ :=
  1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * (1.25 * (|T| + 11)) ^ (10 : ℝ)
-- Explicit/ZetaPoly
noncomputable def BPz2 (T : ℝ) : ℝ :=
  9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2
-- Explicit/ZeroSumBound
noncomputable def thetaD (δ : ℝ) : ℝ := 0.28 / (1 + |δ|)
noncomputable def Jl (T0 : ℝ) : ℕ := ⌊T0 / 3.48⌋₊ + 1
noncomputable def EB (T0 : ℝ) : ℝ := 0.892 * T0 * Real.exp (-0.1598 * T0)
noncomputable def EA (T0 δ : ℝ) : ℝ :=
  if δ = 0 then 0 else 0.588 * (T0 / (π * |δ|)) ^ 2 * Real.exp (-0.1065 * (T0 / (π * |δ|)) ^ 2)
noncomputable def ZL (N : ℕ) (T0 : ℝ) : ℝ :=
  Real.log (BP N (T0 + 3.48) / 0.355) / Real.log (10 / 2.3)
noncomputable def Z3 (N : ℕ) (T0 : ℝ) : ℝ := Real.log (BP N T0 / 0.355) / Real.log (10 / 3)
noncomputable def c3 (T0 : ℝ) : ℝ := 11 * 4.4 / T0 / Real.log (10 / 3)
noncomputable def E0b (N : ℕ) : ℝ := 112 * (Real.log (BP N 0 / 0.355) / Real.log (10 / 3))
noncomputable def E1b (N : ℕ) (T0 : ℝ) : ℝ :=
  ZL N T0 * ((1 / 3.48) * √(2 * π * 0.6647 * (2 * (Jl T0 * 3.48))) +
    √(2 * π * 0.1707 * (2 * (Jl T0 * 3.48))))
noncomputable def rhoB : ℝ := Real.exp (-(0.1398 * 4.4))
noncomputable def rhoA (δ : ℝ) : ℝ := Real.exp (-(1.93 * 4.4 / (π * (|δ| + 1))))
noncomputable def E2b (N : ℕ) (T0 δ : ℝ) : ℝ :=
  EB T0 * (2 * Z3 N T0 / (1 - rhoB) + 2 * c3 T0 / (1 - rhoB) ^ 2) +
    EA T0 δ * (2 * Z3 N T0 / (1 - rhoA δ) + 2 * c3 T0 / (1 - rhoA δ) ^ 2)
-- Explicit/ZeroSumGen
noncomputable def ZLg (B : ℝ → ℝ) (T0 : ℝ) : ℝ := Real.log (B (T0 + 3.48) / 0.355) / Real.log (10 / 2.3)
noncomputable def Z3g (B : ℝ → ℝ) (T0 : ℝ) : ℝ := Real.log (B T0 / 0.355) / Real.log (10 / 3)
noncomputable def c3g (κ T0 : ℝ) : ℝ := κ * 4.4 / T0 / Real.log (10 / 3)
noncomputable def E1g (B : ℝ → ℝ) (T0 Q1 Q2 : ℝ) : ℝ :=
  ZLg B T0 * ((1 / 3.48) * √(Q1 * (2 * (Jl T0 * 3.48))) + √(Q2 * (2 * (Jl T0 * 3.48))))
noncomputable def E2g (B : ℝ → ℝ) (κ T0 EB' EA' ρB ρA : ℝ) : ℝ :=
  EB' * (2 * Z3g B T0 / (1 - ρB) + 2 * c3g κ T0 / (1 - ρB) ^ 2) +
    EA' * (2 * Z3g B T0 / (1 - ρA) + 2 * c3g κ T0 / (1 - ρA) ^ 2)
-- Explicit/ExplicitFormula
noncomputable def DN (N : ℕ) : ℝ := Real.log (512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) / 0.355)
-- Explicit/ExplicitBound
noncomputable def Vb (N : ℕ) (δ : ℝ) : ℝ :=
  112 * (2 / Real.log 2 + 4.8) * ((DN N + 37) * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))
-- Explicit/ZetaBound
noncomputable def Vz (δ : ℝ) : ℝ :=
  112 * (2 / Real.log 2 + 4.8) * (40 * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))
noncomputable def errZ (T0 δ x : ℝ) : ℝ :=
  E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) + E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x +
    112 * Z3g BPz2 0 / x + Vz δ / (2 * π * (x * √x))
-- MajorArcs/Prop932
noncomputable def errNew (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  E2b q T0 δ + E1b q T0 / √x + E0b q / x + Vb q δ / (2 * π * (x * √x))
noncomputable def err932N (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  if q = 1 then errZ T0 δ x else errNew q T0 δ x
end A17.Raw
