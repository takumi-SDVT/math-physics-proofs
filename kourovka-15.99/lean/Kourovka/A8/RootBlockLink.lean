import Kourovka.A8.SimpleSplit
import Kourovka.RootCoordinates

noncomputable section
namespace Kourovka.A8.RootBlockLink
open Polynomial
open Kourovka.A8.SimpleSplit
open Kourovka1599.RootCoordinates
variable {R A : ℕ} [Fact R.Prime] [NeZero A]

/-- The two independently produced divisor types agree definitionally. -/
abbrev divisorEquiv : Divisor (ZMod R) A ≃ FactorDivisor R A :=
  Equiv.refl _

/-- The marked Frobenius orbit is exactly the label used by SimpleSplit. -/
def orbitBlockEquiv (hcop : Nat.Coprime R A) {ζ : SplitField R A}
    (hζ : IsPrimitiveRoot ζ A) :
    FrobOrbit R A hcop ≃ Divisor (ZMod R) A :=
  rootFactorEquiv hcop hζ

/-- Raising an actor generator to a unit permutes the divisor labels. -/
def unitBlockEquiv (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ) :
    Divisor (ZMod R) A ≃ Divisor (ZMod R) A where
  toFun := factorPow (u : ZMod A)
  invFun := factorPow ((u⁻¹ : (ZMod A)ˣ) : ZMod A)
  left_inv f := by
    let f' : FactorDivisor R A := f
    change factorPow ((u⁻¹ : (ZMod A)ˣ) : ZMod A) (factorPow (u : ZMod A) f') = f'
    rw [← factorPow_mul hcop, ← Units.val_mul, inv_mul_cancel, Units.val_one, factorPow_one]
  right_inv f := by
    let f' : FactorDivisor R A := f
    change factorPow (u : ZMod A) (factorPow ((u⁻¹ : (ZMod A)ˣ) : ZMod A) f') = f'
    rw [← factorPow_mul hcop, ← Units.val_mul, mul_inv_cancel, Units.val_one, factorPow_one]

theorem unitBlock_degree (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (f : Divisor (ZMod R) A) :
    (unitBlockEquiv hcop u f).1.natDegree = f.1.natDegree :=
  factorPow_unit_natDegree hcop u f

theorem blockDim_map_unit (hcop : Nat.Coprime R A) (u : (ZMod A)ˣ)
    (L : List (Divisor (ZMod R) A)) :
    blockDim (L.map (unitBlockEquiv hcop u)) = blockDim L := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.map_cons, blockDim_cons, blockDim_cons, unitBlock_degree hcop u f, ih]

end Kourovka.A8.RootBlockLink
