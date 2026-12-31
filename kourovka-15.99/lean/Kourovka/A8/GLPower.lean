import Kourovka.A8.PowerTransport
import Kourovka.A8.BlockInvariant

/-! Composition of actual G2 GL classification with G3 unit-power transport.
No independent actor-coordinate scaling is introduced. -/
noncomputable section
namespace Kourovka.A8.GLPower
open SimpleSplit BlockInvariant RootBlockLink PowerTransport
variable {R A : ℕ} [Fact R.Prime] [NeZero A]
variable {V : Type*} [AddCommGroup V] [Module (ZMod R) V] [Module.Finite (ZMod R) V]

def opPow (u : (ZMod A)ˣ) (T : FiniteOrderOp (ZMod R) V A) :
    FiniteOrderOp (ZMod R) V A := ⟨T.1 ^ (u : ZMod A).val, by
  rw [← pow_mul, Nat.mul_comm, pow_mul, T.2, one_pow]⟩

theorem glEquiv_power (hA : (A : ZMod R) ≠ 0) (hcop : Nat.Coprime R A)
    (u : (ZMod A)ˣ) (T : FiniteOrderOp (ZMod R) V A) :
    (glEquiv V hA (Quotient.mk (opConjSetoid (ZMod R) V A) (opPow u T))).1 =
      ((glEquiv V hA (Quotient.mk (opConjSetoid (ZMod R) V A) T)).1.map
        (unitBlockEquiv hcop u)) := by
  obtain ⟨L, e, _, he⟩ := decomp_exists hA T.2
  rw [glEquiv_mk_val_eq hA T he]
  have hp := decompPowEquiv_intertwines hcop u he
  rw [glEquiv_mk_val_eq hA (opPow u T) hp]
  rfl

theorem gl_iff_power (hA : (A : ZMod R) ≠ 0) (hcop : Nat.Coprime R A)
    (u : (ZMod A)ˣ) (T T' : FiniteOrderOp (ZMod R) V A) :
    (∃ e : V ≃ₗ[ZMod R] V, Intertwines e (T.1 ^ (u : ZMod A).val) T'.1) ↔
    ((glEquiv V hA (Quotient.mk (opConjSetoid (ZMod R) V A) T)).1.map
        (unitBlockEquiv hcop u)) =
      (glEquiv V hA (Quotient.mk (opConjSetoid (ZMod R) V A) T')).1 := by
  rw [← glEquiv_power hA hcop u T]
  constructor
  · intro he
    have hq : Quotient.mk (opConjSetoid (ZMod R) V A) (opPow u T) =
        Quotient.mk (opConjSetoid (ZMod R) V A) T' := Quotient.sound he
    rw [hq]
  · intro hm
    have hq := (glEquiv V hA).injective (Subtype.ext hm)
    exact Quotient.exact hq

#print axioms opPow
#print axioms glEquiv_power
#print axioms gl_iff_power
end Kourovka.A8.GLPower
