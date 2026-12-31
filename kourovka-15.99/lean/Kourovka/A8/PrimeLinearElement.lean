import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Construct actual prime-order linear automorphisms via multiplication
in the finite extension field. In degree two with x | p+1 and x ∤ p-1,
they automatically have determinant one. -/
noncomputable section
namespace Kourovka.A8.PrimeLinearElement
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def mulUnit (u : Kˣ) : K ≃ₗ[F] K where
  toFun v := (u : K)*v
  invFun v := ((u⁻¹ : Kˣ) : K)*v
  left_inv v := by simp [← mul_assoc]
  right_inv v := by simp [← mul_assoc]
  map_add' v w := mul_add _ _ _
  map_smul' r v := by simp [Algebra.smul_def,mul_left_comm]

variable (V : Type*) [AddCommGroup V] [Module F V]

def mulUnitTransport (e : K ≃ₗ[F] V) : Kˣ →* (V ≃ₗ[F] V) where
  toFun u := (e.symm.trans (mulUnit u)).trans e
  map_one' := by
    ext v
    simp [mulUnit]
  map_mul' u v := by
    ext z
    simp [mulUnit,LinearEquiv.mul_apply,mul_assoc]

theorem mulUnitTransport_injective (e : K ≃ₗ[F] V) :
    Function.Injective (mulUnitTransport V e) := by
  intro u v h
  have h' := congrArg (fun T : V ≃ₗ[F] V => T (e 1)) h
  apply Units.ext
  apply e.injective
  simpa [mulUnitTransport,mulUnit] using h'

variable {p x d : ℕ} [Fact p.Prime]

theorem exists_prime_linear_element
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (hd : d ≠ 0) (hv : Module.finrank (ZMod p) V = d)
    (hx : x.Prime) (hdiv : x ∣ p^d-1) :
    ∃ T : V ≃ₗ[ZMod p] V, orderOf T = x := by
  let K := GaloisField p d
  have hcard : Nat.card Kˣ = p^d-1 := by
    rw [Nat.card_units,GaloisField.card p d hd]
  haveI : Fact x.Prime := ⟨hx⟩
  have hdvd : x ∣ Nat.card Kˣ := by rw [hcard]; exact hdiv
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G:=Kˣ) x hdvd
  have hdim : Module.finrank (ZMod p) K = Module.finrank (ZMod p) V :=
    (GaloisField.finrank p hd).trans hv.symm
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  refine ⟨mulUnitTransport V e u,?_⟩
  rw [orderOf_injective _ (mulUnitTransport_injective V e),hu]

theorem exists_det_one_plane_element
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (hv : Module.finrank (ZMod p) V = 2)
    (hx : x.Prime) (hdiv : x ∣ p+1) (hndvd : ¬ x ∣ p-1) :
    ∃ T : V ≃ₗ[ZMod p] V, orderOf T = x ∧ LinearEquiv.det T = 1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hd : p^2-1 = (p+1)*(p-1) := by
    obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [hq]
    have hpow : (q+1)^2 = (q+2)*q+1 := by ring
    change (q+1)^2-1 = (q+1+1)*(q+1-1)
    rw [hpow]
    simp only [Nat.add_sub_cancel]
  obtain ⟨T,hT⟩ := exists_prime_linear_element V (by decide : (2:ℕ) ≠ 0) hv hx
    (by rw [hd]; exact dvd_mul_of_dvd_left hdiv (p-1))
  refine ⟨T,hT,?_⟩
  have hpow : T^x = 1 := hT ▸ pow_orderOf_eq_one T
  have hdet : (LinearEquiv.det T)^x = 1 := by
    rw [← map_pow,hpow,map_one]
  have hc : x.Coprime (p-1) := hx.coprime_iff_not_dvd.mpr hndvd
  have hdvd := orderOf_dvd_natCard (LinearEquiv.det T)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hdvd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_iff_pow_eq_one.mpr hdet) hdvd)

#print axioms mulUnitTransport_injective
#print axioms exists_prime_linear_element
#print axioms exists_det_one_plane_element
end Kourovka.A8.PrimeLinearElement
