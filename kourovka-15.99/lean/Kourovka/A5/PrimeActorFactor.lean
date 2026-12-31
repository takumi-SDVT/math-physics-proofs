import Kourovka.ActorCoordinates
import Kourovka.A8.FactorLabelTransport

/-! A cyclic action whose generator has order dividing one actor prime is
exactly the inflation of a prime-actor action. Compatibility depends only
on that actor unit coordinate, so the other coordinates remain free. -/
noncomputable section
namespace Kourovka1599.A5.PrimeActorFactor
open ActorCoordinates Multiplicative
open Kourovka1599.RootCoordinates Kourovka.A8.FactorLabelTransport
open scoped BigOperators

variable {A x : ℕ} [NeZero A] [NeZero x]

def primeQuot (hx : x∣A) : C A →* C x :=
  (ZMod.castHom hx (ZMod x)).toAddMonoidHom.toMultiplicative

@[simp] theorem primeQuot_gen (hx : x∣A) :
    primeQuot hx (g A) = g x := by
  apply Multiplicative.toAdd.injective
  exact map_one (ZMod.castHom hx (ZMod x))

variable {B : Type*} [Monoid B]

def inflate (hx : x∣A) (ρ : C x →* B) : C A →* B := ρ.comp (primeQuot hx)

@[simp] theorem inflate_gen (hx : x∣A) (ρ : C x →* B) :
    inflate hx ρ (g A) = ρ (g x) := by simp [inflate]

def deflate (ρ : C A →* B) (h : ρ (g A)^x=1) : C x →* B :=
  homOfRoot x B (ρ (g A)) h

@[simp] theorem deflate_gen (ρ : C A →* B) (h : ρ (g A)^x=1) :
    deflate ρ h (g x) = ρ (g A) := pow_val_one h

theorem inflate_deflate (hx : x∣A) (ρ : C A →* B) (h : ρ (g A)^x=1) :
    inflate hx (deflate ρ h) = ρ := hom_ext A (by simp)

theorem inflate_pow (hx : x∣A) (ρ : C x →* B) :
    inflate hx ρ (g A)^x=1 := by rw [inflate_gen,map_pow_card]

def primeActionEquiv (hx : x∣A) :
    {ρ : C A →* B // ρ (g A)^x=1} ≃ (C x →* B) where
  toFun ρ := deflate ρ.1 ρ.2
  invFun ρ := ⟨inflate hx ρ,inflate_pow hx ρ⟩
  left_inv ρ := Subtype.ext (inflate_deflate hx ρ.1 ρ.2)
  right_inv ρ := hom_ext x (by simp)

theorem inflate_inj (hx : x∣A) : Function.Injective (inflate (B:=B) hx) := by
  intro ρ σ h
  apply hom_ext x
  simpa using congrArg (fun f : C A →* B => f (g A)) h

theorem inflate_eq_one_iff (hx : x∣A) (ρ : C x →* B) :
    inflate hx ρ=1 ↔ ρ=1 := by
  rw [← atGen_eq_one_iff, atGen_apply_coe,inflate_gen,← atGen_apply_coe,atGen_eq_one_iff]

section Coord
variable {I : Type*} [Fintype I] {p : I → ℕ} (hA : A=∏ i,p i)
variable (i : I) [NeZero (p i)]

abbrev pdvd := (hA ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i) : p i ∣ A)

theorem coord_val (z : ZMod A) : (primeCoord hA i z).val=z.val % p i := by
  have hcast : primeCoord hA i z = ((z.val : ℕ) : ZMod (p i)) := by
    have h : (z.val : ZMod A)=z := ZMod.natCast_zmod_val z
    conv_lhs => rw [← h]
    simp [primeCoord]
  rw [hcast,ZMod.val_natCast]

variable {K : Type*} [Group K]

/-- A fixed global actor unit acts on an inflated local action by exactly
its corresponding local prime-unit coordinate. -/
theorem compatible_inflate_iff (ρ σ : C (p i) →* MulAut K)
    (α : MulAut K) (u : (ZMod A)ˣ) :
    A3.Compatible (inflate (pdvd hA i) ρ) (inflate (pdvd hA i) σ) α ((actorUnits A).symm u) ↔
    A3.Compatible ρ σ α ((actorUnits (p i)).symm (unitLabels hA u i)) := by
  classical
  rw [compatible_iff_comm,compatible_iff_comm, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    inflate_gen,inflate_gen]
  have hv : ((unitLabels hA u i : (ZMod (p i))ˣ) : ZMod (p i)).val = (u : ZMod A).val % p i := by
    rw [unitLabels_apply,coord_val]
  rw [hv,pow_mod_of_pow_eq_one (map_pow_card σ)]

end Coord

#print axioms primeActionEquiv
#print axioms inflate_eq_one_iff
#print axioms compatible_inflate_iff
end Kourovka1599.A5.PrimeActorFactor
