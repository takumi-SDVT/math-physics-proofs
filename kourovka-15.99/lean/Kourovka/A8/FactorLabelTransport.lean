import Kourovka.A8.FactorSupport

/-! The exact bridge from simple factor orbits to unit-coordinate labels
on their prescribed supports. A common actor unit affects all active
coordinates; a Frobenius shift is shared within a single factor. -/
noncomputable section
namespace Kourovka.A8.FactorLabelTransport

open Kourovka1599.RootCoordinates FactorSupport
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p : I → ℕ} {A R : ℕ} [NeZero A] [Fact R.Prime]
variable (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hA : A = ∏ i, p i)

abbrev Labels := ∀ i, (ZMod (p i))ˣ

def coord (S : Finset I) (v : Labels (p:=p)) : ZMod A :=
  (crtRingEquiv hp hinj hA).symm (fun i => if i∈S then (v i : ZMod (p i)) else 0)

@[simp] theorem coord_apply (S : Finset I) (v : Labels (p:=p)) (i : I) :
    primeCoord hA i (coord hp hinj hA S v) =
      if i∈S then (v i : ZMod (p i)) else 0 :=
  primeCoord_crtRingEquiv_symm hp hinj hA _ i

theorem coord_support (S : Finset I) (v : Labels (p:=p)) :
    activeSupport hA (coord hp hinj hA S v) = S := by
  ext i
  haveI : Fact (p i).Prime := ⟨hp i⟩
  by_cases h : i∈S <;> simp [activeSupport, h]

/-- Every residue with exact support S is represented by active units
and arbitrary dummy inactive units. -/
theorem coord_surj_support (S : Finset I) (t : ZMod A) (ht : activeSupport hA t = S) :
    ∃ v : Labels (p:=p), coord hp hinj hA S v = t := by
  classical
  have nz (i : I) (hi : i∈S) : primeCoord hA i t ≠ 0 := by
    have : i∈activeSupport hA t := ht.symm ▸ hi
    simpa [activeSupport] using this
  let v : Labels (p:=p) := fun i =>
    if hi : i∈S then
      letI : Fact (p i).Prime := ⟨hp i⟩
      Units.mk0 (primeCoord hA i t) (nz i hi)
    else 1
  refine ⟨v, (eq_iff_forall_primeCoord hp hinj hA _ _).mpr ?_⟩
  intro i
  rw [coord_apply]
  by_cases hi : i∈S
  · simp [v,hi]
  · have hzero : primeCoord hA i t = 0 := by
      by_contra h
      apply hi
      rw [← ht]
      simp [activeSupport,h]
    simp [hi,hzero]

/-- Every coordinatewise actor multiplier is one actual unit of ZMod A. -/
def actorUnit (v : Labels (p:=p)) : (ZMod A)ˣ := by
  let e := crtRingEquiv hp hinj hA
  refine ⟨e.symm (fun i => (v i : ZMod (p i))),
    e.symm (fun i => ((v i)⁻¹ : (ZMod (p i))ˣ)), ?_, ?_⟩
  · apply e.injective
    rw [map_mul,map_one,e.apply_symm_apply,e.apply_symm_apply]
    funext i
    simp
  · apply e.injective
    rw [map_mul,map_one,e.apply_symm_apply,e.apply_symm_apply]
    funext i
    simp

@[simp] theorem actorUnit_apply (v : Labels (p:=p)) (i : I) :
    primeCoord hA i (actorUnit hp hinj hA v : ZMod A) = (v i : ZMod (p i)) :=
  primeCoord_crtRingEquiv_symm hp hinj hA _ i

def unitLabels (u : (ZMod A)ˣ) : Labels (p:=p) :=
  fun i => Units.map (primeCoord hA i).toMonoidHom u

@[simp] theorem unitLabels_apply (u : (ZMod A)ˣ) (i : I) :
    ((unitLabels hA u i : (ZMod (p i))ˣ) : ZMod (p i)) = primeCoord hA i (u : ZMod A) := rfl

theorem actorUnit_unitLabels (u : (ZMod A)ˣ) :
    actorUnit hp hinj hA (unitLabels hA u) = u := by
  apply Units.ext
  apply (eq_iff_forall_primeCoord hp hinj hA _ _).mpr
  intro i
  rw [actorUnit_apply,unitLabels_apply]

variable (hcop : Nat.Coprime R A) {ζ : SplitField R A} (hζ : IsPrimitiveRoot ζ A)

theorem factor_support (S : Finset I) (v : Labels (p:=p)) :
    factorSupport hcop hp hA (factorOfCoord hζ (coord hp hinj hA S v)) = S := by
  rw [factorSupport_factorOfCoord,coord_support]

theorem factor_surj_support (S : Finset I) (f : FactorDivisor R A)
    (hf : factorSupport hcop hp hA f = S) :
    ∃ v : Labels (p:=p), factorOfCoord hζ (coord hp hinj hA S v) = f := by
  obtain ⟨t,rfl⟩ := factorOfCoord_surjective hcop hζ f
  rw [factorSupport_factorOfCoord] at hf
  obtain ⟨v,hv⟩ := coord_surj_support hp hinj hA S t hf
  exact ⟨v,by rw [hv]⟩

def step (i : I) : (ZMod (p i))ˣ :=
  ((ZMod.isUnit_iff_coprime R (p i)).mpr
    (hcop.coprime_dvd_right (hA ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i)))).unit

@[simp] theorem step_apply (i : I) : (step (p:=p) hA hcop i : ZMod (p i)) = R :=
  IsUnit.unit_spec _

include hcop in
theorem factorOfCoord_eq_iff (s t : ZMod A) :
    factorOfCoord hζ s = factorOfCoord hζ t ↔ frobRel R A s t := by
  constructor
  · intro he
    have hq : Quotient.mk (frobSetoid R A hcop) s =
        Quotient.mk (frobSetoid R A hcop) t :=
      (rootFactorEquiv hcop hζ).injective he
    exact @Quotient.exact _ (frobSetoid R A hcop) s t hq
  · intro h
    exact congrArg (rootFactorEquiv hcop hζ) (@Quotient.sound _ (frobSetoid R A hcop) s t h)

/-- This is the exact active-label relation: one common actor multiplier,
one simultaneous Frobenius shift in this factor. -/
theorem factor_power_iff (S : Finset I) (b v w : Labels (p:=p)) :
    factorPow (actorUnit hp hinj hA b : ZMod A)
        (factorOfCoord hζ (coord hp hinj hA S v)) =
      factorOfCoord hζ (coord hp hinj hA S w) ↔
      ∃ k : ℕ, ∀ i∈S, w i = b i * (step hA hcop i)^k * v i := by
  have hpw : factorPow (actorUnit hp hinj hA b : ZMod A)
        (factorOfCoord hζ (coord hp hinj hA S v)) =
      factorOfCoord hζ ((actorUnit hp hinj hA b : ZMod A) * coord hp hinj hA S v) :=
    (rootFactorEquiv_frobOrbitPow hcop hζ _ (Quotient.mk _ _)).symm
  rw [hpw, factorOfCoord_eq_iff hcop hζ,
    frobRel_iff_simultaneous_primeCoord hp hinj hA]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,fun i hi => ?_⟩
    apply Units.ext
    have hh := hk i
    simp only [map_mul,map_pow,actorUnit_apply,coord_apply,if_pos hi] at hh
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,step_apply]
    rw [hh]
    ac_rfl
  · rintro ⟨k,hk⟩
    refine ⟨k,fun i => ?_⟩
    by_cases hi : i∈S
    · have hh := congrArg (fun z : (ZMod (p i))ˣ => (z : ZMod (p i))) (hk i hi)
      simp only [Units.val_mul,Units.val_pow_eq_pow_val,step_apply] at hh
      simp only [map_mul,actorUnit_apply,coord_apply,if_pos hi]
      rw [hh]
      ac_rfl
    · simp [map_mul,hi]

#print axioms coord_support
#print axioms coord_surj_support
#print axioms actorUnit_unitLabels
#print axioms factor_surj_support
#print axioms factor_power_iff
end Kourovka.A8.FactorLabelTransport
