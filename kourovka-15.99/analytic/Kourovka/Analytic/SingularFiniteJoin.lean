import Kourovka.Analytic.ReducedDenominator
import Kourovka.Analytic.LocalDensityBridge
import Mathlib.Data.Nat.GCD.BigOperators

/-! The actual G24 finite Fourier-divisor identity joined to G23 local
densities and the reduced-support theorem. -/
namespace Kourovka.Analytic.SingularFiniteJoin
open scoped BigOperators
open Kourovka.Analytic.FiniteFourier
open Kourovka.Analytic.ReducedDenominator
open Kourovka.Analytic.LocalDensity
open Kourovka.Analytic.LocalDensityBridge

theorem localCoeff_eq_reducedCoeff {m c A Q : ℕ} (hm : 0<m) (hQ : 0<Q) :
    localCoeff m c A Q = reducedCoeff A Q c m := by
  rw [localCoeff_eq_stdAddChar hm hQ]
  unfold reducedCoeff
  rw [dif_pos (reducedMod_pos hQ hm)]
  haveI : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
  have h : Nat.gcd (dMod m c Q) m = m := Nat.gcd_eq_right (dvd_dMod_left m c Q)
  have hset : apAllowed (dMod m c Q) (fun _ : Unit => m) () =
      Finset.univ.filter (fun r : ZMod (dMod m c Q) => IsUnit r ∧ Nat.ModEq m r.val 1) := by
    ext r
    rw [mem_apAllowed,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,h]
  change _ = (∑ r ∈ apAllowed (dMod m c Q) (fun _ : Unit => m) (),
     ZMod.stdAddChar ((reducedFreq A Q c m : ZMod (dMod m c Q))*r)) / _
  rw [hset,div_eq_mul_inv,mul_comm]
  rfl

theorem r12bCoeffProduct_eq {Q A : ℕ} (hQ : 0<Q) :
    (∏ i : Fin 5, localCoeff (r12bModuli i) (r12bCoeffs i) A Q) =
      r12CoeffProduct A Q := by
  apply Finset.prod_congr rfl
  intro i hi
  exact localCoeff_eq_reducedCoeff (r12_mod_pos i) hQ

theorem actual_support_two {A Q : ℕ} (hQ : 0<Q) (hA : A.Coprime Q) (h8 : 8 ∣ Q) :
    (∏ i : Fin 5, localCoeff (r12bModuli i) (r12bCoeffs i) A Q)=0 := by
  rw [r12bCoeffProduct_eq hQ,r12_prime_two_zero hQ hA h8]

theorem actual_support_three {A Q : ℕ} (hQ : 0<Q) (hA : A.Coprime Q) (h9 : 9 ∣ Q) :
    (∏ i : Fin 5, localCoeff (r12bModuli i) (r12bCoeffs i) A Q)=0 := by
  rw [r12bCoeffProduct_eq hQ,r12_prime_three_zero hQ hA h9]

theorem actual_support_ge5 {A Q p : ℕ} (hQ : 0<Q) (hA : A.Coprime Q)
    (hp : p.Prime) (h5 : 5≤p) (hsq : p^2∣Q) :
    (∏ i : Fin 5, localCoeff (r12bModuli i) (r12bCoeffs i) A Q)=0 := by
  rw [r12bCoeffProduct_eq hQ,r12_prime_ge5_zero hQ hA hp h5 hsq]

theorem normalizedFactor_mul {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a*b)]
    (hab : a.Coprime b) (N : ℤ) :
    normalizedFactor (a*b) N = normalizedFactor a N * normalizedFactor b N := by
  rw [← density_eq (q:=a*b) N, ap_density_crt hab]
  simp only [map_natCast,map_intCast,density_eq]

theorem localModulus_pos {p : ℕ} (hp : p.Prime) : 0 < localModulus p := by
  unfold localModulus
  split
  · decide
  · exact hp.pos

theorem localModulus_eq_pow (p : ℕ) : localModulus p = p^(if p=2 then 2 else 1) := by
  by_cases h : p=2
  · subst p; decide
  · simp [localModulus,h]

theorem localModulus_coprime {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p≠r) :
    (localModulus p).Coprime (localModulus r) := by
  rw [localModulus_eq_pow, localModulus_eq_pow]
  exact ((Nat.coprime_primes hp hr).mpr hne).pow _ _

noncomputable def finiteModulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, localModulus p

theorem finiteModulus_pos (S : Finset ℕ) (hS : ∀ p∈S,p.Prime) :
    0 < finiteModulus S := by
  unfold finiteModulus
  exact Finset.prod_pos (fun p hp => localModulus_pos (hS p hp))

theorem normalizedFactor_one (N : ℤ) : normalizedFactor 1 N = 1 := by
  have h : C 1 N = 1 := by
    rw [LocalDensity.C_eq_card]
    have hu : localSolutions 1 N = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro r
      apply LocalDensity.mem_localSolutions_iff_isUnit.mpr
      refine ⟨fun i => ?_,fun i => ?_,Subsingleton.elim _ _⟩
      · rw [Subsingleton.elim (r i) (1:ZMod 1)]
        exact isUnit_one
      · rw [Nat.gcd_one_left]
        exact Nat.modEq_one
    rw [hu]
    simp
  simp [normalizedFactor,h]

theorem finiteModulus_factor (S : Finset ℕ) (hS : ∀ p∈S,p.Prime) (N : ℤ) :
    normalizedFactor (finiteModulus S) N = ∏ p ∈ S, localFactor p N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [finiteModulus,normalizedFactor_one]
  | @insert p S hp ih =>
    have hprime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ r∈S,r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc : (localModulus p).Coprime (finiteModulus S) := by
      unfold finiteModulus
      exact Nat.Coprime.prod_right (fun r hr => localModulus_coprime hprime (hS' r hr)
        (fun he => hp (he ▸ hr)))
    haveI : NeZero (localModulus p) := ⟨(localModulus_pos hprime).ne'⟩
    haveI : NeZero (finiteModulus S) := ⟨(finiteModulus_pos S hS').ne'⟩
    haveI : NeZero (localModulus p * finiteModulus S) := ⟨Nat.mul_ne_zero (NeZero.out) (NeZero.out)⟩
    have he : finiteModulus (insert p S) = localModulus p * finiteModulus S := by
      unfold finiteModulus; rw [Finset.prod_insert hp]
    rw [he,normalizedFactor_mul hc,ih hS',Finset.prod_insert hp]
    rfl

theorem twelve_dvd_finiteModulus (S : Finset ℕ) (h2 : 2∈S) (h3 : 3∈S) :
    12 ∣ finiteModulus S := by
  have h4 : 4 ∣ finiteModulus S := by
    exact Finset.dvd_prod_of_mem (fun p => localModulus p) h2
  have h3' : 3 ∣ finiteModulus S := by
    exact Finset.dvd_prod_of_mem (fun p => localModulus p) h3
  exact (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd h4 h3'

noncomputable def partialSingular (M : ℕ) (N : ℤ) : ℂ :=
  ∑ Q ∈ M.divisors, ∑ A ∈ reducedNumerators Q,
    Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑N * ↑A / ↑Q)) *
      ∏ i, localCoeff (r12bModuli i) (r12bCoeffs i) A Q

theorem actual_finite_euler_identity (S : Finset ℕ) (hS : ∀ p ∈ S,p.Prime)
    (h2 : 2∈S) (h3 : 3∈S) (N : ℤ) :
    partialSingular (finiteModulus S) N = ((∏ p∈S,localFactor p N : ℚ) : ℂ) := by
  haveI : NeZero (finiteModulus S) := ⟨(finiteModulus_pos S hS).ne'⟩
  unfold partialSingular
  rw [finite_reduced_denominator_eq_density r12bModuli
    (fun i => (r12_mod_dvd12 i).trans (twelve_dvd_finiteModulus S h2 h3))]
  change ((density (apAllowed (finiteModulus S) LocalDensity.m)
    (fun i => (LocalDensity.c i : ZMod (finiteModulus S))) (N : ZMod (finiteModulus S)) : ℚ) : ℂ) = _
  rw [density_eq,finiteModulus_factor S hS]

#print axioms localCoeff_eq_reducedCoeff
#print axioms actual_support_two
#print axioms actual_support_three
#print axioms actual_support_ge5
#print axioms actual_finite_euler_identity
end Kourovka.Analytic.SingularFiniteJoin
