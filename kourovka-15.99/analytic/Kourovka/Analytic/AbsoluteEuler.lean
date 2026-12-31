import Kourovka.Analytic.AbsoluteMass
import Kourovka.Analytic.DivisorSplit

namespace Kourovka.Analytic
open scoped BigOperators
open Kourovka.Analytic.SingularProduct
open Kourovka.Analytic.SingularFiniteJoin
open Kourovka.Analytic.SingularNetLimit
open Kourovka.Analytic.LocalDensity

noncomputable def goodProduct (s : Finset GoodPrime) : ℕ := ∏ p ∈ s, p.val

theorem goodProduct_pos (s : Finset GoodPrime) : 0<goodProduct s :=
    Finset.prod_pos (fun p _ => p.property.1.pos)

theorem goodPrime_coprime_base (p : GoodPrime) : p.val.Coprime 3876 := by
  have hp := p.property.1
  rcases p.property with ⟨hprime,h5,h17,h19⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have h' : p.val ∣ (2^2*3)*17*19 := h
  rcases hp.dvd_mul.mp h' with h'|h'
  · rcases hp.dvd_mul.mp h' with h'|h'
    · rcases hp.dvd_mul.mp h' with h'|h'
      · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h')
        omega
      · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h'
        omega
    · exact h17 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h')
  · exact h19 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp h')

theorem goodProduct_coprime_base (s : Finset GoodPrime) : (goodProduct s).Coprime 3876 :=
  Nat.Coprime.prod_left (fun p _ => goodPrime_coprime_base p)

theorem goodPrime_coprime_product {p : GoodPrime} {s : Finset GoodPrime} (hp : p∉s) :
    p.val.Coprime (goodProduct s) := by
  apply Nat.Coprime.prod_right
  intro r hr
  apply (Nat.coprime_primes p.property.1 r.property.1).mpr
  exact fun h => hp (Subtype.ext h ▸ hr)

theorem goodProduct_squarefree (s : Finset GoodPrime) : Squarefree (goodProduct s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [goodProduct]
  | @insert p s hp ih =>
    rw [goodProduct,Finset.prod_insert hp]
    exact (Nat.squarefree_mul (goodPrime_coprime_product hp)).mpr
      ⟨p.property.1.squarefree,ih⟩

theorem expanded_modulus_eq (s : Finset GoodPrime) :
    finiteModulus (expand s) = 3876 * goodProduct s := by
  unfold finiteModulus expand
  rw [Finset.prod_union (disjoint_base_good s),Finset.prod_map]
  have hb : (∏ p∈basePrimes, localModulus p) = 3876 := by decide
  rw [hb]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : p.val ≠ 2 := by have := p.property.2.1; omega
  change localModulus p.val = p.val
  simp [localModulus,hne]

def wMass (n : ℕ) : ℚ := 1 / (n.totient : ℚ)^4

theorem wMass_mul {a b : ℕ} (h : a.Coprime b) :
    wMass (a*b) = wMass a * wMass b := by
  simp [wMass,Nat.totient_mul h,mul_pow,mul_comm]

theorem good_divisor_sum (s : Finset GoodPrime) :
    ∑ n∈(goodProduct s).divisors, wMass n =
      ∏ p∈s, (1+(loss p.val : ℚ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [goodProduct,wMass]
  | @insert p s hp ih =>
    have hmul : goodProduct (insert p s) = p.val * goodProduct s := by
      unfold goodProduct; rw [Finset.prod_insert hp]
    rw [hmul,sum_divisors_mul_coprime p.property.1.pos (goodProduct_pos s) (goodPrime_coprime_product hp)]
    have he : (∑ x ∈ p.val.divisors, ∑ y ∈ (goodProduct s).divisors, wMass (x*y)) =
        (∑ x ∈ p.val.divisors, wMass x) * (∑ y ∈ (goodProduct s).divisors, wMass y) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact wMass_mul (((goodPrime_coprime_product hp).of_dvd_left (Nat.dvd_of_mem_divisors hx)).of_dvd_right
        (Nat.dvd_of_mem_divisors hy))
    have hdivs : p.val.divisors = {1,p.val} := by
      ext d
      rw [Nat.mem_divisors]
      simp [Nat.dvd_prime p.property.1,p.property.1.ne_zero]
    rw [he,ih,Finset.prod_insert hp,hdivs]
    rw [Finset.sum_insert (by simp [p.property.1.ne_one.symm]),Finset.sum_singleton]
    simp [wMass,loss,Nat.totient_prime p.property.1]

theorem finite_absolute_euler (s : Finset GoodPrime) :
    ∑ Q∈(finiteModulus (expand s)).divisors, absoluteMass Q =
      (3/32 : ℚ)*(17/16)*(19/18) * ∏ p∈s, (1+(loss p.val : ℚ)) := by
  rw [expanded_modulus_eq,sum_divisors_mul_coprime (by decide : 0<3876) (goodProduct_pos s)
      (goodProduct_coprime_base s).symm]
  have he : (∑ x ∈ (3876:ℕ).divisors, ∑ y ∈ (goodProduct s).divisors, absoluteMass (x*y)) =
      (∑ x ∈ (3876:ℕ).divisors, absoluteMass x) * (∑ y ∈ (goodProduct s).divisors,wMass y) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    have hxd := Nat.dvd_of_mem_divisors hx
    have hyd := Nat.dvd_of_mem_divisors hy
    have hc := (goodProduct_coprime_base s).of_dvd_left hyd
    rw [mass_mul_good (Nat.pos_of_mem_divisors hx) (Nat.pos_of_mem_divisors hy)
      (hc.symm.of_dvd_left hxd) hc ((goodProduct_squarefree s).squarefree_of_dvd hyd)]
    simp [wMass,div_eq_mul_inv]
  rw [he,base_mass,good_divisor_sum]

#print axioms finite_absolute_euler
end Kourovka.Analytic
