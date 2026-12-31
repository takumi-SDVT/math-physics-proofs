import Kourovka.Analytic.SingularFiniteJoin

namespace Kourovka.Analytic
open scoped BigOperators
theorem sum_divisors_mul_coprime {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b)
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ d ∈ (a*b).divisors, f d = ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, f (x*y) := by
  rw [← Finset.sum_product a.divisors b.divisors (fun z => f (z.1*z.2))]
  symm
  have hgcd (x y : ℕ) (hx : x∣a) (hy : y∣b) : Nat.gcd (x*y) a = x := by
    have hxy := (hc.of_dvd_left hx).of_dvd_right hy
    have hya := hc.symm.of_dvd_left hy
    rw [Nat.gcd_comm (x*y) a,hxy.gcd_mul a,Nat.gcd_eq_right hx,hya.symm.gcd_eq_one,mul_one]
  apply Finset.sum_bij (fun z _ => z.1*z.2)
  · intro z hz
    rcases Finset.mem_product.mp hz with ⟨hx,hy⟩
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy),
      (Nat.mul_pos ha hb).ne'⟩
  · intro z hz w hw hzw
    rcases Finset.mem_product.mp hz with ⟨hx,hy⟩
    rcases Finset.mem_product.mp hw with ⟨hx',hy'⟩
    have hz1 := hgcd _ _ (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy)
    have hw1 := hgcd _ _ (Nat.dvd_of_mem_divisors hx') (Nat.dvd_of_mem_divisors hy')
    rw [hzw,hw1] at hz1
    apply Prod.ext hz1.symm
    rw [← hz1] at hzw
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hx') hzw
  · intro d hd
    have hdiv := Nat.dvd_of_mem_divisors hd
    refine ⟨(d.gcd a,d.gcd b),Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,ha.ne'⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hb.ne'⟩⟩,
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr hdiv⟩
  · intro z hz
    rfl

#print axioms sum_divisors_mul_coprime
end Kourovka.Analytic
