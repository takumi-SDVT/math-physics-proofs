import Kourovka.Analytic.SingularNetLimit
import Kourovka.Analytic.SingularSupportCofinal

/-! Identification of the actual denominator series once summability is supplied.
The omitted terms are identically zero, not merely small. -/
namespace Kourovka.Analytic.SingularIdentification
open scoped BigOperators
open Filter Topology
open Kourovka.Analytic.SingularProduct
open Kourovka.Analytic.LocalDensityBridge
open Kourovka.Analytic.SingularFiniteJoin
open Kourovka.Analytic.SingularNetLimit
open Kourovka.Analytic.SingularSupportCofinal

noncomputable def supportDivisors (N : ℤ) (s : Finset GoodPrime) :
    Finset (Function.support (fun Q => singularTerm Q N)) := by
  classical
  exact (finiteModulus (expand s)).divisors.subtype
    (fun Q => Q ∈ Function.support (fun Q => singularTerm Q N))

theorem supportDivisors_cofinal (N : ℤ) :
    Tendsto (supportDivisors N) atTop atTop := by
  classical
  apply Filter.tendsto_atTop.mpr
  intro t
  let P := t.biUnion (fun Q => Q.val.primeFactors)
  let s₀ : Finset GoodPrime := P.subtype (fun p : ℕ => p.Prime ∧ 5≤p ∧ p≠17 ∧ p≠19)
  apply Filter.eventually_atTop.mpr
  refine ⟨s₀,?_⟩
  intro s hs Q hQ
  rw [supportDivisors,Finset.mem_subtype,Nat.mem_divisors]
  refine ⟨nonzero_term_dvd_modulus (expand s) (all_expand_prime s) Q.property ?_,
    (finiteModulus_pos _ (all_expand_prime s)).ne'⟩
  intro p hp hpd
  by_cases hb : p ∈ basePrimes
  · exact Finset.mem_union_left _ hb
  · have hnot : p≠2 ∧ p≠3 ∧ p≠17 ∧ p≠19 := by
      simpa [basePrimes] using hb
    have h4 : p≠4 := fun h => by subst p; exact absurd hp (by decide)
    have h5 : 5≤p := by have := hp.two_le; omega
    let r : GoodPrime := ⟨p,hp,h5,hnot.2.2.1,hnot.2.2.2⟩
    have hmem : r ∈ s₀ := by
      change (⟨p,hp,h5,hnot.2.2.1,hnot.2.2.2⟩ : {p : ℕ // p.Prime ∧ 5≤p ∧ p≠17 ∧ p≠19}) ∈ P.subtype _
      rw [Finset.mem_subtype,Finset.mem_biUnion]
      refine ⟨Q,hQ,Nat.mem_primeFactors.mpr ⟨hp,hpd,?_⟩⟩
      intro hz
      exact Q.property (hz ▸ term_zero_zero N)
    apply Finset.mem_union_right _
    exact Finset.mem_map.mpr ⟨r,hs hmem,rfl⟩

theorem supportDivisors_sum (N : ℤ) (s : Finset GoodPrime) :
    (∑ Q ∈ supportDivisors N s, singularTerm Q.val N) =
      partialSingular (finiteModulus (expand s)) N := by
  classical
  let D := (finiteModulus (expand s)).divisors
  let f : ℕ → ℂ := fun Q => singularTerm Q N
  have h : (∑ Q ∈ supportDivisors N s, f Q.val) = ∑ Q ∈ D.filter (fun Q => f Q ≠ 0), f Q := by
    apply Finset.sum_bij (fun Q _ => Q.val)
    · intro Q hQ
      exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hQ,Q.property⟩
    · intro a ha b hb hab
      exact Subtype.ext hab
    · intro Q hQ
      obtain ⟨hD,hn⟩ := Finset.mem_filter.mp hQ
      exact ⟨⟨Q,hn⟩,Finset.mem_subtype.mpr hD,rfl⟩
    · intro Q hQ
      rfl
  change (∑ Q ∈ supportDivisors N s, f Q.val) = ∑ Q ∈ D, f Q
  rw [h]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro Q hQ hn
  exact not_not.mp (fun h => hn (Finset.mem_filter.mpr ⟨hQ,h⟩))

theorem actual_series_identification (N : ℤ) (hN : N ≡ 1499 [ZMOD 12])
    (hs : Summable (fun Q => singularTerm Q N)) :
    (∑' Q, singularTerm Q N) =
      ((actualSpecialFactor N * ∏' p, actualGoodFactor N p : ℝ) : ℂ) := by
  have h := hasSum_subtype_support.mpr hs.hasSum
  change Tendsto (fun s : Finset (Function.support (fun Q => singularTerm Q N)) =>
    ∑ Q ∈ s, singularTerm Q.val N) atTop (𝓝 (∑' Q, singularTerm Q N)) at h
  have hc := h.comp (supportDivisors_cofinal N)
  have hh : Tendsto (fun s : Finset GoodPrime => partialSingular (finiteModulus (expand s)) N)
      atTop (𝓝 (∑' Q, singularTerm Q N)) := by
    convert hc using 1
    ext s
    exact (supportDivisors_sum N s).symm
  exact tendsto_nhds_unique hh (actual_net_converges N hN).1

#print axioms supportDivisors_cofinal
#print axioms supportDivisors_sum
#print axioms actual_series_identification
end Kourovka.Analytic.SingularIdentification
