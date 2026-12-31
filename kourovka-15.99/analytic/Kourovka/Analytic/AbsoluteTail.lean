import Kourovka.Analytic.AbsoluteEuler
import Kourovka.Analytic.AbsoluteProductBound
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Kourovka.Analytic
open scoped BigOperators
open Kourovka.Analytic.SingularProduct
open Kourovka.Analytic.SingularFiniteJoin
open Kourovka.Analytic.SingularNetLimit
open Kourovka.Analytic.SingularSupportCofinal
open Kourovka.Analytic.ReducedDenominator

def cutoffPrimes (K : ℕ) : Finset ℕ :=
  (Finset.range (K+1)).filter (fun p => p.Prime ∧ 5≤p ∧ p≠17 ∧ p≠19)

def absoluteUpper (K : ℕ) : ℚ :=
  (3/32 : ℚ)*(17/16)*(19/18) *
      (∏ p∈cutoffPrimes K, (1+loss p)) / (1-telescoper (K-1))

theorem telescoper_lt_one (K : ℕ) (hK : 3≤K) : telescoper (K-1) < 1 := by
  unfold telescoper
  have h : (2:ℚ) ≤ ((K-1:ℕ):ℚ) := by exact_mod_cast (show 2≤K-1 by omega)
  apply (div_lt_iff₀ (by positivity : 0 < 3*((K-1:ℕ):ℚ)^3)).mpr
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) h 3]

theorem finite_absolute_upper (s : Finset GoodPrime) (K : ℕ) (hK : 3≤K) :
    ∑ Q∈(finiteModulus (expand s)).divisors, absoluteMass Q ≤ absoluteUpper K := by
  classical
  rw [finite_absolute_euler]
  let S := s.map goodEmbedding
  let a := S.filter (fun p => p≤K)
  let b := S.filter (fun p => K<p)
  have ha : a⊆cutoffPrimes K := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hS,hpK⟩
    rcases Finset.mem_map.mp hS with ⟨r,hr,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),r.property⟩
  have hab : a∪b=S := by
    ext p; simp only [a,b,Finset.mem_union,Finset.mem_filter]
    by_cases hp : p≤K
    · simp [hp,not_lt_of_ge hp]
    · simp [hp,lt_of_not_ge hp]
  have hdis : Disjoint a b := Finset.disjoint_left.mpr (fun p hp hq =>
    (not_lt_of_ge (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hq).2)
  have hprodA : (∏ p∈a, (1+loss p)) ≤ ∏ p∈cutoffPrimes K,(1+loss p) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ ha (fun p _ => by linarith [loss_nonneg p])
      (fun p _ _ => by linarith [loss_nonneg p])
  have hsum : ∑ p∈b, loss p ≤ telescoper (K-1) :=
    tail_finset_from K hK (fun p hp => (Finset.mem_filter.mp hp).2)
  have hlt := hsum.trans_lt (telescoper_lt_one K hK)
  have hprodB := prod_one_add_le_inv loss (s:=b) (fun p _ => loss_nonneg p) hlt
  have hprodB' : (∏ p∈b, (1+loss p)) ≤ (1-telescoper (K-1))⁻¹ := by
    apply hprodB.trans
    exact inv_anti₀ (by linarith [telescoper_lt_one K hK]) (by linarith)
  have hSprod : (∏ p∈s, (1+loss p.val)) = ∏ p∈S,(1+loss p) := by
    rw [Finset.prod_map]; rfl
  rw [hSprod,← hab,Finset.prod_union hdis]
  unfold absoluteUpper
  have hmul := mul_le_mul hprodA hprodB'
      (Finset.prod_nonneg (fun p _ => by linarith [loss_nonneg p]))
      ((Finset.prod_nonneg (s:=a) (f:=fun p => 1+loss p) (fun p _ => by linarith [loss_nonneg p])).trans hprodA)
  have hc : 0 ≤ (3/32 : ℚ)*(17/16)*(19/18) := by norm_num
  simpa only [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left hmul hc

theorem absoluteMass_sum_le (t : Finset ℕ) (K : ℕ) (hK : 3≤K) :
    ∑ Q∈t, absoluteMass Q ≤ absoluteUpper K := by
  classical
  let P := t.biUnion Nat.primeFactors
  let s : Finset GoodPrime := P.subtype (fun p : ℕ => p.Prime ∧ 5≤p ∧ p≠17 ∧ p≠19)
  let u := t.filter (fun Q => absoluteMass Q ≠ 0)
  have hu : u ⊆ (finiteModulus (expand s)).divisors := by
    intro Q hQ
    have hh := Finset.mem_filter.mp hQ
    apply Nat.mem_divisors.mpr
    refine ⟨mass_nonzero_dvd_modulus _ (all_expand_prime s) hh.2 ?_,
      (finiteModulus_pos _ (all_expand_prime s)).ne'⟩
    intro p hp hpd
    by_cases hb : p∈basePrimes
    · exact Finset.mem_union_left _ hb
    · have hnot : p≠2 ∧ p≠3 ∧ p≠17 ∧ p≠19 := by simpa [basePrimes] using hb
      have h4 : p≠4 := fun h => by subst p; exact absurd hp (by decide)
      have h5 : 5≤p := by have := hp.two_le; omega
      let r : GoodPrime := ⟨p,hp,h5,hnot.2.2.1,hnot.2.2.2⟩
      have hmem : r∈s := by
        change (⟨p,hp,h5,hnot.2.2.1,hnot.2.2.2⟩ : {p : ℕ // p.Prime ∧ 5≤p ∧ p≠17 ∧ p≠19}) ∈ P.subtype _
        rw [Finset.mem_subtype,Finset.mem_biUnion]
        refine ⟨Q,hh.1,Nat.mem_primeFactors.mpr ⟨hp,hpd,?_⟩⟩
        intro hz
        exact hh.2 (hz ▸ (by simp [absoluteMass]))
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨r,hmem,rfl⟩)
  have hfilter : (∑ Q∈u, absoluteMass Q) = ∑ Q∈t, absoluteMass Q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro Q hQ hnot
    exact not_not.mp fun hn => hnot (Finset.mem_filter.mpr ⟨hQ,hn⟩)
  rw [← hfilter]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hu (fun Q _ _ => mass_nonneg Q)).trans
    (finite_absolute_upper s K hK)

theorem absoluteMass_tsum_upper (K : ℕ) (hK : 3≤K) :
    (∑' Q, (absoluteMass Q : ℝ)) ≤ (absoluteUpper K : ℝ) := by
  apply Real.tsum_le_of_sum_le
  · intro Q
    change (0:ℝ) ≤ (absoluteMass Q : ℝ)
    exact_mod_cast mass_nonneg Q
  · intro t
    exact_mod_cast absoluteMass_sum_le t K hK

theorem absoluteMass_tail_upper (D : Finset ℕ) (K : ℕ) (hK : 3≤K) :
    (∑' Q, if Q∈D then 0 else (absoluteMass Q : ℝ)) ≤
      (absoluteUpper K - ∑ Q∈D, absoluteMass Q : ℚ) := by
  classical
  apply Real.tsum_le_of_sum_le
  · intro Q
    change (0:ℝ) ≤ if Q∈D then 0 else (absoluteMass Q : ℝ)
    split_ifs
    · exact le_rfl
    · exact_mod_cast mass_nonneg Q
  · intro t
    let u := t.filter (fun Q => Q∉D)
    have hsum : (∑ Q∈t, if Q∈D then 0 else (absoluteMass Q : ℝ)) =
        ∑ Q∈u, (absoluteMass Q : ℝ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl
      intro Q hQ; by_cases h : Q∈D <;> simp [h]
    have hdis : Disjoint D u := Finset.disjoint_left.mpr (fun Q hQ hu => (Finset.mem_filter.mp hu).2 hQ)
    have hu := absoluteMass_sum_le (D∪u) K hK
    rw [Finset.sum_union hdis] at hu
    rw [hsum,← Rat.cast_sum]
    exact_mod_cast (by linarith : (∑ Q∈u, absoluteMass Q) ≤ absoluteUpper K - ∑ Q∈D,absoluteMass Q)

#print axioms finite_absolute_upper
#print axioms absoluteMass_tsum_upper
#print axioms absoluteMass_tail_upper
end Kourovka.Analytic
