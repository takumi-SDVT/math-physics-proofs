import Kourovka.Analytic.SingularFiniteJoin

/-! The finite reduced-denominator sums along the directed family of
all finite supported prime sets converge to the actual real Euler product.
Absolute summability of the full denominator series is a separate step. -/
namespace Kourovka.Analytic.SingularNetLimit
open scoped BigOperators
open Filter Topology
open Kourovka.Analytic.SingularProduct
open Kourovka.Analytic.LocalDensity
open Kourovka.Analytic.LocalDensityBridge
open Kourovka.Analytic.SingularFiniteJoin

def basePrimes : Finset ℕ := {2,3,17,19}
def goodEmbedding : GoodPrime ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
def expand (s : Finset GoodPrime) : Finset ℕ := basePrimes ∪ s.map goodEmbedding

theorem all_expand_prime (s : Finset GoodPrime) : ∀ p∈expand s,p.Prime := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp|hp
  · simp only [basePrimes,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  · obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    exact r.property.1

theorem disjoint_base_good (s : Finset GoodPrime) :
    Disjoint basePrimes (s.map goodEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro p hp hgood
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hgood
  rcases r.property with ⟨hprime,h5,h17,h19⟩
  simp only [basePrimes,Finset.mem_insert,Finset.mem_singleton,goodEmbedding,
    Function.Embedding.coeFn_mk] at hp
  change r.val = 2 ∨ r.val = 3 ∨ r.val = 17 ∨ r.val = 19 at hp
  omega

theorem expand_prod (s : Finset GoodPrime) (N : ℤ) :
    ((∏ p∈expand s,localFactor p N : ℚ) : ℝ) =
      actualSpecialFactor N * ∏ p∈s,actualGoodFactor N p := by
  unfold expand
  rw [Finset.prod_union (disjoint_base_good s), Finset.prod_map]
  simp only [Rat.cast_mul, Rat.cast_prod]
  unfold actualSpecialFactor actualGoodFactor
  have hbase : (∏ p∈basePrimes, (localFactor p N : ℝ)) =
      (localFactor 2 N : ℝ) * (localFactor 3 N : ℝ) *
      (localFactor 17 N : ℝ) * (localFactor 19 N : ℝ) := by
    simp only [basePrimes,Finset.prod_insert (by decide : (2:ℕ)∉({3,17,19}:Finset ℕ)),
      Finset.prod_insert (by decide : (3:ℕ)∉({17,19}:Finset ℕ)),
      Finset.prod_insert (by decide : (17:ℕ)∉({19}:Finset ℕ)),
      Finset.prod_singleton]
    ring
  rw [hbase]
  rfl

theorem partial_eq_actual_product (s : Finset GoodPrime) (N : ℤ) :
    partialSingular (finiteModulus (expand s)) N =
      ((actualSpecialFactor N * ∏ p∈s,actualGoodFactor N p : ℝ) : ℂ) := by
  have h2 : 2∈expand s := Finset.mem_union_left _ (by decide)
  have h3 : 3∈expand s := Finset.mem_union_left _ (by decide)
  rw [actual_finite_euler_identity _ (all_expand_prime s) h2 h3]
  rw [← expand_prod s N]
  push_cast
  rfl

theorem actual_net_converges (N : ℤ) (hN : N ≡ 1499 [ZMOD 12]) :
    Tendsto (fun s : Finset GoodPrime => partialSingular (finiteModulus (expand s)) N)
      atTop (𝓝 ((actualSpecialFactor N * ∏' p, actualGoodFactor N p : ℝ) : ℂ)) ∧
      (9264/100000 : ℝ) < actualSpecialFactor N * ∏' p, actualGoodFactor N p := by
  obtain ⟨hm,hl⟩ := actual_local_product_limit N hN
  refine ⟨?_,hl⟩
  have ht := hm.hasProd
  change Tendsto (fun s : Finset GoodPrime => ∏ p∈s,actualGoodFactor N p)
    atTop (𝓝 (∏' p,actualGoodFactor N p)) at ht
  have ht' : Tendsto (fun s : Finset GoodPrime => actualSpecialFactor N *
    ∏ p∈s,actualGoodFactor N p) atTop
    (𝓝 (actualSpecialFactor N * ∏' p,actualGoodFactor N p)) := tendsto_const_nhds.mul ht
  have hc := (Complex.continuous_ofReal.tendsto _).comp ht'
  convert hc using 1
  ext s
  exact partial_eq_actual_product s N

#print axioms partial_eq_actual_product
#print axioms actual_net_converges
end Kourovka.Analytic.SingularNetLimit
