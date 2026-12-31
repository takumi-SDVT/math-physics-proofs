import Kourovka.Analytic.CircleSums
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Kourovka.Analytic
open MeasureTheory Set Filter Topology A17Local
open scoped BigOperators

def finiteWeightedProduct (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N M : ℕ) (α : ℝ) : ℂ :=
  e (-(N:ℝ)*α)*∏ i, ∑ n∈Finset.range (M+1), a i n*e ((c i:ℝ)*n*α)

def infiniteWeightedProduct (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N : ℕ) (α : ℝ) : ℂ :=
  e (-(N:ℝ)*α)*∏ i, ∑' n, a i n*e ((c i:ℝ)*n*α)

def weightedBox (M : ℕ) : Finset (Fin 5→ℕ) :=
  Fintype.piFinset (fun _ : Fin 5 => Finset.range (M+1))

def weightedValue (c : Fin 5→ℕ) (n : Fin 5→ℕ) : ℕ := ∑ i,c i*n i

def weightedCount (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N M : ℕ) : ℂ :=
  ∑ n∈weightedBox M, if weightedValue c n=N then ∏ i,a i (n i) else 0

theorem e_finset_sum {ι : Type*} (s : Finset ι) (f : ι→ℝ) :
    e (∑ i∈s,f i) = ∏ i∈s,e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,e_add,ih]

lemma weighted_phase (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N : ℕ)
    (n : Fin 5→ℕ) (α : ℝ) :
    e (-(N:ℝ)*α)*(∏ i,a i (n i)*e ((c i:ℝ)*n i*α)) =
      (∏ i,a i (n i))*e (((weightedValue c n:ℤ)-(N:ℤ):ℤ)*α) := by
  rw [Finset.prod_mul_distrib,← e_finset_sum]
  have hphase : ∑ i:Fin 5,(c i:ℝ)*n i*α = (weightedValue c n:ℝ)*α := by
    unfold weightedValue
    push_cast
    rw [Finset.sum_mul]
  rw [hphase,mul_left_comm,← e_add]
  congr 2
  push_cast
  ring

lemma finiteWeightedProduct_eq (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N M : ℕ) (α : ℝ) :
    finiteWeightedProduct c a N M α =
      ∑ n∈weightedBox M,(∏ i,a i (n i))*e (((weightedValue c n:ℤ)-(N:ℤ):ℤ)*α) := by
  unfold finiteWeightedProduct weightedBox
  rw [Finset.prod_univ_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact weighted_phase c a N n α

theorem finiteWeightedProduct_integral (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N M : ℕ) :
    (∫ α in Ioc (0:ℝ) 1, finiteWeightedProduct c a N M α)=weightedCount c a N M := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [finiteWeightedProduct_eq]
  rw [integral_sum_e]
  unfold weightedCount
  apply Finset.sum_congr rfl
  intro n _
  have h : (weightedValue c n:ℤ)-(N:ℤ)=0 ↔ weightedValue c n=N := by omega
  simp only [h]

theorem weightedCount_stable (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N M : ℕ)
    (hc : ∀ i,0<c i) (hM : N≤M) :
    weightedCount c a N M=weightedCount c a N N := by
  unfold weightedCount
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [weightedBox,Fintype.mem_piFinset,Finset.mem_range] at hn ⊢
    intro i; exact (hn i).trans_le (by omega)
  · intro n hn hnot
    by_cases he : weightedValue c n=N
    · exfalso
      apply hnot
      simp only [weightedBox,Fintype.mem_piFinset,Finset.mem_range]
      intro i
      have hh : c i*n i≤weightedValue c n := Finset.single_le_sum
        (fun j _ => Nat.zero_le (c j*n j)) (Finset.mem_univ i)
      have hmul : n i≤c i*n i := by
        have hp : 1≤c i := hc i
        simpa using Nat.mul_le_mul_right (n i) hp
      omega
    · simp [he]

theorem finiteWeightedProduct_cont (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N M : ℕ) :
    Continuous (finiteWeightedProduct c a N M) := by
  unfold finiteWeightedProduct
  exact (continuous_e.comp (continuous_const.mul continuous_id)).mul
    (continuous_finsetProd _ fun i _ => continuous_finsetSum _ fun n _ =>
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))

theorem finiteWeightedProduct_bound (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N M : ℕ)
    (ha : ∀ i,Summable fun n=>‖a i n‖) (α : ℝ) :
    ‖finiteWeightedProduct c a N M α‖≤∏ i,∑' n,‖a i n‖ := by
  unfold finiteWeightedProduct
  rw [norm_mul,norm_e,one_mul,norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
  intro i _
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul_e]
  exact (ha i).sum_le_tsum _ (fun n _=>norm_nonneg _)

theorem finiteWeightedProduct_limit (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N : ℕ)
    (ha : ∀ i,Summable fun n=>‖a i n‖) (α : ℝ) :
    Tendsto (fun M : ℕ=>finiteWeightedProduct c a N M α) atTop
      (𝓝 (infiniteWeightedProduct c a N α)) := by
  unfold finiteWeightedProduct infiniteWeightedProduct
  apply Tendsto.const_mul
  apply tendsto_finsetProd
  intro i _
  have hs : Summable fun n=>a i n*e ((c i:ℝ)*n*α) :=
    Summable.of_norm (by simpa only [norm_mul_e] using ha i)
  exact hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem infiniteWeightedProduct_integral (c : Fin 5→ℕ) (a : Fin 5→ℕ→ℂ) (N : ℕ)
    (hc : ∀ i,0<c i) (ha : ∀ i,Summable fun n=>‖a i n‖) :
    (∫ α in Ioc (0:ℝ) 1,infiniteWeightedProduct c a N α)=weightedCount c a N N := by
  let B : ℝ := ∏ i,∑' n,‖a i n‖
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc (0:ℝ) 1))
    (F := fun (M : ℕ) (α : ℝ) => finiteWeightedProduct c a N M α)
    (f := infiniteWeightedProduct c a N) (fun _ => B)
    (fun M => (finiteWeightedProduct_cont c a N M).aestronglyMeasurable)
    (integrable_const _)
    (fun M => Eventually.of_forall fun α => finiteWeightedProduct_bound c a N M ha α)
    (Eventually.of_forall (finiteWeightedProduct_limit c a N ha))
  have he : (fun M : ℕ=>∫ α in Ioc (0:ℝ) 1,finiteWeightedProduct c a N M α) =ᶠ[atTop]
      (fun _ : ℕ=>weightedCount c a N N) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [finiteWeightedProduct_integral,weightedCount_stable c a N M hc hM]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)

#print axioms infiniteWeightedProduct_integral
end Kourovka.Analytic
