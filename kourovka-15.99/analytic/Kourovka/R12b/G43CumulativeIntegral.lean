import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# G43: Cumulative-Measure-to-Weighted-Integral Lemma (R12b §5)

Generic rigorous upper bound for `∫ r, E r ∂μ` where:
- `μ` is an arbitrary finite positive Borel measure on `ℝ` supported on `[r0, ∞)`,
  with `r0 > 0` and `410 * r0 ≥ 1` (in R12b §5, `r0 = 300000`);
- `μ.real (Set.Iic s) ≤ L(s) = κ * (Real.log (410 * s) + 2)` for all `s ≥ r0`, with `κ ≥ 0`;
- `E : ℝ → ℝ` is measurable, nonnegative, antitone on `[r0, ∞)`, and satisfies the tail decay
  `E r ≤ E s * (s / r) ^ a` for `r ≥ s ≥ R0` (in R12b §5, `a = 3 / 5 = 0.6`);
- `r : ℕ → ℝ` (or `Fin (m + 1) → ℝ`) is any strictly increasing mesh with `r 0 = r0` and `r m ≥ R0`.

Atoms at endpoints (including `r0`, interior mesh points, and `r m`) are handled exactly via
closed sublevel sets `Set.Iic`.

## Proof architecture
1. Finite-measure boundedness (`0 ≤ E x ≤ E r0` on `[r0, ∞)`) gives `Integrable E μ`.
2. Pointwise majorant on `[r0, ∞)`:
   `E x ≤ ∑_{i=0}^{m-1} (E(r_i) - E(r_{i+1})) · 1_{Iic r_{i+1}}(x) + E(r_m) · min(1, (r_m / x)^a)`.
3. Tail kernel representation for `x > 0, r_m > 0, a > 0`:
   `min(1, (r_m / x)^a) = ∫_{s > r_m} 1_{Iic s}(x) · a r_m^a s^{-a-1} ds`.
4. Tonelli (`lintegral_lintegral_swap`) in `ENNReal`, cumulative bound on `μ (Iic s)`, and
   exact improper integral `∫_{s > r_m} L(s) · a r_m^a s^{-a-1} ds = L(r_m) + κ / a`.
5. Exact finite telescope:
   `∑_{i=0}^{m-1} (E(r_i) - E(r_{i+1})) L(r_{i+1}) + E(r_m) L(r_m)
     = E(r_0) L(r_0) + ∑_{i=0}^{m-1} E(r_i) (L(r_{i+1}) - L(r_i))`.
-/

namespace Kourovka.R12b.G43

open MeasureTheory Filter Set BigOperators
open scoped Topology ENNReal

/-- The R12b §5 cumulative measure envelope `L(s) = κ * (log (410 * s) + 2)`. -/
noncomputable def cumulativeL (κ s : ℝ) : ℝ :=
  κ * (Real.log (410 * s) + 2)

lemma cumulativeL_nonneg {κ r0 s : ℝ} (hκ : 0 ≤ κ) (h410 : 1 ≤ 410 * r0) (hs : r0 ≤ s) :
    0 ≤ cumulativeL κ s := by
  unfold cumulativeL
  have h1 : 1 ≤ 410 * s := by linarith
  have hlog : 0 ≤ Real.log (410 * s) := Real.log_nonneg h1
  exact mul_nonneg hκ (by linarith)

lemma cumulativeL_mono {κ r0 s t : ℝ} (hκ : 0 ≤ κ) (hr0 : 0 < r0) (hs : r0 ≤ s) (hst : s ≤ t) :
    cumulativeL κ s ≤ cumulativeL κ t := by
  unfold cumulativeL
  have hs_pos : 0 < 410 * s := by linarith
  have hlog : Real.log (410 * s) ≤ Real.log (410 * t) :=
    Real.log_le_log hs_pos (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hκ

/-- Finite-measure boundedness yields integrability of a measurable, nonnegative, antitone function
on `[r0, ∞)` when `μ` is supported on `[r0, ∞)`. -/
theorem integrable_of_antitoneOn_Ici
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {r0 : ℝ} (hsupp : μ (Iio r0) = 0)
    {E : ℝ → ℝ} (hE_meas : Measurable E)
    (hE_nonneg : ∀ x, r0 ≤ x → 0 ≤ E x)
    (hE_anti : AntitoneOn E (Ici r0)) :
    Integrable E μ := by
  have hae : ∀ᵐ x ∂μ, r0 ≤ x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ r0 ≤ x} = Iio r0 := by ext x; simp
    rw [this]
    exact hsupp
  refine Integrable.mono' (integrable_const (E r0)) hE_meas.aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (hE_nonneg x hx)]
  exact hE_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx

/-- Strict monotonicity of the mesh `r` on `{0, ..., m}`. -/
lemma mesh_strict_lt {m : ℕ} {r : ℕ → ℝ} (h : ∀ i < m, r i < r (i + 1)) :
    ∀ {i j}, i < j → j ≤ m → r i < r j := by
  intro i j hij hjm
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hik : i = k
    · subst hik
      exact h i (by omega)
    · have hlt : i < k := by omega
      exact lt_trans (ih hlt (by omega)) (h k (by omega))

lemma mesh_mono_le {m : ℕ} {r : ℕ → ℝ} (h : ∀ i < m, r i < r (i + 1)) :
    ∀ {i j}, i ≤ j → j ≤ m → r i ≤ r j := by
  intro i j hij hjm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (mesh_strict_lt h hlt hjm)

/-- Exact finite summation-by-parts (telescope) identity. -/
lemma finite_telescope (m : ℕ) (e l : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, (e i - e (i + 1)) * l (i + 1)) + e m * l m =
      e 0 * l 0 + ∑ i ∈ Finset.range m, e i * (l (i + 1) - l i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Pointwise majorant on `[r0, ∞)` using closed sublevel sets `Iic (r (i + 1))` and the
power-law tail `min 1 ((r m / x) ^ a)`. Handles atoms at `r0`, interior mesh points, and `r m`. -/
lemma pointwise_majorant
    {r0 R0 a : ℝ} (hr0 : 0 < r0) (ha : 0 < a)
    {E : ℝ → ℝ} (hE_anti : AntitoneOn E (Ici r0))
    (hE_tail : ∀ ⦃s x⦄, R0 ≤ s → s ≤ x → E x ≤ E s * (s / x) ^ a)
    {m : ℕ} {r : ℕ → ℝ}
    (hr0_eq : r 0 = r0)
    (hr_strict : ∀ i < m, r i < r (i + 1))
    (hrm_ge : R0 ≤ r m)
    {x : ℝ} (hx : r0 ≤ x) :
    E x ≤ (∑ i ∈ Finset.range m, (E (r i) - E (r (i + 1))) * (Iic (r (i + 1))).indicator 1 x)
        + E (r m) * min 1 ((r m / x) ^ a) := by
  have hrm_ge_r0 : r0 ≤ r m := by
    rw [← hr0_eq]
    exact mesh_mono_le hr_strict (Nat.zero_le m) le_rfl
  have hx_pos : 0 < x := lt_of_lt_of_le hr0 hx
  have hrm_pos : 0 < r m := lt_of_lt_of_le hr0 hrm_ge_r0
  by_cases hxm : x ≤ r m
  · -- Case 1: `r0 ≤ x ≤ r m`. Here `min 1 ((r m / x) ^ a) = 1`.
    have hmin1 : min 1 ((r m / x) ^ a) = 1 := by
      apply min_eq_left
      have h1 : 1 ≤ r m / x := (one_le_div hx_pos).2 hxm
      exact Real.one_le_rpow h1 (le_of_lt ha)
    rw [hmin1, mul_one]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hr0_eq] at hxm ⊢
      have hx_eq : x = r0 := le_antisymm hxm hx
      rw [hx_eq]
    · -- `m ≥ 1`: pick the smallest `k < m` with `x ≤ r (k + 1)`.
      have hex : ∃ k, k < m ∧ x ≤ r (k + 1) := by
        refine ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos, ?_⟩
        rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
      classical
      let k := Nat.find hex
      have hk_spec : k < m ∧ x ≤ r (k + 1) := Nat.find_spec hex
      have hk_lt : k < m := hk_spec.1
      have hxk1 : x ≤ r (k + 1) := hk_spec.2
      have hrk_le_x : r k ≤ x := by
        by_cases hk0 : k = 0
        · rw [hk0, hr0_eq]; exact hx
        · have hnot : ¬ (k - 1 < m ∧ x ≤ r (k - 1 + 1)) :=
            Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
          have hk1_lt : k - 1 < m := by omega
          have hnot_le : ¬ x ≤ r k := by
            intro hle
            apply hnot
            refine ⟨hk1_lt, ?_⟩
            rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)]
          exact le_of_lt (lt_of_not_ge hnot_le)
      have hsum_eq :
          (∑ i ∈ Finset.range m, (E (r i) - E (r (i + 1))) * (Iic (r (i + 1))).indicator 1 x) =
            ∑ i ∈ Finset.Ico k m, (E (r i) - E (r (i + 1))) := by
        have hsub : Finset.Ico k m ⊆ Finset.range m := by
          intro i hi
          rw [Finset.mem_Ico] at hi
          exact Finset.mem_range.2 hi.2
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          have hxi : x ∈ Iic (r (i + 1)) :=
            le_trans hxk1 (mesh_mono_le hr_strict (Nat.add_le_add_right hi.1 1) hi.2)
          rw [Set.indicator_of_mem hxi, Pi.one_apply, mul_one]
        · intro i hi hni
          rw [Finset.mem_range] at hi
          rw [Finset.mem_Ico] at hni
          have hik : i < k := by omega
          have hi1_le_k : i + 1 ≤ k := hik
          have hri1_lt_x : r (i + 1) < x := by
            have hk_pos : 0 < k := by omega
            have hnot : ¬ (k - 1 < m ∧ x ≤ r (k - 1 + 1)) :=
              Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
            have hrk_lt_x : r k < x := by
              by_contra hle
              apply hnot
              refine ⟨by omega, ?_⟩
              rw [Nat.sub_add_cancel hk_pos]
              exact le_of_not_gt hle
            exact lt_of_le_of_lt (mesh_mono_le hr_strict hi1_le_k (le_of_lt hk_lt)) hrk_lt_x
          have hnot_mem : x ∉ Iic (r (i + 1)) := not_le.2 hri1_lt_x
          rw [Set.indicator_of_notMem hnot_mem, mul_zero]
      have htel : (∑ i ∈ Finset.Ico k m, (E (r i) - E (r (i + 1)))) + E (r m) = E (r k) := by
        have h1 : ∀ n, k ≤ n → ∑ i ∈ Finset.Ico k n, (E (r i) - E (r (i + 1))) = E (r k) - E (r n) := by
          intro n hkn
          induction n with
          | zero =>
            have hk0 : k = 0 := by omega
            rw [hk0]; simp
          | succ n ih =>
            rcases eq_or_lt_of_le hkn with heq | hlt
            · rw [heq]; simp
            · have hk_le_n : k ≤ n := Nat.lt_succ_iff.1 hlt
              rw [Finset.sum_Ico_succ_top hk_le_n, ih hk_le_n]
              ring
        linarith [h1 m (le_of_lt hk_lt)]
      rw [hsum_eq, htel]
      have hrk_ge_r0 : r0 ≤ r k := by
        rw [← hr0_eq]
        exact mesh_mono_le hr_strict (Nat.zero_le k) (le_of_lt hk_lt)
      exact hE_anti hrk_ge_r0 hx hrk_le_x
  · -- Case 2: `r m < x`. Every indicator is 0 and `min 1 ((r m / x) ^ a) = (r m / x) ^ a`.
    have hrm_lt_x : r m < x := lt_of_not_ge hxm
    have hsum0 :
        (∑ i ∈ Finset.range m, (E (r i) - E (r (i + 1))) * (Iic (r (i + 1))).indicator 1 x) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hri1_le : r (i + 1) ≤ r m := mesh_mono_le hr_strict hi le_rfl
      have hnot_mem : x ∉ Iic (r (i + 1)) := not_le.2 (lt_of_le_of_lt hri1_le hrm_lt_x)
      rw [Set.indicator_of_notMem hnot_mem, mul_zero]
    have hmin_rpow : min 1 ((r m / x) ^ a) = (r m / x) ^ a := by
      apply min_eq_right
      have hdiv_le : r m / x ≤ 1 := (div_le_one hx_pos).2 (le_of_lt hrm_lt_x)
      have hdiv_nonneg : 0 ≤ r m / x := div_nonneg (le_of_lt hrm_pos) (le_of_lt hx_pos)
      exact Real.rpow_le_one hdiv_nonneg hdiv_le (le_of_lt ha)
    rw [hsum0, zero_add, hmin_rpow]
    exact hE_tail hrm_ge (le_of_lt hrm_lt_x)

/-- Exact power-law improper integral on `Ioi c` for `c > 0`, `rm > 0`, `a > 0`. -/
lemma power_tail_lintegral {a rm c : ℝ} (ha : 0 < a) (hrm : 0 < rm) (hc : 0 < c) :
    ∫⁻ s in Ioi c, ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1)) =
      ENNReal.ofReal ((rm / c) ^ a) := by
  let g : ℝ → ℝ := fun s => -(rm ^ a * s ^ (-a))
  let g' : ℝ → ℝ := fun s => a * rm ^ a * s ^ (-a - 1)
  have hcont : ContinuousWithinAt g (Ici c) c := by
    have h1 : ContinuousAt (fun s : ℝ => s ^ (-a)) c :=
      Real.continuousAt_rpow_const c (-a) (Or.inl (ne_of_gt hc))
    exact ((continuousAt_const.mul h1).neg).continuousWithinAt
  have hderiv : ∀ s ∈ Ioi c, HasDerivAt g (g' s) s := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hc hs
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-a)) ((-a) * s ^ (-a - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs_pos))
    have h2 : HasDerivAt (fun t : ℝ => -(rm ^ a * t ^ (-a)))
        (-(rm ^ a * ((-a) * s ^ (-a - 1)))) s :=
      (h1.const_mul (rm ^ a)).neg
    convert h2 using 1
    ring
  have hg'_nonneg : ∀ s ∈ Ioi c, 0 ≤ g' s := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hc hs
    exact mul_nonneg (mul_nonneg (le_of_lt ha) (Real.rpow_nonneg (le_of_lt hrm) a))
      (Real.rpow_nonneg (le_of_lt hs_pos) (-a - 1))
  have htend : Tendsto g atTop (nhds 0) := by
    have h1 : Tendsto (fun s : ℝ => s ^ (-a)) atTop (nhds 0) := tendsto_rpow_neg_atTop ha
    have h2 : Tendsto (fun s : ℝ => -(rm ^ a * s ^ (-a))) atTop (nhds (-(rm ^ a * 0))) :=
      (h1.const_mul (rm ^ a)).neg
    simpa [g] using h2
  have hint_on : IntegrableOn g' (Ioi c) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg'_nonneg htend
  have hint_eq : ∫ s in Ioi c, g' s = (rm / c) ^ a := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hg'_nonneg htend]
    simp only [g, zero_sub, neg_neg]
    rw [Real.div_rpow (le_of_lt hrm) (le_of_lt hc), Real.rpow_neg (le_of_lt hc), div_eq_mul_inv]
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioi c)] g' := by
    change ∀ᵐ s ∂volume.restrict (Ioi c), 0 ≤ g' s
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall hg'_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae, hint_eq]

/-- Tail kernel representation for `min 1 ((rm / x) ^ a)` as an `ENNReal` integral over `Ioi rm`. -/
lemma tail_kernel_lintegral {a rm x : ℝ} (ha : 0 < a) (hrm : 0 < rm) (hx : 0 < x) :
    ENNReal.ofReal (min 1 ((rm / x) ^ a)) =
      ∫⁻ s in Ioi rm,
        (Iic s).indicator (fun _ => ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1))) x := by
  by_cases hxm : x ≤ rm
  · have hmin1 : min 1 ((rm / x) ^ a) = 1 := by
      apply min_eq_left
      exact Real.one_le_rpow ((one_le_div hx).2 hxm) (le_of_lt ha)
    rw [hmin1]
    have heq :
        ∫⁻ s in Ioi rm,
          (Iic s).indicator (fun _ => ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1))) x =
        ∫⁻ s in Ioi rm, ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hxs : x ∈ Iic s := le_trans hxm (le_of_lt hs)
      rw [Set.indicator_of_mem hxs]
    rw [heq, power_tail_lintegral ha hrm hrm, div_self (ne_of_gt hrm), Real.one_rpow]
  · have hrm_lt_x : rm < x := lt_of_not_ge hxm
    have hmin_rpow : min 1 ((rm / x) ^ a) = (rm / x) ^ a := by
      apply min_eq_right
      exact Real.rpow_le_one (div_nonneg (le_of_lt hrm) (le_of_lt hx))
        ((div_le_one hx).2 (le_of_lt hrm_lt_x)) (le_of_lt ha)
    rw [hmin_rpow]
    have hset : Ioi rm ∩ Ici x = Ici x :=
      Set.inter_eq_right.2 (fun s hs => lt_of_lt_of_le hrm_lt_x hs)
    have heq1 :
        ∫⁻ s in Ioi rm,
          (Iic s).indicator (fun _ => ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1))) x =
        ∫⁻ s in Ioi rm,
          (Ici x).indicator (fun s => ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1))) s := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      by_cases hxs : x ≤ s
      · rw [Set.indicator_of_mem (show x ∈ Iic s from hxs),
            Set.indicator_of_mem (show s ∈ Ici x from hxs)]
      · rw [Set.indicator_of_notMem (show x ∉ Iic s from hxs),
            Set.indicator_of_notMem (show s ∉ Ici x from hxs)]
    rw [heq1, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_comm, hset]
    have hIci_Ioi : volume.restrict (Ici x) = volume.restrict (Ioi x) := by
      have hunion : Ici x = {x} ∪ Ioi x := by
        ext s; simp [le_iff_eq_or_lt]
      rw [hunion, Measure.restrict_union
        (Set.disjoint_singleton_left.2 (by simp)) measurableSet_Ioi]
      have hsing : (volume : Measure ℝ).restrict ({x} : Set ℝ) = 0 := by
        rw [Measure.restrict_eq_zero]
        exact Real.volume_singleton
      rw [hsing, zero_add]
    rw [hIci_Ioi, power_tail_lintegral ha hrm hx]

/-- Exact improper integral of `L(s) * a * rm^a * s^(-a-1)` over `Ioi rm` equals `L(rm) + κ / a`. -/
lemma tail_L_lintegral {a rm κ : ℝ} (ha : 0 < a) (hrm : 0 < rm)
    (h410 : 1 ≤ 410 * rm) (hκ : 0 ≤ κ) :
    ∫⁻ s in Ioi rm,
      ENNReal.ofReal (cumulativeL κ s) * ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1)) =
      ENNReal.ofReal (cumulativeL κ rm + κ / a) := by
  let g : ℝ → ℝ := fun s => -(rm ^ a * s ^ (-a) * (cumulativeL κ s + κ / a))
  let g' : ℝ → ℝ := fun s => cumulativeL κ s * (a * rm ^ a * s ^ (-a - 1))
  have hcont : ContinuousWithinAt g (Ici rm) rm := by
    have h1 : ContinuousAt (fun s : ℝ => s ^ (-a)) rm :=
      Real.continuousAt_rpow_const rm (-a) (Or.inl (ne_of_gt hrm))
    have h2 : ContinuousAt (fun s : ℝ => Real.log (410 * s)) rm :=
      (Real.continuousAt_log (by linarith)).comp (continuousAt_const.mul continuousAt_id)
    have h3 : ContinuousAt (fun s : ℝ => cumulativeL κ s + κ / a) rm :=
      ((continuousAt_const.mul (h2.add continuousAt_const)).add continuousAt_const)
    exact (((continuousAt_const.mul h1).mul h3).neg).continuousWithinAt
  have hderiv : ∀ s ∈ Ioi rm, HasDerivAt g (g' s) s := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hrm hs
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have h410s_ne : (410 : ℝ) * s ≠ 0 := by linarith
    have hrpow : HasDerivAt (fun t : ℝ => t ^ (-a)) ((-a) * s ^ (-a - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs_ne)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (410 * t)) (s⁻¹) s := by
      have hlin : HasDerivAt (fun t : ℝ => (410 : ℝ) * t) 410 s := by
        simpa using (hasDerivAt_id s).const_mul (410 : ℝ)
      have hcomp : HasDerivAt (fun t : ℝ => Real.log (410 * t)) ((410 * s)⁻¹ * 410) s :=
        (Real.hasDerivAt_log h410s_ne).comp s hlin
      convert hcomp using 1
      field_simp
    have hL : HasDerivAt (fun t : ℝ => cumulativeL κ t + κ / a) (κ * s⁻¹) s := by
      have hL0 : HasDerivAt (fun t : ℝ => κ * (Real.log (410 * t) + 2)) (κ * s⁻¹) s :=
        (hlog.add_const 2).const_mul κ
      simpa [cumulativeL] using hL0.add_const (κ / a)
    have hprod := ((hrpow.const_mul (rm ^ a)).mul hL).neg
    convert hprod using 1
    have hpow_mul : s ^ (-a) * s⁻¹ = s ^ (-a - 1) := by
      rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]
      ring_nf
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hterm : rm ^ a * s ^ (-a) * (κ * s⁻¹) = rm ^ a * κ * s ^ (-a - 1) := by
      calc
        rm ^ a * s ^ (-a) * (κ * s⁻¹) = rm ^ a * κ * (s ^ (-a) * s⁻¹) := by ring
        _ = rm ^ a * κ * s ^ (-a - 1) := by rw [hpow_mul]
    rw [hterm]
    field_simp [ha_ne]
    ring
  have hg'_nonneg : ∀ s ∈ Ioi rm, 0 ≤ g' s := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hrm hs
    exact mul_nonneg (cumulativeL_nonneg hκ h410 (le_of_lt hs))
      (mul_nonneg (mul_nonneg (le_of_lt ha) (Real.rpow_nonneg (le_of_lt hrm) a))
        (Real.rpow_nonneg (le_of_lt hs_pos) (-a - 1)))
  have htend : Tendsto g atTop (nhds 0) := by
    have hrpow0 : Tendsto (fun s : ℝ => s ^ (-a)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop ha
    have hlog_rpow0 : Tendsto (fun s : ℝ => Real.log s * s ^ (-a)) atTop (nhds 0) := by
      have hlo := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
      refine hlo.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [Real.rpow_neg (le_of_lt hs), div_eq_mul_inv]
    have hprod_tend :
        Tendsto (fun s : ℝ => s ^ (-a) * (cumulativeL κ s + κ / a)) atTop (nhds 0) := by
      have hcomb :
          Tendsto (fun s : ℝ =>
            κ * (Real.log s * s ^ (-a)) +
            (κ * (Real.log 410 + 2) + κ / a) * s ^ (-a)) atTop (nhds 0) := by
        have h1 : Tendsto (fun s : ℝ => κ * (Real.log s * s ^ (-a))) atTop (nhds (κ * 0)) :=
          hlog_rpow0.const_mul κ
        have h2 : Tendsto (fun s : ℝ => (κ * (Real.log 410 + 2) + κ / a) * s ^ (-a))
            atTop (nhds ((κ * (Real.log 410 + 2) + κ / a) * 0)) :=
          hrpow0.const_mul _
        simpa using h1.add h2
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hlog_mul : Real.log (410 * s) = Real.log 410 + Real.log s :=
        Real.log_mul (by norm_num) (ne_of_gt hs)
      unfold cumulativeL
      rw [hlog_mul]
      ring
    have hg_tend : Tendsto (fun s : ℝ => -(rm ^ a * (s ^ (-a) * (cumulativeL κ s + κ / a))))
        atTop (nhds (-(rm ^ a * 0))) :=
      (hprod_tend.const_mul (rm ^ a)).neg
    simpa [g, mul_assoc] using hg_tend
  have hint_on : IntegrableOn g' (Ioi rm) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg'_nonneg htend
  have hint_eq : ∫ s in Ioi rm, g' s = cumulativeL κ rm + κ / a := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hg'_nonneg htend]
    simp only [g, zero_sub, neg_neg]
    have hrm_cancel : rm ^ a * rm ^ (-a) = 1 := by
      rw [← Real.rpow_add hrm, add_neg_cancel, Real.rpow_zero]
    rw [hrm_cancel, one_mul]
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioi rm)] g' := by
    change ∀ᵐ s ∂volume.restrict (Ioi rm), 0 ≤ g' s
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall hg'_nonneg
  have hmul :
      ∫⁻ s in Ioi rm,
        ENNReal.ofReal (cumulativeL κ s) * ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1)) =
      ∫⁻ s in Ioi rm, ENNReal.ofReal (g' s) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [← ENNReal.ofReal_mul (cumulativeL_nonneg hκ h410 (le_of_lt hs))]
  rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae, hint_eq]

/-- Tonelli + cumulative bound for the tail term `min 1 ((rm / x) ^ a)`. -/
lemma tail_measure_lintegral_le
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {r0 rm κ a : ℝ} (hr0 : 0 < r0) (h410 : 1 ≤ 410 * r0) (hκ : 0 ≤ κ) (ha : 0 < a)
    (hrm_ge : r0 ≤ rm)
    (hsupp : μ (Iio r0) = 0)
    (hcum : ∀ s, r0 ≤ s → μ.real (Iic s) ≤ cumulativeL κ s) :
    ∫⁻ x, ENNReal.ofReal (min 1 ((rm / x) ^ a)) ∂μ ≤
      ENNReal.ofReal (cumulativeL κ rm + κ / a) := by
  have hrm_pos : 0 < rm := lt_of_lt_of_le hr0 hrm_ge
  have h410_rm : 1 ≤ 410 * rm := by linarith
  have hae : ∀ᵐ x ∂μ, r0 ≤ x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ r0 ≤ x} = Iio r0 := by ext x; simp
    rw [this]
    exact hsupp
  let K : ℝ → ℝ → ℝ≥0∞ := fun x s =>
    (Iic s).indicator (fun _ => ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1))) x
  have hstep1 :
      ∫⁻ x, ENNReal.ofReal (min 1 ((rm / x) ^ a)) ∂μ =
        ∫⁻ x, (∫⁻ s in Ioi rm, K x s) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    exact tail_kernel_lintegral ha hrm_pos (lt_of_lt_of_le hr0 hx)
  rw [hstep1]
  have hK_meas : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      (isClosed_le continuous_fst continuous_snd).measurableSet
    have hfun : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (a * rm ^ a * p.2 ^ (-a - 1))) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (measurable_snd.pow_const (-a - 1))))
    have heq : Function.uncurry K =
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
          (fun p : ℝ × ℝ => ENNReal.ofReal (a * rm ^ a * p.2 ^ (-a - 1))) := by
      ext ⟨x, s⟩
      by_cases hxs : x ≤ s
      · simp [K, Function.uncurry, hxs]
      · simp [K, Function.uncurry, hxs]
    rw [heq]
    exact hfun.indicator hset
  rw [lintegral_lintegral_swap hK_meas.aemeasurable]
  have hinner : ∀ s, ∫⁻ x, K x s ∂μ = μ (Iic s) * ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1)) := by
    intro s
    simp only [K, lintegral_indicator measurableSet_Iic, lintegral_const,
      Measure.restrict_apply_univ, mul_comm]
  simp_rw [hinner]
  calc
    ∫⁻ s in Ioi rm, μ (Iic s) * ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1))
        ≤ ∫⁻ s in Ioi rm,
            ENNReal.ofReal (cumulativeL κ s) * ENNReal.ofReal (a * rm ^ a * s ^ (-a - 1)) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi ?_
          filter_upwards with s hs
          have hs_ge_r0 : r0 ≤ s := le_trans hrm_ge (le_of_lt hs)
          have hμ_le : μ (Iic s) ≤ ENNReal.ofReal (cumulativeL κ s) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic s))]
            exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real_def] using hcum s hs_ge_r0)
          gcongr
    _ = ENNReal.ofReal (cumulativeL κ rm + κ / a) :=
          tail_L_lintegral ha hrm_pos h410_rm hκ

/-- **G43 Main Theorem (general exponent `a > 0`, general `r0 > 0` with `410 * r0 ≥ 1`,
`r : ℕ → ℝ` mesh).**

For any finite positive Borel measure `μ` supported on `[r0, ∞)` with cumulative bound
`μ.real (Iic s) ≤ L(s) = κ * (log (410 * s) + 2)` for `s ≥ r0`, any measurable nonnegative
antitone `E` on `[r0, ∞)` with tail decay `E x ≤ E s * (s / x) ^ a` for `x ≥ s ≥ R0`, and any
strictly increasing mesh `r 0 = r0 < r 1 < ... < r m` with `r m ≥ R0`:
1. `E` is `μ`-integrable;
2. `∫ x, E x ∂μ ≤ E r0 * L(r0) + ∑ i ∈ range m, E (r i) * (L(r (i+1)) - L(r i)) + E (r m) * κ / a`. -/
theorem g43_weighted_integral_bound
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {r0 R0 κ a : ℝ}
    (hr0 : 0 < r0) (h410 : 1 ≤ 410 * r0) (hκ : 0 ≤ κ) (ha : 0 < a)
    (hsupp : μ (Iio r0) = 0)
    (hcum : ∀ s, r0 ≤ s → μ.real (Iic s) ≤ cumulativeL κ s)
    {E : ℝ → ℝ}
    (hE_meas : Measurable E)
    (hE_nonneg : ∀ x, r0 ≤ x → 0 ≤ E x)
    (hE_anti : AntitoneOn E (Ici r0))
    (hE_tail : ∀ ⦃s x⦄, R0 ≤ s → s ≤ x → E x ≤ E s * (s / x) ^ a)
    {m : ℕ} {r : ℕ → ℝ}
    (hr0_eq : r 0 = r0)
    (hr_strict : ∀ i < m, r i < r (i + 1))
    (hrm_ge : R0 ≤ r m) :
    Integrable E μ ∧
      ∫ x, E x ∂μ ≤
        E r0 * cumulativeL κ r0
          + (∑ i ∈ Finset.range m, E (r i) * (cumulativeL κ (r (i + 1)) - cumulativeL κ (r i)))
          + E (r m) * κ / a := by
  have hInt : Integrable E μ :=
    integrable_of_antitoneOn_Ici hsupp hE_meas hE_nonneg hE_anti
  refine ⟨hInt, ?_⟩
  have hrm_ge_r0 : r0 ≤ r m := by
    rw [← hr0_eq]
    exact mesh_mono_le hr_strict (Nat.zero_le m) le_rfl
  have hae : ∀ᵐ x ∂μ, r0 ≤ x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ r0 ≤ x} = Iio r0 := by ext x; simp
    rw [this]
    exact hsupp
  have hE_nn_ae : 0 ≤ᵐ[μ] E := by
    filter_upwards [hae] with x hx
    exact hE_nonneg x hx
  have hri_ge_r0 : ∀ i ≤ m, r0 ≤ r i := fun i hi => by
    rw [← hr0_eq]
    exact mesh_mono_le hr_strict (Nat.zero_le i) hi
  have hdiff_nn : ∀ i ∈ Finset.range m, 0 ≤ E (r i) - E (r (i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hle : E (r (i + 1)) ≤ E (r i) :=
      hE_anti (hri_ge_r0 i (le_of_lt hi)) (hri_ge_r0 (i + 1) hi) (le_of_lt (hr_strict i hi))
    linarith
  -- Step 1: Pointwise bound in `ENNReal` and integrate against `μ`.
  have hlint_le :
      ∫⁻ x, ENNReal.ofReal (E x) ∂μ ≤
        ENNReal.ofReal
          (E r0 * cumulativeL κ r0
            + (∑ i ∈ Finset.range m, E (r i) * (cumulativeL κ (r (i + 1)) - cumulativeL κ (r i)))
            + E (r m) * κ / a) := by
    have hpt :
        ∀ᵐ x ∂μ,
          ENNReal.ofReal (E x) ≤
            (∑ i ∈ Finset.range m,
              ENNReal.ofReal (E (r i) - E (r (i + 1))) *
                (Iic (r (i + 1))).indicator (fun _ => (1 : ℝ≥0∞)) x)
            + ENNReal.ofReal (E (r m)) * ENNReal.ofReal (min 1 ((r m / x) ^ a)) := by
      filter_upwards [hae] with x hx
      have h1 := pointwise_majorant hr0 ha hE_anti hE_tail hr0_eq hr_strict hrm_ge hx
      calc
        ENNReal.ofReal (E x)
            ≤ ENNReal.ofReal
                ((∑ i ∈ Finset.range m,
                    (E (r i) - E (r (i + 1))) * (Iic (r (i + 1))).indicator 1 x)
                  + E (r m) * min 1 ((r m / x) ^ a)) :=
              ENNReal.ofReal_le_ofReal h1
        _ ≤ ENNReal.ofReal
              (∑ i ∈ Finset.range m,
                (E (r i) - E (r (i + 1))) * (Iic (r (i + 1))).indicator 1 x)
            + ENNReal.ofReal (E (r m) * min 1 ((r m / x) ^ a)) :=
              ENNReal.ofReal_add_le
        _ = (∑ i ∈ Finset.range m,
              ENNReal.ofReal (E (r i) - E (r (i + 1))) *
                (Iic (r (i + 1))).indicator (fun _ => (1 : ℝ≥0∞)) x)
            + ENNReal.ofReal (E (r m)) * ENNReal.ofReal (min 1 ((r m / x) ^ a)) := by
              congr 1
              · rw [ENNReal.ofReal_sum_of_nonneg]
                · refine Finset.sum_congr rfl fun i hi => ?_
                  by_cases hmem : x ∈ Iic (r (i + 1))
                  · simp [Set.indicator_of_mem hmem]
                  · simp [Set.indicator_of_notMem hmem]
                · intro i hi
                  refine mul_nonneg (hdiff_nn i hi) ?_
                  by_cases hmem : x ∈ Iic (r (i + 1))
                  · simp [Set.indicator_of_mem hmem]
                  · simp [Set.indicator_of_notMem hmem]
              · exact ENNReal.ofReal_mul (hE_nonneg (r m) hrm_ge_r0)
    have hsum_meas : ∀ i ∈ Finset.range m,
        Measurable (fun x =>
          ENNReal.ofReal (E (r i) - E (r (i + 1))) *
            (Iic (r (i + 1))).indicator (fun _ => (1 : ℝ≥0∞)) x) := by
      intro i _
      exact measurable_const.mul (measurable_const.indicator measurableSet_Iic)
    have htail_meas :
        Measurable (fun x =>
          ENNReal.ofReal (E (r m)) * ENNReal.ofReal (min 1 ((r m / x) ^ a))) := by
      exact measurable_const.mul
        (ENNReal.measurable_ofReal.comp
          (measurable_const.min ((measurable_const.div measurable_id).pow_const a)))
    calc
      ∫⁻ x, ENNReal.ofReal (E x) ∂μ
          ≤ ∫⁻ x,
              ((∑ i ∈ Finset.range m,
                  ENNReal.ofReal (E (r i) - E (r (i + 1))) *
                    (Iic (r (i + 1))).indicator (fun _ => (1 : ℝ≥0∞)) x)
                + ENNReal.ofReal (E (r m)) * ENNReal.ofReal (min 1 ((r m / x) ^ a))) ∂μ :=
            lintegral_mono_ae hpt
      _ = (∫⁻ x,
            (∑ i ∈ Finset.range m,
              ENNReal.ofReal (E (r i) - E (r (i + 1))) *
                (Iic (r (i + 1))).indicator (fun _ => (1 : ℝ≥0∞)) x) ∂μ)
          + ∫⁻ x, ENNReal.ofReal (E (r m)) * ENNReal.ofReal (min 1 ((r m / x) ^ a)) ∂μ := by
            exact lintegral_add_right _ htail_meas
      _ = (∑ i ∈ Finset.range m,
            ENNReal.ofReal (E (r i) - E (r (i + 1))) * μ (Iic (r (i + 1))))
          + ENNReal.ofReal (E (r m)) * ∫⁻ x, ENNReal.ofReal (min 1 ((r m / x) ^ a)) ∂μ := by
            congr 1
            · rw [lintegral_finsetSum _ hsum_meas]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Iic),
                lintegral_indicator measurableSet_Iic, lintegral_const,
                Measure.restrict_apply_univ, one_mul]
            · exact lintegral_const_mul _
                (ENNReal.measurable_ofReal.comp
                  (measurable_const.min ((measurable_const.div measurable_id).pow_const a)))
      _ ≤ (∑ i ∈ Finset.range m,
            ENNReal.ofReal (E (r i) - E (r (i + 1))) * ENNReal.ofReal (cumulativeL κ (r (i + 1))))
          + ENNReal.ofReal (E (r m)) * ENNReal.ofReal (cumulativeL κ (r m) + κ / a) := by
            refine add_le_add ?_ ?_
            · refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_range] at hi
              have hμ_le : μ (Iic (r (i + 1))) ≤ ENNReal.ofReal (cumulativeL κ (r (i + 1))) := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic (r (i + 1))))]
                exact ENNReal.ofReal_le_ofReal
                  (by simpa [Measure.real_def] using hcum (r (i + 1)) (hri_ge_r0 (i + 1) hi))
              gcongr
            · have htail_le := tail_measure_lintegral_le hr0 h410 hκ ha hrm_ge_r0 hsupp hcum
              gcongr
      _ = ENNReal.ofReal
            ((∑ i ∈ Finset.range m, (E (r i) - E (r (i + 1))) * cumulativeL κ (r (i + 1)))
              + E (r m) * (cumulativeL κ (r m) + κ / a)) := by
            have hsum_eq :
                (∑ i ∈ Finset.range m,
                  ENNReal.ofReal (E (r i) - E (r (i + 1))) *
                    ENNReal.ofReal (cumulativeL κ (r (i + 1)))) =
                ENNReal.ofReal
                  (∑ i ∈ Finset.range m, (E (r i) - E (r (i + 1))) * cumulativeL κ (r (i + 1))) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              · refine Finset.sum_congr rfl fun i hi => ?_
                exact (ENNReal.ofReal_mul (hdiff_nn i hi)).symm
              · intro i hi
                rw [Finset.mem_range] at hi
                exact mul_nonneg (hdiff_nn i (Finset.mem_range.2 hi))
                  (cumulativeL_nonneg hκ h410 (hri_ge_r0 (i + 1) hi))
            have hsum_nn :
                0 ≤ ∑ i ∈ Finset.range m, (E (r i) - E (r (i + 1))) * cumulativeL κ (r (i + 1)) := by
              refine Finset.sum_nonneg fun i hi => ?_
              rw [Finset.mem_range] at hi
              exact mul_nonneg (hdiff_nn i (Finset.mem_range.2 hi))
                (cumulativeL_nonneg hκ h410 (hri_ge_r0 (i + 1) hi))
            have htail_nn : 0 ≤ E (r m) * (cumulativeL κ (r m) + κ / a) :=
              mul_nonneg (hE_nonneg (r m) hrm_ge_r0)
                (add_nonneg (cumulativeL_nonneg hκ h410 hrm_ge_r0) (div_nonneg hκ (le_of_lt ha)))
            rw [hsum_eq, ← ENNReal.ofReal_mul (hE_nonneg (r m) hrm_ge_r0),
              ← ENNReal.ofReal_add hsum_nn htail_nn]
      _ = ENNReal.ofReal
            (E r0 * cumulativeL κ r0
              + (∑ i ∈ Finset.range m, E (r i) * (cumulativeL κ (r (i + 1)) - cumulativeL κ (r i)))
              + E (r m) * κ / a) := by
            congr 1
            have htel := finite_telescope m (fun i => E (r i)) (fun i => cumulativeL κ (r i))
            rw [hr0_eq] at htel
            rw [mul_add, ← mul_div_assoc]
            linarith
  -- Step 2: Convert `ENNReal` inequality back to `ℝ`.
  have hRHS_nn :
      0 ≤ E r0 * cumulativeL κ r0
          + (∑ i ∈ Finset.range m, E (r i) * (cumulativeL κ (r (i + 1)) - cumulativeL κ (r i)))
          + E (r m) * κ / a := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (hE_nonneg r0 le_rfl) (cumulativeL_nonneg hκ h410 le_rfl)
    · refine Finset.sum_nonneg fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hL_le := cumulativeL_mono hκ hr0 (hri_ge_r0 i (le_of_lt hi)) (le_of_lt (hr_strict i hi))
      exact mul_nonneg (hE_nonneg (r i) (hri_ge_r0 i (le_of_lt hi))) (sub_nonneg.2 hL_le)
    · exact div_nonneg (mul_nonneg (hE_nonneg (r m) hrm_ge_r0) hκ) (le_of_lt ha)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hE_nn_ae] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hRHS_nn).1 hlint_le

/-- **G43 Specialized R12b §5 Theorem (`r0 = 300000`, `a = 3 / 5 = 0.6`, `r : ℕ → ℝ` mesh).** -/
theorem g43_weighted_integral_bound_r12b
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R0 κ : ℝ} (hκ : 0 ≤ κ)
    (hsupp : μ (Iio (300000 : ℝ)) = 0)
    (hcum : ∀ s, (300000 : ℝ) ≤ s → μ.real (Iic s) ≤ cumulativeL κ s)
    {E : ℝ → ℝ}
    (hE_meas : Measurable E)
    (hE_nonneg : ∀ x, (300000 : ℝ) ≤ x → 0 ≤ E x)
    (hE_anti : AntitoneOn E (Ici (300000 : ℝ)))
    (hE_tail : ∀ ⦃s x⦄, R0 ≤ s → s ≤ x → E x ≤ E s * (s / x) ^ ((3 : ℝ) / 5))
    {m : ℕ} {r : ℕ → ℝ}
    (hr0_eq : r 0 = 300000)
    (hr_strict : ∀ i < m, r i < r (i + 1))
    (hrm_ge : R0 ≤ r m) :
    Integrable E μ ∧
      ∫ x, E x ∂μ ≤
        E 300000 * cumulativeL κ 300000
          + (∑ i ∈ Finset.range m, E (r i) * (cumulativeL κ (r (i + 1)) - cumulativeL κ (r i)))
          + E (r m) * κ / ((3 : ℝ) / 5) :=
  g43_weighted_integral_bound (by norm_num) (by norm_num) hκ (by norm_num)
    hsupp hcum hE_meas hE_nonneg hE_anti hE_tail hr0_eq hr_strict hrm_ge

/-- **`Fin (m + 1)` wrapper for `g43_weighted_integral_bound`**. -/
theorem g43_weighted_integral_bound_fin
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {r0 R0 κ a : ℝ}
    (hr0 : 0 < r0) (h410 : 1 ≤ 410 * r0) (hκ : 0 ≤ κ) (ha : 0 < a)
    (hsupp : μ (Iio r0) = 0)
    (hcum : ∀ s, r0 ≤ s → μ.real (Iic s) ≤ cumulativeL κ s)
    {E : ℝ → ℝ}
    (hE_meas : Measurable E)
    (hE_nonneg : ∀ x, r0 ≤ x → 0 ≤ E x)
    (hE_anti : AntitoneOn E (Ici r0))
    (hE_tail : ∀ ⦃s x⦄, R0 ≤ s → s ≤ x → E x ≤ E s * (s / x) ^ a)
    {m : ℕ} {r : Fin (m + 1) → ℝ}
    (hr0_eq : r 0 = r0)
    (hr_strict : StrictMono r)
    (hrm_ge : R0 ≤ r (Fin.last m)) :
    Integrable E μ ∧
      ∫ x, E x ∂μ ≤
        E r0 * cumulativeL κ r0
          + (∑ i : Fin m, E (r i.castSucc) * (cumulativeL κ (r i.succ) - cumulativeL κ (r i.castSucc)))
          + E (r (Fin.last m)) * κ / a := by
  let r' : ℕ → ℝ := fun i => if h : i < m + 1 then r ⟨i, h⟩ else r (Fin.last m)
  have hr'0 : r' 0 = r0 := by simp [r', hr0_eq]
  have hr'_strict : ∀ i < m, r' i < r' (i + 1) := by
    intro i hi
    have h1 : i < m + 1 := Nat.lt_succ_of_lt hi
    have h2 : i + 1 < m + 1 := Nat.add_lt_add_right hi 1
    simp only [r', h1, h2, ↓reduceDIte]
    exact hr_strict (by exact Nat.lt_succ_self i)
  have hr'm : r' m = r (Fin.last m) := by
    simp [r', Fin.last]
  have hmain := g43_weighted_integral_bound hr0 h410 hκ ha hsupp hcum
    hE_meas hE_nonneg hE_anti hE_tail hr'0 hr'_strict (by rwa [hr'm])
  refine ⟨hmain.1, ?_⟩
  have hsum :
      (∑ i ∈ Finset.range m, E (r' i) * (cumulativeL κ (r' (i + 1)) - cumulativeL κ (r' i))) =
      ∑ i : Fin m, E (r i.castSucc) * (cumulativeL κ (r i.succ) - cumulativeL κ (r i.castSucc)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i =>
      E (r' i) * (cumulativeL κ (r' (i + 1)) - cumulativeL κ (r' i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (i : ℕ) < m + 1 := Nat.lt_succ_of_lt i.isLt
    have h2 : (i : ℕ) + 1 < m + 1 := Nat.add_lt_add_right i.isLt 1
    simp only [r', h1, h2, ↓reduceDIte]
    rfl
  rw [hr'm, hsum] at hmain
  exact hmain.2

/-- **`Fin (m + 1)` specialized R12b §5 Theorem (`r0 = 300000`, `a = 3 / 5 = 0.6`).** -/
theorem g43_weighted_integral_bound_r12b_fin
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R0 κ : ℝ} (hκ : 0 ≤ κ)
    (hsupp : μ (Iio (300000 : ℝ)) = 0)
    (hcum : ∀ s, (300000 : ℝ) ≤ s → μ.real (Iic s) ≤ cumulativeL κ s)
    {E : ℝ → ℝ}
    (hE_meas : Measurable E)
    (hE_nonneg : ∀ x, (300000 : ℝ) ≤ x → 0 ≤ E x)
    (hE_anti : AntitoneOn E (Ici (300000 : ℝ)))
    (hE_tail : ∀ ⦃s x⦄, R0 ≤ s → s ≤ x → E x ≤ E s * (s / x) ^ ((3 : ℝ) / 5))
    {m : ℕ} {r : Fin (m + 1) → ℝ}
    (hr0_eq : r 0 = 300000)
    (hr_strict : StrictMono r)
    (hrm_ge : R0 ≤ r (Fin.last m)) :
    Integrable E μ ∧
      ∫ x, E x ∂μ ≤
        E 300000 * cumulativeL κ 300000
          + (∑ i : Fin m, E (r i.castSucc) * (cumulativeL κ (r i.succ) - cumulativeL κ (r i.castSucc)))
          + E (r (Fin.last m)) * κ / ((3 : ℝ) / 5) :=
  g43_weighted_integral_bound_fin (by norm_num) (by norm_num) hκ (by norm_num)
    hsupp hcum hE_meas hE_nonneg hE_anti hE_tail hr0_eq hr_strict hrm_ge

end Kourovka.R12b.G43
