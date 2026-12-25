import FlatBrane.Ends

/-! Counting the solutions, and the measure-zero theorem. -/

open MeasureTheory Set Filter Topology Pointwise

namespace FlatBrane

variable {k : ℝ} {J : Set ℝ} {V T f : ℝ → ℝ} {φ p u φ₁ p₁ u₁ φ₂ p₂ u₂ : ℝ → ℝ} {b m : ℝ}

/-! ### One-dimensional Sard -/

theorem null_image {g : ℝ → ℝ} {s : Set ℝ} (h : ∀ x ∈ s, HasDerivWithinAt g 0 s x) :
    volume (g '' s) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    (fun x hx => ?_) (fun x _ => ?_)
  · have := (h x hx).hasFDerivWithinAt
    simpa using this
  · simp [ContinuousLinearMap.det]

/-- Along one solution, the matched constants are critical values. -/
theorem null_of_solution (hT : DifferentiableOn ℝ T J) (hf : DifferentiableOn ℝ f J)
    (hJ : IsOpen J) (hpos : ∀ x ∈ J, 0 < f x) (h : Sol k J V φ p u) :
    volume {c : ℝ | ∃ t ≥ 0, Matched T f φ p u t c} = 0 := by
  set g : ℝ → ℝ := fun t => (u t - T (φ t)) / f (φ t) with hg
  have hsub : {c : ℝ | ∃ t ≥ 0, Matched T f φ p u t c} ⊆
      g '' {t | 0 ≤ t ∧ p t = (deriv T (φ t) + g t * deriv f (φ t)) / 2} := by
    rintro c ⟨t, ht, h1, h2⟩
    have hf0 := (hpos _ (h.mem t ht)).ne'
    have hc : g t = c := by simp only [hg]; rw [h1]; field_simp; ring
    exact ⟨t, ⟨ht, by rw [hc]; exact h2⟩, hc⟩
  refine measure_mono_null hsub (null_image ?_)
  rintro t ⟨ht, hm⟩
  have hx := h.mem t ht
  have hf0 := (hpos _ hx).ne'
  have dT : HasDerivAt T (deriv T (φ t)) (φ t) := (hT.differentiableAt (hJ.mem_nhds hx)).hasDerivAt
  have df : HasDerivAt f (deriv f (φ t)) (φ t) := (hf.differentiableAt (hJ.mem_nhds hx)).hasDerivAt
  have a1 := dT.comp_hasDerivWithinAt t (h.dφ t ht)
  have a2 := df.comp_hasDerivWithinAt t (h.dφ t ht)
  have a3 := ((h.du t ht).sub a1).div a2 hf0
  refine (a3.congr_deriv ?_).mono fun z hz => hz.1
  have hgt : u t - T (φ t) = g t * f (φ t) := by simp only [hg]; field_simp
  simp only [Function.comp, Pi.sub_apply]
  rw [hgt, div_eq_zero_iff]
  left
  have : deriv T (φ t) = 2 * p t - g t * deriv f (φ t) := by linarith
  rw [this]; ring

/-- Stationary solutions. -/
theorem null_stationary (hk : 0 < k) (hJ : IsOpen J) (hV : ContDiffOn ℝ 2 V J)
    (hT : DifferentiableOn ℝ T J) (hf : DifferentiableOn ℝ f J) (hpos : ∀ x ∈ J, 0 < f x) :
    volume {c : ℝ | ∃ x ∈ J, ∃ v > 0, deriv V x = 0 ∧ -V x = k * v ^ 2 ∧
      v = T x + c * f x ∧ deriv T x + c * deriv f x = 0} = 0 := by
  set g : ℝ → ℝ := fun x => (Real.sqrt (-V x / k) - T x) / f x with hg
  have hsub : {c : ℝ | ∃ x ∈ J, ∃ v > 0, deriv V x = 0 ∧ -V x = k * v ^ 2 ∧
      v = T x + c * f x ∧ deriv T x + c * deriv f x = 0} ⊆
      g '' {x | x ∈ J ∧ 0 < -V x / k ∧ deriv V x = 0 ∧ deriv T x + g x * deriv f x = 0} := by
    rintro c ⟨x, hx, v, hv, h1, h2, h3, h4⟩
    have hf0 := (hpos _ hx).ne'
    have h5 : -V x / k = v ^ 2 := by rw [h2]; field_simp
    have hc : g x = c := by
      simp only [hg]; rw [h5, Real.sqrt_sq hv.le, h3]; field_simp; ring
    exact ⟨x, ⟨hx, by rw [h5]; positivity, h1, by rw [hc]; exact h4⟩, hc⟩
  refine measure_mono_null hsub (null_image ?_)
  rintro x ⟨hx, hx1, hx2, hx3⟩
  have hf0 := (hpos _ hx).ne'
  have dV : HasDerivAt V (deriv V x) x :=
    ((hV.differentiableOn two_ne_zero).differentiableAt (hJ.mem_nhds hx)).hasDerivAt
  have dT : HasDerivAt T (deriv T x) x := (hT.differentiableAt (hJ.mem_nhds hx)).hasDerivAt
  have df : HasDerivAt f (deriv f x) x := (hf.differentiableAt (hJ.mem_nhds hx)).hasDerivAt
  have a1 := (((dV.neg.div_const k).sqrt hx1.ne').sub dT).div df hf0
  refine (a1.congr_deriv ?_).hasDerivWithinAt
  have hgt : Real.sqrt (-V x / k) - T x = g x * f x := by simp only [hg]; field_simp
  rw [hx2, div_eq_zero_iff]
  left
  simp only [Pi.neg_apply, Pi.sub_apply] at hgt ⊢
  rw [hgt]
  have : deriv T x = -(g x * deriv f x) := by linarith
  rw [this]; simp; ring

/-! ### Counting tails -/

theorem Tail.exists_time (h : Tail k J V b m φ p u) {x y : ℝ} (hy : 0 ≤ y) (hb : b ≤ x)
    (hx : x ≤ φ y) : ∃ z ≥ 0, φ z = x := by
  obtain ⟨z, hz, hze⟩ := intermediate_value_Icc hy
    (h.toSol.contφ.mono fun z hz => hz.1) ⟨by rw [h.start]; exact hb, hx⟩
  exact ⟨z, hz.1, hze⟩

theorem Tail.le_φ (h : Tail k J V b m φ p u) {y : ℝ} (hy : 0 ≤ y) : b ≤ φ y := by
  rw [← h.start]; exact h.strictMono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy

theorem Tail.range_of_limit (h : Tail k J V b m φ p u) {e : ℝ} (hl : Tendsto φ atTop (𝓝 e)) :
    φ '' Ici 0 = Ico b e := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨h.le_φ hy, h.lt_end hl hy⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds h2))
    obtain ⟨z, hz, hze⟩ := h.exists_time (le_max_right a 0) h1 (ha _ (le_max_left _ _)).le
    exact ⟨z, hz, hze⟩

theorem Tail.range_of_no_limit (hJ' : J.OrdConnected) (h : Tail k J V b m φ p u)
    (hl : ∀ e ∈ J, ¬ Tendsto φ atTop (𝓝 e)) : φ '' Ici 0 = J ∩ Ici b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨h.mem y hy, h.le_φ hy⟩
  · rintro ⟨h1, h2⟩
    by_contra hcon
    have hlt : ∀ y ≥ 0, φ y < x := by
      intro y hy
      by_contra hc
      push Not at hc
      obtain ⟨z, hz, hze⟩ := h.exists_time hy h2 hc
      exact hcon ⟨z, hz, hze⟩
    have hmono : Monotone fun y => φ (max 0 y) := fun a c hac =>
      h.strictMono.monotoneOn (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _))
        (max_le_max le_rfl hac)
    have hbdd : BddAbove (range fun y => φ (max 0 y)) :=
      ⟨x, by rintro _ ⟨y, rfl⟩; exact (hlt _ (le_max_left _ _)).le⟩
    have ht := tendsto_atTop_ciSup hmono hbdd
    have ht' : Tendsto φ atTop (𝓝 (⨆ y, φ (max 0 y))) := by
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
      rw [max_eq_right hy]
    refine hl _ (hJ'.out (h.mem 0 le_rfl) h1 ⟨?_, ?_⟩) ht'
    · simpa using le_ciSup hbdd 0
    · exact ciSup_le fun y => (hlt _ (le_max_left _ _)).le

theorem countable_ends (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) (b : ℝ) {m : ℝ} (hm : 0 < m) :
    {e : ℝ | e ∈ J ∧ ∃ φ p u, Tail k J V b m φ p u ∧ Tendsto φ atTop (𝓝 e)}.Countable := by
  set E := {e : ℝ | e ∈ J ∧ ∃ φ p u, Tail k J V b m φ p u ∧ Tendsto φ atTop (𝓝 e)} with hE
  have hdV := contDiffOn_derivV hJ hV
  have hddc : ContinuousOn (deriv (deriv V)) J :=
    hdV.continuousOn_deriv_of_isOpen hJ le_rfl
  have hiso : ∀ e ∈ E, ∃ ε > 0, ∀ e' ∈ E, |e' - e| < ε → e' = e := by
    rintro e ⟨he, φ, p, u, hT, hl⟩
    have h0 := (hT.end_facts hk hJ hV hm he hl).2.2
    have hneg : -4 * k ^ 2 * m ^ 2 < deriv (deriv V) e := by
      have : 0 < 4 * k ^ 2 * m ^ 2 := by positivity
      linarith
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hddc.continuousAt (hJ.mem_nhds he)).eventually (lt_mem_nhds hneg))
    refine ⟨ε, hε, ?_⟩
    rintro e' ⟨he', φ', p', u', hT', hl'⟩ hd
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ, hle⟩ := hT'.ends_spaced hk hJ hJ' hV hm hT he' he hl' hl hlt
      have := hball (y := ξ) (by
        rw [Real.dist_eq]; rw [abs_lt] at hd ⊢; constructor <;> linarith [hξ.1, hξ.2])
      linarith
    · obtain ⟨ξ, hξ, hle⟩ := hT.ends_spaced hk hJ hJ' hV hm hT' he he' hl hl' hgt
      have := hball (y := ξ) (by
        rw [Real.dist_eq]; rw [abs_lt] at hd ⊢; constructor <;> linarith [hξ.1, hξ.2])
      linarith
  have hdisc : DiscreteTopology E := by
    refine discreteTopology_subtype_iff'.2 fun e he => ?_
    obtain ⟨ε, hε, h1⟩ := hiso e he
    refine ⟨Metric.ball e ε, Metric.isOpen_ball, ?_⟩
    ext x
    constructor
    · rintro ⟨h2, h3⟩
      exact h1 x h3 (by simpa [Real.dist_eq] using h2)
    · rintro rfl
      exact ⟨Metric.mem_ball_self hε, he⟩
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

theorem countable_tail_starts (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) (b : ℝ) {m : ℝ} (hm : 0 < m) :
    {q : ℝ | ∃ φ p u, Tail k J V b m φ p u ∧ u 0 = q}.Countable := by
  set E := {e : ℝ | e ∈ J ∧ ∃ φ p u, Tail k J V b m φ p u ∧ Tendsto φ atTop (𝓝 e)}
  have hsub : {q : ℝ | ∃ φ p u, Tail k J V b m φ p u ∧ u 0 = q} ⊆
      (⋃ e ∈ E, {q : ℝ | ∃ φ p u, Tail k J V b m φ p u ∧ Tendsto φ atTop (𝓝 e) ∧ u 0 = q}) ∪
      {q : ℝ | ∃ φ p u, Tail k J V b m φ p u ∧ (∀ e ∈ J, ¬ Tendsto φ atTop (𝓝 e)) ∧ u 0 = q} := by
    rintro q ⟨φ, p, u, hT, hq⟩
    by_cases hl : ∃ e ∈ J, Tendsto φ atTop (𝓝 e)
    · obtain ⟨e, he, hl⟩ := hl
      exact Or.inl (mem_biUnion (show e ∈ E from ⟨he, φ, p, u, hT, hl⟩) ⟨φ, p, u, hT, hl, hq⟩)
    · push Not at hl
      exact Or.inr ⟨φ, p, u, hT, hl, hq⟩
  refine Set.Countable.mono hsub (Set.Countable.union
    ((countable_ends hk hJ hJ' hV b hm).biUnion fun e _ => ?_) ?_)
  · refine Set.Subsingleton.countable ?_
    rintro _ ⟨φ, p, u, hT, hl, rfl⟩ _ ⟨φ', p', u', hT', hl', rfl⟩
    exact hT.unique_of_range hk hJ hJ' hV hm hT'
      (by rw [hT.range_of_limit hl, hT'.range_of_limit hl'])
  · refine Set.Subsingleton.countable ?_
    rintro _ ⟨φ, p, u, hT, hl, rfl⟩ _ ⟨φ', p', u', hT', hl', rfl⟩
    exact hT.unique_of_range hk hJ hJ' hV hm hT'
      (by rw [hT.range_of_no_limit hJ' hl, hT'.range_of_no_limit hJ' hl'])

/-- The states at which tails over rational points start. -/
def TailStates (k : ℝ) (J : Set ℝ) (V : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ (b : ℚ) (n : ℕ) (φ p u : ℝ → ℝ), Tail k J V b (1 / (n + 1)) φ p u ∧
    x = (φ 0, p 0, u 0)}

theorem countable_tailStates (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) : (TailStates k J V).Countable := by
  have hsub : TailStates k J V ⊆ ⋃ (b : ℚ) (n : ℕ),
      (fun q : ℝ => ((b : ℝ), Real.sqrt (2 * (V b + k * q ^ 2)), q)) ''
        {q : ℝ | ∃ φ p u, Tail k J V b (1 / (n + 1)) φ p u ∧ u 0 = q} := by
    rintro _ ⟨b, n, φ, p, u, hT, rfl⟩
    refine mem_iUnion₂.2 ⟨b, n, u 0, ⟨φ, p, u, hT, rfl⟩, ?_⟩
    have h1 := hT.energy 0 le_rfl
    rw [hT.start] at h1
    have h2 : 2 * (V b + k * u 0 ^ 2) = p 0 ^ 2 := by linarith
    simp only [h2, Real.sqrt_sq (hT.pos_p 0 le_rfl).le, hT.start]
  exact (countable_iUnion fun b : ℚ => countable_iUnion fun n : ℕ =>
    (countable_tail_starts hk hJ hJ' hV b (by positivity)).image _).mono hsub

/-- A good solution that ends up moving to the right passes through a tail state. -/
theorem Good.passes (h : Good k J V φ p u) {t : ℝ} (ht : 0 ≤ t) (hu : 0 < u t)
    (hp : ∀ y ≥ t, 0 < p y) : ∃ s ≥ 0, (φ s, p s, u s) ∈ TailStates k J V := by
  have hS := h.toSol
  have hmono : StrictMonoOn φ (Ici t) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici t)
      (hS.contφ.mono (Ici_subset_Ici.2 ht)) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hS.dφ' (ht.trans_lt hx)).deriv]; exact hp x (le_of_lt hx)
  have h1 : φ t < φ (t + 1) := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith)) (by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn h1
  obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc (by linarith : t ≤ t + 1)
    (hS.contφ.mono fun z hz => ht.trans hz.1) ⟨hb1.le, hb2.le⟩
  have hs0 : 0 ≤ s := ht.trans hs.1
  have hus : 0 < u s := hu.trans_le (hS.monoU (mem_Ici.2 ht) (mem_Ici.2 hs0) hs.1)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hus
  have hT : Tail k J V b (1 / (n + 1)) (fun y => φ (y + s)) (fun y => p (y + s))
      (fun y => u (y + s)) :=
    { h.shift hs0 with
      start := by simpa using hsb
      low := by simpa using hn.le
      pos_p := fun y hy => hp _ (by linarith [hs.1]) }
  exact ⟨s, hs0, b, n, _, _, _, hT, by simp⟩

/-! ### All solutions through one state -/

theorem exists_countable_cofinal (A : Set ℝ) :
    ∃ B ⊆ A, B.Countable ∧ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := by
  classical
  let c : ℚ → Set ℝ := fun r => if h : ∃ a ∈ A, (r : ℝ) < a then {h.choose} else ∅
  refine ⟨(⋃ r, c r) ∪ {a | IsGreatest A a}, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hx
      by_cases h : ∃ a ∈ A, (r : ℝ) < a
      · simp only [c, dite_eq_left h, mem_singleton_iff] at hr
        rw [hr]; exact h.choose_spec.1
      · simp only [c, dite_eq_right h] at hr; exact absurd hr (notMem_empty _)
    · exact hx.1
  · refine (countable_iUnion fun r => ?_).union (Set.Subsingleton.countable fun a ha b hb => ha.unique hb)
    by_cases h : ∃ a ∈ A, (r : ℝ) < a
    · simp only [c, dite_eq_left h]; exact countable_singleton _
    · simp only [c, dite_eq_right h]; exact countable_empty
  · intro a ha
    by_cases hg : IsGreatest A a
    · exact ⟨a, Or.inr hg, le_rfl⟩
    · obtain ⟨a', ha', hlt⟩ : ∃ a' ∈ A, a < a' := by
        by_contra hcon
        push Not at hcon
        exact hg ⟨ha, hcon⟩
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      have h : ∃ a ∈ A, (r : ℝ) < a := ⟨a', ha', hr2⟩
      refine ⟨h.choose, Or.inl (mem_iUnion.2 ⟨r, ?_⟩), (hr1.trans h.choose_spec.2).le⟩
      simp only [c, dite_eq_left h, mem_singleton_iff]

theorem null_through (hJ : IsOpen J) (hJ' : J.OrdConnected) (hV : ContDiffOn ℝ 2 V J)
    (hT : DifferentiableOn ℝ T J) (hf : DifferentiableOn ℝ f J) (hpos : ∀ x ∈ J, 0 < f x)
    (q : ℝ × ℝ × ℝ) :
    volume {c : ℝ | ∃ φ p u, Good k J V φ p u ∧ Matched T f φ p u 0 c ∧
      ∃ t ≥ 0, (φ t, p t, u t) = q} = 0 := by
  classical
  obtain ⟨B, hBA, hBc, hcof⟩ := exists_countable_cofinal
    {t : ℝ | 0 ≤ t ∧ ∃ φ p u, Good k J V φ p u ∧ (φ t, p t, u t) = q}
  have hB : ∀ t : B, ∃ φ p u, Good k J V φ p u ∧ (φ t, p t, u t) = q := fun t => (hBA t.2).2
  choose Φ P U hG hq using hB
  have : Countable B := hBc.to_subtype
  refine measure_mono_null ?_ (measure_iUnion_null fun t : B =>
    null_of_solution hT hf hJ hpos (hG t).toSol)
  rintro c ⟨φ, p, u, hg, hm, t, ht, hqt⟩
  obtain ⟨t', ht', hle⟩ := hcof t ⟨ht, φ, p, u, hg, hqt⟩
  refine mem_iUnion.2 ⟨⟨t', ht'⟩, t' - t, by linarith, ?_⟩
  have hsh := (hG ⟨t', ht'⟩).shift (s := t' - t) (by linarith)
  have hq' := hq ⟨t', ht'⟩
  rw [← hqt] at hq'
  simp only [Prod.mk.injEq] at hq'
  have key := hg.toSol.unique hJ hJ' hV hsh.toSol ht
    ⟨by simpa using hq'.1.symm, by simpa using hq'.2.1.symm, by simpa using hq'.2.2.symm⟩ 0 le_rfl
  simp only [zero_add] at key
  unfold Matched at hm ⊢
  rw [← key.1, ← key.2.1, ← key.2.2]
  exact hm

/-! ### The theorem -/

theorem null_good (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) (hT : DifferentiableOn ℝ T J) (hf : DifferentiableOn ℝ f J)
    (hpos : ∀ x ∈ J, 0 < f x) :
    volume {c : ℝ | ∃ φ p u, Good k J V φ p u ∧ Matched T f φ p u 0 c} = 0 := by
  have hV' : ContDiffOn ℝ 2 (fun x => V (-x)) (-J) :=
    hV.comp contDiff_neg.contDiffOn (fun x hx => hx)
  have hJn : (-J).OrdConnected := ⟨fun a ha b hb c hc =>
    hJ'.out (show -b ∈ J from hb) (show -a ∈ J from ha) ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩⟩
  set P := TailStates k J V ∪
    (fun x : ℝ × ℝ × ℝ => (-x.1, -x.2.1, x.2.2)) '' TailStates k (-J) (fun x => V (-x)) with hP
  have hPc : P.Countable := (countable_tailStates hk hJ hJ' hV).union
    ((countable_tailStates hk hJ.neg hJn hV').image _)
  refine measure_mono_null (t := _ ∪ _) ?_ (measure_union_null
    (null_stationary hk hJ hV hT hf hpos)
    ((measure_biUnion_null_iff hPc).2 fun q _ => null_through (k := k) hJ hJ' hV hT hf hpos q))
  rintro c ⟨φ, p, u, hg, hm⟩
  have hS := hg.toSol
  by_cases hn : ∃ y ≥ 0, p y ≠ 0
  · right
    obtain ⟨t, ht, hut, hs⟩ := eventually_sign hk hJ hJ' hV hg hn
    rcases hs with hs | hs
    · obtain ⟨s, hs0, hmem⟩ := hg.passes ht hut hs
      exact mem_biUnion (show _ ∈ P from Or.inl hmem) ⟨φ, p, u, hg, hm, s, hs0, rfl⟩
    · obtain ⟨s, hs0, hmem⟩ := hg.neg.passes ht hut (fun y hy => neg_pos.2 (hs y hy))
      exact mem_biUnion (show (φ s, p s, u s) ∈ P from Or.inr ⟨_, hmem, by simp⟩)
        ⟨φ, p, u, hg, hm, s, hs0, rfl⟩
  · left
    push Not at hn
    have hd1 : deriv V (φ 1) = 0 := by
      have h1 : HasDerivAt p 0 1 := (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun y (hy : 0 < y) => hn y hy.le)
      have h2 := (hS.dp' one_pos).unique h1
      simpa [hn 1 zero_le_one] using h2
    have hconst := hS.rest_eq hJ hJ' hV zero_le_one (hn 1 zero_le_one) hd1
    obtain ⟨t, ht, hut⟩ := hg.pos
    have e0 := hconst 0 le_rfl
    have et := hconst t ht
    refine ⟨φ 0, hS.mem 0 le_rfl, u 0, ?_, ?_, ?_, hm.1, ?_⟩
    · rw [e0.2, ← et.2]; exact hut
    · rw [e0.1]; exact hd1
    · have := hS.energy 0 le_rfl
      rw [hn 0 le_rfl] at this; linarith
    · have := hm.2
      rw [hn 0 le_rfl] at this; linarith

/-- **Theorem B.** With one bulk scalar, the set of brane vacuum energies that can be hidden
has Lebesgue measure zero. -/
theorem hidden_null {κ : ℝ} (hκ : 0 < κ) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) (hT : DifferentiableOn ℝ T J) (hf : DifferentiableOn ℝ f J)
    (hpos : ∀ x ∈ J, 0 < f x) :
    volume {c : ℝ | Hidden κ J V T f c} = 0 := by
  refine measure_mono_null ?_ (null_good (k := κ ^ 2 / 6) (by positivity) hJ hJ' hV hT hf hpos)
  rintro c ⟨a, H, φ, p, h, h1, h2, h3, h4⟩
  refine ⟨φ, p, _, good_of_flat hκ h h3 h4, ?_, h2⟩
  show -6 * H 0 / κ ^ 2 = _
  rw [h1]; field_simp

end FlatBrane
