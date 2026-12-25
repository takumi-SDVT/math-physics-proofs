import FlatBrane.Basic

/-! Lemmas 1 and 2: turning points, eventual monotonicity. -/

open MeasureTheory Set Filter Topology Pointwise

namespace FlatBrane

variable {k : ℝ} {J : Set ℝ} {V T f : ℝ → ℝ} {φ p u φ₁ p₁ u₁ φ₂ p₂ u₂ : ℝ → ℝ}

/-- A solution at rest once is at rest for ever. -/
theorem Sol.rest (hJ : IsOpen J) (hJ' : J.OrdConnected) (hV : ContDiffOn ℝ 2 V J)
    (h : Sol k J V φ p u) {s : ℝ} (hs : 0 ≤ s) (hp : p s = 0) (hd : deriv V (φ s) = 0) :
    ∀ y ≥ 0, p y = 0 := by
  have h2 : Sol k J V (fun _ => φ s) (fun _ => 0) (fun _ => u s) := by
    refine ⟨fun y _ => h.mem s hs, fun y _ => by simpa using hasDerivWithinAt_const y _ (φ s),
      fun y _ => ?_, fun y _ => ?_, fun y _ => ?_⟩
    · simpa [hd] using hasDerivWithinAt_const y (Ici 0) (0:ℝ)
    · simpa using hasDerivWithinAt_const y (Ici 0) (u s)
    · simpa [hp] using h.energy s hs
  exact fun y hy => (h.unique hJ hJ' hV h2 hs ⟨rfl, hp, rfl⟩ y hy).2.1

theorem Sol.rest_eq (hJ : IsOpen J) (hJ' : J.OrdConnected) (hV : ContDiffOn ℝ 2 V J)
    (h : Sol k J V φ p u) {s : ℝ} (hs : 0 ≤ s) (hp : p s = 0) (hd : deriv V (φ s) = 0) :
    ∀ y ≥ 0, φ y = φ s ∧ u y = u s := by
  have h2 : Sol k J V (fun _ => φ s) (fun _ => 0) (fun _ => u s) := by
    refine ⟨fun y _ => h.mem s hs, fun y _ => by simpa using hasDerivWithinAt_const y _ (φ s),
      fun y _ => ?_, fun y _ => ?_, fun y _ => ?_⟩
    · simpa [hd] using hasDerivWithinAt_const y (Ici 0) (0:ℝ)
    · simpa using hasDerivWithinAt_const y (Ici 0) (u s)
    · simpa [hp] using h.energy s hs
  intro y hy
  have := h.unique hJ hJ' hV h2 hs ⟨rfl, hp, rfl⟩ y hy
  exact ⟨this.1, this.2.2⟩

theorem Sol.deriv_ne (hJ : IsOpen J) (hJ' : J.OrdConnected) (hV : ContDiffOn ℝ 2 V J)
    (h : Sol k J V φ p u) (hn : ∃ y ≥ 0, p y ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hp : p s = 0) :
    deriv V (φ s) ≠ 0 := by
  intro hd
  obtain ⟨y, hy, hne⟩ := hn
  exact hne (h.rest hJ hJ' hV hs hp hd y hy)

theorem Sol.strictU (hJ : IsOpen J) (hJ' : J.OrdConnected) (hV : ContDiffOn ℝ 2 V J)
    (h : Sol k J V φ p u) (hn : ∃ y ≥ 0, p y ≠ 0) {s' s : ℝ} (h0 : 0 ≤ s') (hs : s' < s) :
    u s' < u s := by
  have hle : u s' ≤ u s := h.monoU (mem_Ici.2 h0) (mem_Ici.2 (h0.trans hs.le)) hs.le
  refine lt_of_le_of_ne hle fun he => ?_
  have hc : ∀ y ∈ Ioo s' s, u y = u s' := fun y hy => le_antisymm
    ((h.monoU (mem_Ici.2 (h0.trans hy.1.le)) (mem_Ici.2 (h0.trans hs.le)) hy.2.le).trans he.ge)
    (h.monoU (mem_Ici.2 h0) (mem_Ici.2 (h0.trans hy.1.le)) hy.1.le)
  have hp0 : ∀ y ∈ Ioo s' s, p y = 0 := by
    intro y hy
    have h1 : HasDerivAt u 0 y := (hasDerivAt_const y (u s')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) hc)
    have := (h.du' (h0.trans_lt hy.1)).unique h1
    simpa using this
  have hm : (s' + s) / 2 ∈ Ioo s' s := ⟨by linarith, by linarith⟩
  have hm0 : 0 < (s' + s) / 2 := h0.trans_lt hm.1
  have h1 : HasDerivAt p 0 ((s' + s) / 2) := (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) hp0)
  have h2 := (h.dp' hm0).unique h1
  rw [hp0 _ hm] at h2
  exact h.deriv_ne hJ hJ' hV hn hm0.le (hp0 _ hm) (by simpa using h2)

/-- Lemma 1: turning points lie on new ground. -/
theorem turn_new_ground (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) (h : Sol k J V φ p u) (hn : ∃ y ≥ 0, p y ≠ 0)
    {s' s : ℝ} (h0 : 0 ≤ s') (hs : s' < s) (hu : 0 < u s') (e : φ s' = φ s) :
    p s ≠ 0 := by
  intro hp
  have h1 := h.energy s' h0
  have h2 := h.energy s (h0.trans hs.le)
  have h3 := h.strictU hJ hJ' hV hn h0 hs
  rw [hp, ← e] at h2
  have h4 : u s' ^ 2 < u s ^ 2 := by nlinarith
  nlinarith [sq_nonneg (p s'), mul_lt_mul_of_pos_left h4 hk]

/-- If from time `t` on the field stays above its value at `t₀`, zeros of `p` are bounded. -/
theorem no_zeros_above (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) (h : Sol k J V φ p u) (hn : ∃ y ≥ 0, p y ≠ 0)
    {t₀ t : ℝ} (h0 : 0 ≤ t₀) (hu : 0 < u t₀) (ht : t₀ < t) (hab : ∀ y ≥ t, φ t₀ < φ y)
    (hz : ∀ s ≥ t, ∃ y ≥ s, p y = 0) : False := by
  have claim : ∀ s ≥ t, p s = 0 → ∀ y, t₀ ≤ y → y < s → φ y < φ s := by
    intro s hs hps y hy hys
    have hpos : ∀ z, t₀ ≤ z → 0 < u z := fun z hz =>
      hu.trans_le (h.monoU (mem_Ici.2 h0) (mem_Ici.2 (h0.trans hz)) hz)
    by_contra hcon
    push Not at hcon
    have hc : ContinuousOn φ (Icc t₀ y) := h.contφ.mono fun z hz => h0.trans hz.1
    obtain ⟨z, hz, hze⟩ := intermediate_value_Icc hy hc ⟨(hab s hs).le, hcon⟩
    exact turn_new_ground hk hJ hJ' hV h hn (h0.trans hz.1) (hz.2.trans_lt hys)
      (hpos z hz.1) hze hps
  obtain ⟨s₁, hs₁, hp₁⟩ := hz t le_rfl
  obtain ⟨s₂, hs₂, hp₂⟩ := hz (s₁ + 1) (by linarith)
  have hs1pos : 0 < s₁ := by linarith
  have hdφ : deriv φ =ᶠ[𝓝 s₁] p :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs1pos) fun y hy => (h.dφ' hy).deriv
  have hdd : deriv (deriv φ) s₁ = deriv V (φ s₁) := by
    rw [hdφ.deriv_eq, (h.dp' hs1pos).deriv, hp₁]; ring
  have hne := h.deriv_ne hJ hJ' hV hn hs1pos.le hp₁
  have hd0 : deriv φ s₁ = 0 := by rw [(h.dφ' hs1pos).deriv, hp₁]
  have hcont : ContinuousAt φ s₁ := (h.dφ' hs1pos).continuousAt
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hmax : IsLocalMax φ s₁ := isLocalMax_of_deriv_deriv_neg (by rw [hdd]; exact hneg) hd0 hcont
    obtain ⟨y, hy, hyle⟩ : ∃ y ∈ Ioo s₁ s₂, φ y ≤ φ s₁ := by
      have h1 : ∀ᶠ y in 𝓝[>] s₁, φ y ≤ φ s₁ := hmax.filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ y in 𝓝[>] s₁, y ∈ Ioo s₁ s₂ := Ioo_mem_nhdsGT (by linarith)
      obtain ⟨y, hy⟩ := (h1.and h2).exists
      exact ⟨y, hy.2, hy.1⟩
    have hc : ContinuousOn φ (Icc s₁ s₂) := h.contφ.mono fun z hz => hs1pos.le.trans hz.1
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y, hy.1.le, hy.2.le⟩ hc
    have h12 : φ s₁ < φ s₂ := claim s₂ (by linarith) hp₂ s₁ (by linarith) (by linarith)
    obtain ⟨m', hm', hmin', hle'⟩ : ∃ m' ∈ Ioo s₁ s₂, IsMinOn φ (Icc s₁ s₂) m' ∧ φ m' ≤ φ s₁ := by
      have hmy : φ m ≤ φ y := hmin ⟨hy.1.le, hy.2.le⟩
      by_cases hms : m = s₁
      · refine ⟨y, hy, fun z hz => ?_, hyle⟩
        have := hmin hz
        simp only [mem_ofPred_eq] at this ⊢
        rw [hms] at this; linarith
      · refine ⟨m, ⟨lt_of_le_of_ne hm.1 (Ne.symm hms), lt_of_le_of_ne hm.2 ?_⟩, hmin, by linarith⟩
        rintro rfl; linarith
    have hloc : IsLocalMin φ m' := hmin'.isLocalMin (Icc_mem_nhds hm'.1 hm'.2)
    have hpm : p m' = 0 := hloc.hasDerivAt_eq_zero (h.dφ' (hs1pos.trans hm'.1))
    have := claim m' (by linarith [hm'.1]) hpm s₁ (by linarith) hm'.1
    linarith
  · have hmin : IsLocalMin φ s₁ := isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos) hd0 hcont
    have h1 : ∀ᶠ y in 𝓝[<] s₁, φ s₁ ≤ φ y := hmin.filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ y in 𝓝[<] s₁, y ∈ Ioo t₀ s₁ := Ioo_mem_nhdsLT (by linarith)
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    have := claim s₁ hs₁ hp₁ y hy2.1.le hy2.2
    linarith

/-- Every visit to `φ t₀` costs a fixed amount of `u`. -/
theorem visit_cost (hk : 0 < k) (hJ : IsOpen J) (hV : ContDiffOn ℝ 2 V J) (h : Sol k J V φ p u)
    {t₀ : ℝ} (h0 : 0 ≤ t₀) (hu : 0 < u t₀) (hp : p t₀ ≠ 0) :
    ∃ δ > 0, ∀ t ≥ t₀, φ t = φ t₀ → u t + δ ≤ u (t + 1) := by
  have hq : 0 < p t₀ ^ 2 := by positivity
  have hVc : ContinuousAt V (φ t₀) :=
    (hV.continuousOn).continuousAt (hJ.mem_nhds (h.mem t₀ h0))
  obtain ⟨r, hr, hrV⟩ : ∃ r > 0, ∀ x, |x - φ t₀| ≤ r → V (φ t₀) - p t₀ ^ 2 / 4 < V x := by
    have := hVc.eventually (lt_mem_nhds (show V (φ t₀) - p t₀ ^ 2 / 4 < V (φ t₀) by linarith))
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨r / 2, by positivity, fun x hx => hb (by rw [Real.dist_eq]; linarith)⟩
  set η := |p t₀| / 2 with hη
  have hηpos : 0 < η := by positivity
  have hη2 : η ^ 2 = p t₀ ^ 2 / 4 := by rw [hη, div_pow, sq_abs]; norm_num
  have low : ∀ y ≥ t₀, |φ y - φ t₀| ≤ r → η ≤ |p y| := by
    intro y hy hyr
    have h1 := h.energy y (h0.trans hy)
    have h2 := h.energy t₀ h0
    have h3 := hrV _ hyr
    have h4 : u t₀ ^ 2 ≤ u y ^ 2 := by
      have := h.monoU (mem_Ici.2 h0) (mem_Ici.2 (h0.trans hy)) hy
      gcongr
    have h5 := mul_le_mul_of_nonneg_left h4 hk.le
    have h6 : η ^ 2 ≤ |p y| ^ 2 := by rw [sq_abs]; nlinarith
    exact (sq_le_sq₀ hηpos.le (abs_nonneg _)).1 h6
  refine ⟨min (2 * η ^ 2) (2 * η * r), by positivity, fun t ht hvis => ?_⟩
  have ht0 : 0 ≤ t := h0.trans ht
  have hsub : ∀ {b : ℝ}, Icc t b ⊆ Ici 0 := fun {b} z hz => ht0.trans hz.1
  by_cases hin : ∀ y ∈ Icc t (t + 1), |φ y - φ t₀| ≤ r
  · have := (convex_Icc t (t + 1)).mul_sub_le_image_sub_of_le_deriv (f := u) (C := 2 * η ^ 2)
      (h.contu.mono hsub)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (h.du' (ht0.trans_lt hx.1)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(h.du' (ht0.trans_lt hx.1)).deriv]
        have h1 := low x (ht.trans hx.1.le) (hin x ⟨hx.1.le, hx.2.le⟩)
        have h2 : η ^ 2 ≤ |p x| ^ 2 := by gcongr
        rw [sq_abs] at h2; linarith)
      t ⟨le_rfl, by linarith⟩ (t + 1) ⟨by linarith, le_rfl⟩ (by linarith)
    have := min_le_left (2 * η ^ 2) (2 * η * r)
    linarith
  · push Not at hin
    obtain ⟨y₁, hy₁, hr₁⟩ := hin
    have hK : IsCompact {y ∈ Icc t (t + 1) | r ≤ |φ y - φ t₀|} := by
      have hc : ContinuousOn (fun y => |φ y - φ t₀|) (Icc t (t + 1)) :=
        ((h.contφ.mono hsub).sub continuousOn_const).abs
      exact isCompact_Icc.of_isClosed_subset
        (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) (fun z hz => hz.1)
    obtain ⟨y₂, ⟨hy₂, hr₂⟩, hleast⟩ := hK.exists_isLeast ⟨y₁, hy₁, hr₁.le⟩
    have hin2 : ∀ y ∈ Ioo t y₂, |φ y - φ t₀| ≤ r := by
      intro y hy
      by_contra hcon
      push Not at hcon
      have := hleast ⟨⟨hy.1.le, hy.2.le.trans hy₂.2⟩, hcon.le⟩
      linarith [hy.2]
    have mono : ∀ σ : ℝ, |σ| = 1 → u t - 2 * η * (σ * φ t) ≤ u y₂ - 2 * η * (σ * φ y₂) := by
      intro σ hσ
      have : MonotoneOn (fun y => u y - 2 * η * (σ * φ y)) (Icc t y₂) := by
        have hd : ∀ x ∈ interior (Icc t y₂), HasDerivAt (fun y => u y - 2 * η * (σ * φ y))
            (2 * p x ^ 2 - 2 * η * (σ * p x)) x := by
          intro x hx
          rw [interior_Icc] at hx
          have hx0 : 0 < x := ht0.trans_lt hx.1
          exact (h.du' hx0).sub (((h.dφ' hx0).const_mul σ).const_mul (2 * η))
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_
          (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
        · exact (h.contu.mono hsub).sub
            (continuousOn_const.mul (continuousOn_const.mul (h.contφ.mono hsub)))
        · rw [(hd x hx).deriv]
          rw [interior_Icc] at hx
          have h1 := low x (ht.trans hx.1.le) (hin2 x hx)
          have h2 : σ * p x ≤ |p x| := by
            calc σ * p x ≤ |σ * p x| := le_abs_self _
              _ = |p x| := by rw [abs_mul, hσ, one_mul]
          have h3 : p x ^ 2 = |p x| * |p x| := by rw [← sq, sq_abs]
          have h4 : η * (σ * p x) ≤ |p x| * |p x| :=
            (mul_le_mul_of_nonneg_left h2 hηpos.le).trans
              (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          nlinarith
      exact this ⟨le_rfl, hy₂.1⟩ ⟨hy₂.1, le_rfl⟩ hy₂.1
    have m1 := mono 1 (by simp)
    have m2 := mono (-1) (by simp)
    rw [hvis] at m1 m2
    have h5 : u t + 2 * η * r ≤ u y₂ := by
      rcases le_abs.1 hr₂ with h6 | h6
      · have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * η by positivity); linarith
      · have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * η by positivity); linarith
    have h7 : u y₂ ≤ u (t + 1) :=
      h.monoU (mem_Ici.2 (ht0.trans hy₂.1)) (mem_Ici.2 (by linarith)) hy₂.2
    have := min_le_right (2 * η ^ 2) (2 * η * r)
    linarith

/-- Lemma 2: `p` has a fixed sign from some time on. -/
theorem eventually_sign (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) (h : Good k J V φ p u) (hn : ∃ y ≥ 0, p y ≠ 0) :
    ∃ t ≥ 0, 0 < u t ∧ ((∀ y ≥ t, 0 < p y) ∨ (∀ y ≥ t, p y < 0)) := by
  have hS := h.toSol
  obtain ⟨t₁, ht₁, hu₁⟩ := h.pos
  obtain ⟨t₀, ht₀, hp₀⟩ : ∃ t₀ ≥ t₁, p t₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : HasDerivAt p 0 (t₁ + 1) := (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith)) fun y (hy : t₁ < y) => hcon y hy.le)
    have h2 := (hS.dp' (by linarith : 0 < t₁ + 1)).unique h1
    have h3 := hcon (t₁ + 1) (by linarith)
    rw [h3] at h2
    exact hS.deriv_ne hJ hJ' hV hn (by linarith) h3 (by simpa using h2)
  have h0 : 0 ≤ t₀ := ht₁.trans ht₀
  have hu₀ : 0 < u t₀ := hu₁.trans_le (hS.monoU (mem_Ici.2 ht₁) (mem_Ici.2 h0) ht₀)
  obtain ⟨t, ht, hnz⟩ : ∃ t ≥ t₀, ∀ y ≥ t, p y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have visits : ∀ t ≥ t₀, ∃ t' ≥ t, φ t' = φ t₀ := by
      intro t ht
      by_contra hv
      push Not at hv
      have ht' : t₀ < t + 1 := by linarith
      have hconn : ContinuousOn φ (Ici (t + 1)) :=
        hS.contφ.mono fun z (hz : t + 1 ≤ z) => mem_Ici.2 (by linarith)
      have side : (∀ y ≥ t + 1, φ t₀ < φ y) ∨ (∀ y ≥ t + 1, φ y < φ t₀) := by
        by_contra hs
        push Not at hs
        obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hs
        have := isPreconnected_Ici.intermediate_value (mem_Ici.2 ha) (mem_Ici.2 hb) hconn
        obtain ⟨z, hz, hze⟩ := this ⟨ha', hb'⟩
        exact hv z (by have : t + 1 ≤ z := hz; linarith) hze
      have hz : ∀ s ≥ t + 1, ∃ y ≥ s, p y = 0 := fun s hs => hcon s (by linarith)
      rcases side with hs | hs
      · exact no_zeros_above hk hJ hJ' hV hS hn h0 hu₀ ht' hs hz
      · have hN := h.neg
        have hV' : ContDiffOn ℝ 2 (fun x => V (-x)) (-J) :=
          hV.comp contDiff_neg.contDiffOn (fun x hx => hx)
        have hJn : (-J).OrdConnected := ⟨fun a ha b hb c hc =>
          hJ'.out (show -b ∈ J from hb) (show -a ∈ J from ha) ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩⟩
        refine no_zeros_above hk hJ.neg hJn hV' hN.toSol ?_ h0 hu₀ ht'
          (fun y hy => neg_lt_neg (hs y hy)) ?_
        · obtain ⟨y, hy, hne⟩ := hn
          exact ⟨y, hy, neg_ne_zero.2 hne⟩
        · intro s hs'
          obtain ⟨y, hy, hy0⟩ := hz s hs'
          exact ⟨y, hy, by simp [hy0]⟩
    obtain ⟨δ, hδ, hcost⟩ := visit_cost hk hJ hV hS h0 hu₀ hp₀
    have grow : ∀ n : ℕ, ∃ t ≥ t₀, u t₀ + n * δ ≤ u t := by
      intro n
      induction n with
      | zero => exact ⟨t₀, le_rfl, by simp⟩
      | succ n ih =>
        obtain ⟨t, ht, hut⟩ := ih
        obtain ⟨t', ht', hv⟩ := visits t ht
        refine ⟨t' + 1, by linarith, ?_⟩
        have h1 := hcost t' (by linarith) hv
        have h2 := hS.monoU (mem_Ici.2 (h0.trans ht)) (mem_Ici.2 (by linarith)) ht'
        push_cast; linarith
    obtain ⟨C, hC⟩ := h.bdd
    obtain ⟨n, hn'⟩ := exists_nat_gt ((C - u t₀) / δ)
    obtain ⟨t, ht, hut⟩ := grow n
    have := hC t (h0.trans ht)
    rw [div_lt_iff₀ hδ] at hn'
    linarith
  have ht0 : 0 ≤ t := h0.trans ht
  refine ⟨t, ht0, hu₀.trans_le (hS.monoU (mem_Ici.2 h0) (mem_Ici.2 ht0) ht), ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hcon
  have hc : ContinuousOn p (Ici t) := hS.contp.mono fun z (hz : t ≤ z) => mem_Ici.2 (by linarith)
  obtain ⟨z, hz, hze⟩ := isPreconnected_Ici.intermediate_value (mem_Ici.2 ha) (mem_Ici.2 hb) hc
    ⟨ha', hb'⟩
  exact hnz z hz hze

end FlatBrane
