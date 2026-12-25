import FlatBrane.Turning

/-! Lemmas 3, 4 and 5: end points of solutions that move in one direction. -/

open MeasureTheory Set Filter Topology Pointwise

namespace FlatBrane

variable {k : ℝ} {J : Set ℝ} {V T f : ℝ → ℝ} {φ p u φ₁ p₁ u₁ φ₂ p₂ u₂ : ℝ → ℝ}

/-- A tail over `b`: at time `0` the solution is at `b`, with `u ≥ m`, and `p > 0` for ever. -/
structure Tail (k : ℝ) (J : Set ℝ) (V : ℝ → ℝ) (b m : ℝ) (φ p u : ℝ → ℝ) : Prop extends
    Good k J V φ p u where
  start : φ 0 = b
  low : m ≤ u 0
  pos_p : ∀ y ≥ 0, 0 < p y

theorem not_bdd_of_deriv_ge {g g' : ℝ → ℝ} {a c C : ℝ} (hc : 0 < c)
    (hd : ∀ y ≥ a, HasDerivAt g (g' y) y) (hl : ∀ y ≥ a, c ≤ g' y) (hb : ∀ y ≥ a, g y ≤ C) :
    False := by
  have key : ∀ y ≥ a, c * (y - a) ≤ g y - g a := fun y hy =>
    (convex_Ici a).mul_sub_le_image_sub_of_le_deriv
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hd z (interior_subset hz)).deriv]; exact hl z (interior_subset hz))
      a (mem_Ici.2 le_rfl) y (mem_Ici.2 hy) hy
  have hga : g a ≤ C := hb a le_rfl
  have h1 := key (a + (C - g a) / c + 1) (by have : 0 ≤ (C - g a) / c := div_nonneg (by linarith) hc.le
                                             linarith)
  have h2 := hb (a + (C - g a) / c + 1) (by have : 0 ≤ (C - g a) / c := div_nonneg (by linarith) hc.le
                                            linarith)
  have h3 : c * (a + (C - g a) / c + 1 - a) = (C - g a) + c := by field_simp; ring
  linarith

theorem Good.tendsto_u (h : Good k J V φ p u) :
    ∃ U, Tendsto u atTop (𝓝 U) ∧ ∀ y ≥ 0, u y ≤ U := by
  obtain ⟨C, hC⟩ := h.bdd
  have hm : Monotone fun y => u (max 0 y) := fun a b hab =>
    h.toSol.monoU (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _)) (max_le_max le_rfl hab)
  have hb : BddAbove (range fun y => u (max 0 y)) :=
    ⟨C, by rintro _ ⟨y, rfl⟩; exact hC _ (le_max_left _ _)⟩
  refine ⟨_, (tendsto_atTop_ciSup hm hb).congr' ?_, fun y hy => ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    rw [max_eq_right hy]
  · have := le_ciSup hb y
    simpa [max_eq_right hy] using this

section Tail
variable {b m : ℝ}

theorem Tail.strictMono (h : Tail k J V b m φ p u) : StrictMonoOn φ (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) h.toSol.contφ
  intro x hx
  rw [interior_Ici] at hx
  rw [(h.toSol.dφ' hx).deriv]
  exact h.pos_p x (le_of_lt hx)

theorem Tail.low' (h : Tail k J V b m φ p u) {y : ℝ} (hy : 0 ≤ y) : m ≤ u y :=
  h.low.trans (h.toSol.monoU (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy)

theorem Tail.lt_end (h : Tail k J V b m φ p u) {e : ℝ} (hl : Tendsto φ atTop (𝓝 e)) {y : ℝ}
    (hy : 0 ≤ y) : φ y < e := by
  have h1 : φ y < φ (y + 1) :=
    h.strictMono (mem_Ici.2 hy) (mem_Ici.2 (by linarith)) (by linarith)
  have h2 : φ (y + 1) ≤ e := by
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop (y + 1)] with z hz
    exact h.strictMono.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hz
  linarith

/-- Lemma 3: facts at an end point inside `J`. -/
theorem Tail.end_facts (hk : 0 < k) (hJ : IsOpen J) (hV : ContDiffOn ℝ 2 V J)
    {e : ℝ} (hm : 0 < m) (h : Tail k J V b m φ p u) (he : e ∈ J)
    (hl : Tendsto φ atTop (𝓝 e)) :
    Tendsto p atTop (𝓝 0) ∧ deriv V e = 0 ∧ 0 ≤ deriv (deriv V) e := by
  have hS := h.toSol
  obtain ⟨U, hU, hUb⟩ := h.toGood.tendsto_u
  have hVc : ContinuousAt V e := hV.continuousOn.continuousAt (hJ.mem_nhds he)
  have hdV := contDiffOn_derivV hJ hV
  have hdVc : ContinuousAt (deriv V) e := hdV.continuousOn.continuousAt (hJ.mem_nhds he)
  have hp : Tendsto p atTop (𝓝 (Real.sqrt (2 * (V e + k * U ^ 2)))) := by
    have h1 : Tendsto (fun y => Real.sqrt (2 * (V (φ y) + k * u y ^ 2))) atTop
        (𝓝 (Real.sqrt (2 * (V e + k * U ^ 2)))) :=
      (Real.continuous_sqrt.tendsto _).comp
        (((hVc.tendsto.comp hl).add ((hU.pow 2).const_mul k)).const_mul 2)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    have h2 := hS.energy y hy
    rw [show 2 * (V (φ y) + k * u y ^ 2) = p y ^ 2 by linarith]
    exact Real.sqrt_sq (h.pos_p y hy).le
  have hp0 : Tendsto p atTop (𝓝 0) := by
    rcases (Real.sqrt_nonneg (2 * (V e + k * U ^ 2))).eq_or_lt with h0 | hpos
    · rwa [← h0] at hp
    · exfalso
      obtain ⟨a, ha⟩ := eventually_atTop.1 (hp.eventually (lt_mem_nhds (half_lt_self hpos)))
      exact not_bdd_of_deriv_ge (g := φ) (g' := p) (a := max a 1) (C := e) (half_pos hpos)
        (fun y hy => hS.dφ' (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hy)))
        (fun y hy => (ha y ((le_max_left _ _).trans hy)).le)
        (fun y hy => (h.lt_end hl (zero_le_one.trans ((le_max_right _ _).trans hy))).le)
  have hp' : Tendsto (fun y => 4 * k * u y * p y + deriv V (φ y)) atTop (𝓝 (deriv V e)) := by
    have := ((hU.const_mul (4 * k)).mul hp0).add (hdVc.tendsto.comp hl)
    simpa using this
  have hd0 : deriv V e = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨a, ha⟩ := eventually_atTop.1 (hp'.eventually (gt_mem_nhds
        (show deriv V e < deriv V e / 2 by linarith)))
      exact not_bdd_of_deriv_ge (g := fun y => -p y) (a := max a 1) (C := 0)
        (show 0 < -(deriv V e / 2) by linarith)
        (fun y hy => (hS.dp' (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hy))).neg)
        (fun y hy => neg_le_neg (ha y ((le_max_left _ _).trans hy)).le)
        (fun y hy => by
          have := h.pos_p y (zero_le_one.trans ((le_max_right _ _).trans hy)); linarith)
    · obtain ⟨a, ha⟩ := eventually_atTop.1 (hp'.eventually (lt_mem_nhds (half_lt_self hpos)))
      obtain ⟨a', ha'⟩ := eventually_atTop.1 (hp0.eventually (gt_mem_nhds (zero_lt_one)))
      exact not_bdd_of_deriv_ge (g := p) (a := max (max a a') 1) (C := 1) (half_pos hpos)
        (fun y hy => hS.dp' (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hy)))
        (fun y hy => (ha y (((le_max_left _ _).trans (le_max_left _ _)).trans hy)).le)
        (fun y hy => (ha' y (((le_max_right _ _).trans (le_max_left _ _)).trans hy)).le)
  refine ⟨hp0, hd0, ?_⟩
  by_contra hcon
  push Not at hcon
  have hdd : HasDerivAt (deriv V) (deriv (deriv V) e) e :=
    ((hdV.differentiableOn one_ne_zero).differentiableAt (hJ.mem_nhds he)).hasDerivAt
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hdd).eventually (gt_mem_nhds hcon)
  have hleft : ∀ᶠ x in 𝓝[<] e, 0 < deriv V x := by
    have h1 : ∀ᶠ x in 𝓝[<] e, slope (deriv V) e x < 0 :=
      hsl.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hxe
    rw [slope_def_field, hd0, sub_zero] at hx
    have hxe' : x - e < 0 := sub_neg.2 hxe
    by_contra hc
    push Not at hc
    have := div_nonneg_of_nonpos hc hxe'.le
    linarith
  have hφl : Tendsto φ atTop (𝓝[<] e) := tendsto_nhdsWithin_iff.2
    ⟨hl, by filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy using h.lt_end hl hy⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hφl.eventually hleft)
  have hmono : MonotoneOn p (Ici (max a 1)) := by
    have hpos : ∀ y ∈ Ici (max a 1), 0 < y := fun y hy =>
      lt_of_lt_of_le one_pos ((le_max_right a 1).trans hy)
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y hy => (hS.dp' (hpos y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hS.dp' (hpos y (interior_subset hy))).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    have hy' := interior_subset hy
    rw [(hS.dp' (hpos y hy')).deriv]
    have h1 := ha y ((le_max_left _ _).trans hy')
    have h2 := h.pos_p y (hpos y hy').le
    have h3 := hm.trans_le (h.low' (hpos y hy').le)
    positivity
  have hc0 : 0 ≤ max a 1 := zero_le_one.trans (le_max_right _ _)
  have hge : p (max a 1) ≤ 0 := by
    refine ge_of_tendsto hp0 ?_
    filter_upwards [eventually_ge_atTop (max a 1)] with y hy
    exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  linarith [h.pos_p _ hc0]

/-- The time as a function of the field. -/
theorem Tail.inverse (h : Tail k J V b m φ p u) :
    ∃ ψ : ℝ → ℝ, (∀ y ≥ 0, ψ (φ y) = y) ∧ ∀ y > 0, HasDerivAt ψ (p y)⁻¹ (φ y) := by
  have hS := h.toSol
  have hinj : InjOn φ (Ici 0) := h.strictMono.injOn
  let ψ := Function.invFunOn φ (Ici 0)
  have hψ : ∀ y ≥ 0, ψ (φ y) = y := fun y hy => hinj.leftInvOn_invFunOn (mem_Ici.2 hy)
  refine ⟨ψ, hψ, fun y hy => ?_⟩
  have hnear : φ '' Ioi 0 ∈ 𝓝 (φ y) := by
    have hy2 : 0 < y / 2 := by linarith
    have hc : ContinuousOn φ (Icc (y / 2) (y + 1)) := hS.contφ.mono fun z hz => hy2.le.trans hz.1
    have h1 : φ (y / 2) < φ y := h.strictMono (mem_Ici.2 hy2.le) (mem_Ici.2 hy.le) (by linarith)
    have h2 : φ y < φ (y + 1) := h.strictMono (mem_Ici.2 hy.le) (mem_Ici.2 (by linarith)) (by linarith)
    refine mem_of_superset (Icc_mem_nhds h1 h2) fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (by linarith) hc hx
    exact ⟨z, hy2.trans_le hz.1, rfl⟩
  have hcont : ContinuousAt ψ (φ y) := by
    refine continuousAt_of_monotoneOn_of_image_mem_nhds (s := φ '' Ioi 0) ?_ hnear ?_
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ hac
      rw [hψ a (le_of_lt ha), hψ c (le_of_lt hc)]
      exact (h.strictMono.le_iff_le (mem_Ici.2 (le_of_lt ha)) (mem_Ici.2 (le_of_lt hc))).1 hac
    · rw [hψ y hy.le]
      refine mem_of_superset (Ioi_mem_nhds hy) fun z hz => ?_
      exact ⟨φ z, ⟨z, hz, rfl⟩, hψ z (le_of_lt hz)⟩
  refine HasDerivAt.of_local_left_inverse (f := φ) hcont ?_ (h.pos_p y hy.le).ne' ?_
  · rw [hψ y hy.le]; exact hS.dφ' hy
  · filter_upwards [hnear] with x hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hψ z (le_of_lt hz)]

/-- Two tails over `b` that meet are equal at time `0`. -/
theorem Tail.eq_of_meet (hJ : IsOpen J) (hJ' : J.OrdConnected) (hV : ContDiffOn ℝ 2 V J)
    (h₁ : Tail k J V b m φ₁ p₁ u₁) (h₂ : Tail k J V b m φ₂ p₂ u₂) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (e : φ₁ s = φ₂ t) (eu : u₁ s = u₂ t) : u₁ 0 = u₂ 0 := by
  have ht := hs.trans hst
  have ep : p₁ s = p₂ t := by
    have e1 := h₁.toSol.energy s hs
    have e2 := h₂.toSol.energy t ht
    rw [e, eu] at e1
    have : p₁ s ^ 2 = p₂ t ^ 2 := by linarith
    exact (sq_eq_sq₀ (h₁.pos_p s hs).le (h₂.pos_p t ht).le).1 this
  have hsh := h₂.toGood.shift (s := t - s) (by linarith)
  have key := h₁.toSol.unique hJ hJ' hV hsh.toSol hs
    ⟨by simpa using e, by simpa using ep, by simpa using eu⟩ 0 le_rfl
  have h0 : φ₂ (t - s) = φ₂ 0 := by
    have := key.1
    simp only [zero_add] at this
    rw [← this, h₁.start, h₂.start]
  have hts : t - s = 0 := h₂.strictMono.injOn (mem_Ici.2 (by linarith)) (mem_Ici.2 le_rfl) h0
  have := key.2.2
  simpa [hts] using this

theorem Tail.no_gap (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) (hm : 0 < m)
    (h₁ : Tail k J V b m φ₁ p₁ u₁) (h₂ : Tail k J V b m φ₂ p₂ u₂)
    (e : φ₂ '' Ici 0 ⊆ φ₁ '' Ici 0) (hne : u₁ 0 ≠ u₂ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (est : φ₁ s = φ₂ t) (hlt : u₁ s < u₂ t) : False := by
  obtain ⟨ψ, hψ, hψ'⟩ := h₁.inverse
  have hS₁ := h₁.toSol
  have hS₂ := h₂.toSol
  -- the time `Y y` at which solution 1 is where solution 2 is at time `y`
  have hY : ∀ y > 0, 0 < ψ (φ₂ y) ∧ φ₁ (ψ (φ₂ y)) = φ₂ y := by
    intro y hy
    obtain ⟨z, hz, hze⟩ := e ⟨y, mem_Ici.2 hy.le, rfl⟩
    have hz0 : 0 < z := by
      refine lt_of_le_of_ne hz fun h0 => ?_
      rw [← h0, h₁.start, ← h₂.start] at hze
      have := h₂.strictMono (mem_Ici.2 le_rfl) (mem_Ici.2 hy.le) hy
      linarith
    rw [← hze, hψ z hz]; exact ⟨hz0, rfl⟩
  set D : ℝ → ℝ := fun y => u₂ y - u₁ (ψ (φ₂ y)) with hD
  have hDd : ∀ y > 0, HasDerivAt D
      (2 * p₂ y ^ 2 - 2 * p₁ (ψ (φ₂ y)) ^ 2 * ((p₁ (ψ (φ₂ y)))⁻¹ * p₂ y)) y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hY y hy
    have a1 : HasDerivAt ψ (p₁ (ψ (φ₂ y)))⁻¹ (φ₂ y) := by
      have := hψ' _ h1; rwa [h2] at this
    have a2 : HasDerivAt (fun y => ψ (φ₂ y)) ((p₁ (ψ (φ₂ y)))⁻¹ * p₂ y) y := a1.comp y (hS₂.dφ' hy)
    exact (hS₂.du' hy).sub (HasDerivAt.comp y (hS₁.du' h1) a2)
  have hDne : ∀ y > 0, D y ≠ 0 := by
    intro y hy h0
    obtain ⟨h1, h2⟩ := hY y hy
    have h3 : u₁ (ψ (φ₂ y)) = u₂ y := by simp only [hD] at h0; linarith
    rcases le_total (ψ (φ₂ y)) y with hle | hle
    · exact hne (h₁.eq_of_meet hJ hJ' hV h₂ h1.le hle h2 h3)
    · exact hne (h₂.eq_of_meet hJ hJ' hV h₁ hy.le hle h2.symm h3.symm).symm
  have hDt : 0 < D t := by
    simp only [hD]
    rw [← est, hψ s hs.le]; linarith
  have hDpos : ∀ y ≥ t, 0 < D y := by
    intro y hy
    by_contra hcon
    push Not at hcon
    have hc : ContinuousOn D (Ici t) := fun z hz =>
      (hDd z (ht.trans_le hz)).continuousAt.continuousWithinAt
    obtain ⟨z, hz, hze⟩ := isPreconnected_Ici.intermediate_value (mem_Ici.2 hy)
      (mem_Ici.2 (le_refl t)) hc ⟨hcon, hDt.le⟩
    exact hDne z (ht.trans_le hz) hze
  have hbound : ∀ y ≥ t, 4 * k * m * D y ≤
      2 * p₂ y ^ 2 - 2 * p₁ (ψ (φ₂ y)) ^ 2 * ((p₁ (ψ (φ₂ y)))⁻¹ * p₂ y) := by
    intro y hy
    have hy0 := ht.trans_le hy
    obtain ⟨h1, h2⟩ := hY y hy0
    have q1 := h₁.pos_p _ h1.le
    have q2 := h₂.pos_p y hy0.le
    have e1 := hS₁.energy _ h1.le
    have e2 := hS₂.energy y hy0.le
    rw [h2] at e1
    have hd := hDpos y hy
    have m1 := h₁.low' h1.le
    have m2 := h₂.low' hy0.le
    simp only [hD] at hd ⊢
    set P := p₁ (ψ (φ₂ y))
    set W := u₁ (ψ (φ₂ y))
    have h3 : 2 * P ^ 2 * (P⁻¹ * p₂ y) = 2 * P * p₂ y := by field_simp
    rw [h3]
    have h4 : p₂ y ^ 2 - P ^ 2 = 2 * k * ((u₂ y - W) * (u₂ y + W)) := by linarith
    have h5 : (u₂ y - W) * (2 * m) ≤ (u₂ y - W) * (u₂ y + W) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * k by linarith)
    nlinarith [sq_nonneg (p₂ y - P)]
  have hDmono : ∀ y ≥ t, D t ≤ D y := by
    intro y hy
    have : MonotoneOn D (Ici t) := monotoneOn_of_deriv_nonneg (convex_Ici t)
      (fun z hz => (hDd z (ht.trans_le hz)).continuousAt.continuousWithinAt)
      (fun z hz => (hDd z (ht.trans_le (interior_subset hz))).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        have hz' := interior_subset hz
        rw [(hDd z (ht.trans_le hz')).deriv]
        have := hDpos z hz'
        exact le_trans (by positivity) (hbound z hz'))
    exact this (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  obtain ⟨C, hC⟩ := h₂.bdd
  refine not_bdd_of_deriv_ge (g := D) (a := t) (c := 4 * k * m * D t) (C := C - m) (by positivity)
    (fun y hy => hDd y (ht.trans_le hy))
    (fun y hy => (mul_le_mul_of_nonneg_left (hDmono y hy) (by positivity)).trans (hbound y hy))
    fun y hy => ?_
  have h1 := hC y (ht.le.trans hy)
  have h2 := h₁.low' (hY y (ht.trans_le hy)).1.le
  simp only [hD]; linarith

/-- Lemma 4: two tails over `b` that cover the same field values start at the same `u`. -/
theorem Tail.unique_of_range (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) (hm : 0 < m)
    (h₁ : Tail k J V b m φ₁ p₁ u₁) (h₂ : Tail k J V b m φ₂ p₂ u₂)
    (e : φ₁ '' Ici 0 = φ₂ '' Ici 0) : u₁ 0 = u₂ 0 := by
  by_contra hne
  obtain ⟨s, hs, hse⟩ : φ₂ 1 ∈ φ₁ '' Ici 0 := e ▸ ⟨1, mem_Ici.2 zero_le_one, rfl⟩
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs fun h0 => ?_
    rw [← h0, h₁.start, ← h₂.start] at hse
    have := h₂.strictMono (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) one_pos
    linarith
  rcases lt_trichotomy (u₁ s) (u₂ 1) with hlt | heq | hgt
  · exact h₁.no_gap hk hJ hJ' hV hm h₂ e.ge hne hs0 one_pos hse hlt
  · rcases le_total s 1 with hle | hle
    · exact hne (h₁.eq_of_meet hJ hJ' hV h₂ hs0.le hle hse heq)
    · exact hne (h₂.eq_of_meet hJ hJ' hV h₁ zero_le_one hle hse.symm heq.symm).symm
  · exact h₂.no_gap hk hJ hJ' hV hm h₁ e.le (Ne.symm hne) one_pos hs0 hse.symm hgt

/-- Lemma 5: between two end points `V''` drops to `-4k²m²`. -/
theorem Tail.ends_spaced (hk : 0 < k) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hV : ContDiffOn ℝ 2 V J) {e₁ e₂ : ℝ} (hm : 0 < m)
    (h₁ : Tail k J V b m φ₁ p₁ u₁) (h₂ : Tail k J V b m φ₂ p₂ u₂)
    (he₁ : e₁ ∈ J) (he₂ : e₂ ∈ J) (l₁ : Tendsto φ₁ atTop (𝓝 e₁))
    (l₂ : Tendsto φ₂ atTop (𝓝 e₂)) (hlt : e₁ < e₂) :
    ∃ ξ ∈ Icc e₁ e₂, deriv (deriv V) ξ ≤ -4 * k ^ 2 * m ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hS := h₂.toSol
  obtain ⟨-, hd1, -⟩ := h₁.end_facts hk hJ hV hm he₁ l₁
  obtain ⟨hp0, -, -⟩ := h₂.end_facts hk hJ hV hm he₂ l₂
  have hdV := contDiffOn_derivV hJ hV
  have hsubJ : Icc e₁ e₂ ⊆ J := hJ'.out he₁ he₂
  have hV' : ∀ x ∈ Icc e₁ e₂, -(4 * k ^ 2 * m ^ 2) * (x - e₁) ≤ deriv V x := by
    intro x hx
    have := (convex_Icc e₁ e₂).mul_sub_le_image_sub_of_le_deriv (f := deriv V)
      (C := -(4 * k ^ 2 * m ^ 2)) (hdV.continuousOn.mono hsubJ)
      ((hdV.differentiableOn one_ne_zero).mono (interior_subset.trans hsubJ))
      (fun z hz => by have := hcon z (interior_subset hz); linarith)
      e₁ ⟨le_rfl, hlt.le⟩ x hx hx.1
    rw [hd1] at this; linarith
  obtain ⟨y₁, hy₁, hye⟩ : ∃ y₁ ≥ 0, φ₂ y₁ = e₁ := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 (l₂.eventually (lt_mem_nhds hlt))
    have hb : φ₂ 0 ≤ e₁ := by
      rw [h₂.start, ← h₁.start]; exact (h₁.lt_end l₁ le_rfl).le
    have hc : ContinuousOn φ₂ (Icc 0 (max a 0)) := hS.contφ.mono fun z hz => hz.1
    obtain ⟨z, hz, hze⟩ := intermediate_value_Icc (le_max_right a 0) hc
      ⟨hb, (ha _ (le_max_left _ _)).le⟩
    exact ⟨z, hz.1, hze⟩
  set l := 2 * k * m with hl
  have hlpos : 0 < l := by positivity
  set r : ℝ → ℝ := fun y => (p₂ y - l * (φ₂ y - e₁)) * Real.exp (-l * y) with hr
  have hmono : MonotoneOn r (Ici y₁) := by
    have hd : ∀ y > y₁, HasDerivAt r ((4 * k * u₂ y * p₂ y + deriv V (φ₂ y) - l * p₂ y) *
        Real.exp (-l * y) + (p₂ y - l * (φ₂ y - e₁)) * (Real.exp (-l * y) * (-l))) y := by
      intro y hy
      have hy0 : 0 < y := lt_of_le_of_lt hy₁ hy
      have a1 := (hS.dp' hy0).sub (((hS.dφ' hy0).sub_const e₁).const_mul l)
      have a2 : HasDerivAt (fun y => Real.exp (-l * y)) (Real.exp (-l * y) * (-l)) y := by
        simpa using ((hasDerivAt_id y).const_mul (-l)).exp
      exact a1.mul a2
    have hsub : Ici y₁ ⊆ Ici 0 := Ici_subset_Ici.2 hy₁
    refine monotoneOn_of_deriv_nonneg (convex_Ici y₁) ?_ ?_ ?_
    · exact ((hS.contp.mono hsub).sub (continuousOn_const.mul
        ((hS.contφ.mono hsub).sub continuousOn_const))).mul (by fun_prop)
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : y₁ < y := hy
      have hy0 : 0 ≤ y := hy₁.trans hy'.le
      rw [(hd y hy').deriv]
      have b1 : e₁ ≤ φ₂ y := by
        rw [← hye]; exact h₂.strictMono.monotoneOn (mem_Ici.2 hy₁) (mem_Ici.2 hy0) hy'.le
      have b2 := hV' (φ₂ y) ⟨b1, (h₂.lt_end l₂ hy0).le⟩
      have b3 : 4 * k * m * p₂ y ≤ 4 * k * u₂ y * p₂ y := by
        have := h₂.low' hy0
        have := (h₂.pos_p y hy0).le
        gcongr
      have b4 : 0 ≤ 4 * k * u₂ y * p₂ y + deriv V (φ₂ y) - l * p₂ y -
          l * (p₂ y - l * (φ₂ y - e₁)) := by
        have : l * (l * (φ₂ y - e₁)) = 4 * k ^ 2 * m ^ 2 * (φ₂ y - e₁) := by rw [hl]; ring
        have h7 : 2 * (l * p₂ y) = 4 * k * m * p₂ y := by rw [hl]; ring
        nlinarith
      have := mul_nonneg b4 (Real.exp_pos (-l * y)).le
      linarith
  have hpos : ∀ y ≥ y₁, l * (φ₂ y - e₁) < p₂ y := by
    intro y hy
    have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
    have h2 : 0 < r y₁ := by
      simp only [hr, hye, sub_self, mul_zero, sub_zero]
      exact mul_pos (h₂.pos_p y₁ hy₁) (Real.exp_pos _)
    have h3 : 0 < (p₂ y - l * (φ₂ y - e₁)) * Real.exp (-l * y) := h2.trans_le h1
    have := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 h3
    linarith
  have hlim : l * (e₂ - e₁) ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((l₂.sub_const e₁).const_mul l) hp0 ?_
    filter_upwards [eventually_ge_atTop y₁] with y hy using (hpos y hy).le
  have : 0 < l * (e₂ - e₁) := mul_pos hlpos (by linarith)
  linarith

end Tail

end FlatBrane
