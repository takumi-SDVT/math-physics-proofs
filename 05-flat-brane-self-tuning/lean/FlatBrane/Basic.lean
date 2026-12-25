import Mathlib

/-!
# Flat branes with one bulk scalar: the set of brane vacuum energies has measure zero

Paper proof: `one_scalar_and_convergent.md`, Theorem B.

Units: `k = κ²/6`, `u = -H/k = -6H/κ²`, `p = φ'`.
-/

open MeasureTheory Set Filter Topology Pointwise

namespace FlatBrane

/-! ## The physical statement -/

/-- A flat, reflection-symmetric brane solution on `y ≥ 0`, for the metric
`a(y)² η + dy²`, with field space the open interval `J` (canonical kinetic term).
`H` is `a'/a` and `p` is `φ'`. -/
structure FlatSolution (κ : ℝ) (J : Set ℝ) (V : ℝ → ℝ) (a H φ p : ℝ → ℝ) : Prop where
  a_pos : ∀ y ≥ 0, 0 < a y
  mem : ∀ y ≥ 0, φ y ∈ J
  da : ∀ y ≥ 0, HasDerivWithinAt a (H y * a y) (Ici 0) y
  dφ : ∀ y ≥ 0, HasDerivWithinAt φ (p y) (Ici 0) y
  /-- scalar equation `φ'' + 4Hφ' = V'(φ)` -/
  dp : ∀ y ≥ 0, HasDerivWithinAt p (-4 * H y * p y + deriv V (φ y)) (Ici 0) y
  /-- Einstein equation `H' = -κ² φ'²/3` -/
  dH : ∀ y ≥ 0, HasDerivWithinAt H (-κ ^ 2 / 3 * p y ^ 2) (Ici 0) y
  /-- Einstein equation `6H² = κ²(φ'²/2 - V)` -/
  constraint : ∀ y ≥ 0, 6 * H y ^ 2 = κ ^ 2 * (p y ^ 2 / 2 - V (φ y))

/-- `c` can be hidden: there is a solution that satisfies the junction conditions for the
brane tension `T + c f`, with `H` bounded (implied by bounded curvature) and with finite
`∫ a²` (finite four-dimensional Planck mass). -/
def Hidden (κ : ℝ) (J : Set ℝ) (V T f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ a H φ p : ℝ → ℝ, FlatSolution κ J V a H φ p ∧
    H 0 = -κ ^ 2 / 6 * (T (φ 0) + c * f (φ 0)) ∧
    p 0 = (deriv T (φ 0) + c * deriv f (φ 0)) / 2 ∧
    (∃ C, ∀ y ≥ 0, |H y| ≤ C) ∧
    IntegrableOn (fun y => a y ^ 2) (Ioi 0)

/-! ## The first-order system -/

/-- The system in the variables `(φ, p, u)`. -/
structure Sol (k : ℝ) (J : Set ℝ) (V : ℝ → ℝ) (φ p u : ℝ → ℝ) : Prop where
  mem : ∀ y ≥ 0, φ y ∈ J
  dφ : ∀ y ≥ 0, HasDerivWithinAt φ (p y) (Ici 0) y
  dp : ∀ y ≥ 0, HasDerivWithinAt p (4 * k * u y * p y + deriv V (φ y)) (Ici 0) y
  du : ∀ y ≥ 0, HasDerivWithinAt u (2 * p y ^ 2) (Ici 0) y
  energy : ∀ y ≥ 0, p y ^ 2 / 2 - V (φ y) = k * u y ^ 2

/-- Good: `u` is bounded above and is positive somewhere. -/
structure Good (k : ℝ) (J : Set ℝ) (V : ℝ → ℝ) (φ p u : ℝ → ℝ) : Prop extends
    Sol k J V φ p u where
  bdd : ∃ C, ∀ y ≥ 0, u y ≤ C
  pos : ∃ y ≥ 0, 0 < u y

/-- The junction conditions at time `t`, for the constant `c`. -/
def Matched (T f : ℝ → ℝ) (φ p u : ℝ → ℝ) (t c : ℝ) : Prop :=
  u t = T (φ t) + c * f (φ t) ∧ p t = (deriv T (φ t) + c * deriv f (φ t)) / 2

variable {k : ℝ} {J : Set ℝ} {V T f : ℝ → ℝ} {φ p u φ₁ p₁ u₁ φ₂ p₂ u₂ : ℝ → ℝ}

theorem Sol.contφ (h : Sol k J V φ p u) : ContinuousOn φ (Ici 0) :=
  fun y hy => (h.dφ y hy).continuousWithinAt
theorem Sol.contp (h : Sol k J V φ p u) : ContinuousOn p (Ici 0) :=
  fun y hy => (h.dp y hy).continuousWithinAt
theorem Sol.contu (h : Sol k J V φ p u) : ContinuousOn u (Ici 0) :=
  fun y hy => (h.du y hy).continuousWithinAt
theorem Sol.dφ' (h : Sol k J V φ p u) {y : ℝ} (hy : 0 < y) : HasDerivAt φ (p y) y :=
  (h.dφ y hy.le).hasDerivAt (Ici_mem_nhds hy)
theorem Sol.dp' (h : Sol k J V φ p u) {y : ℝ} (hy : 0 < y) :
    HasDerivAt p (4 * k * u y * p y + deriv V (φ y)) y :=
  (h.dp y hy.le).hasDerivAt (Ici_mem_nhds hy)
theorem Sol.du' (h : Sol k J V φ p u) {y : ℝ} (hy : 0 < y) : HasDerivAt u (2 * p y ^ 2) y :=
  (h.du y hy.le).hasDerivAt (Ici_mem_nhds hy)

theorem Sol.monoU (h : Sol k J V φ p u) : MonotoneOn u (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) h.contu
  · intro x hx
    rw [interior_Ici] at hx
    exact (h.du' hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(h.du' hx).deriv]; positivity

theorem good_of_flat {κ : ℝ} (hκ : 0 < κ) {a H : ℝ → ℝ} (h : FlatSolution κ J V a H φ p)
    (hb : ∃ C, ∀ y ≥ 0, |H y| ≤ C) (hi : IntegrableOn (fun y => a y ^ 2) (Ioi 0)) :
    Good (κ ^ 2 / 6) J V φ p (fun y => -6 * H y / κ ^ 2) := by
  have hκ2 : κ ^ 2 ≠ 0 := by positivity
  refine { mem := h.mem, dφ := h.dφ, dp := ?_, du := ?_, energy := ?_, bdd := ?_, pos := ?_ }
  · intro y hy
    refine (h.dp y hy).congr_deriv ?_
    field_simp
  · intro y hy
    refine (((h.dH y hy).const_mul (-6)).div_const (κ ^ 2)).congr_deriv ?_
    field_simp; ring
  · intro y hy
    have := h.constraint y hy
    field_simp at this ⊢
    nlinarith [this]
  · obtain ⟨C, hC⟩ := hb
    refine ⟨6 * C / κ ^ 2, fun y hy => ?_⟩
    have := (abs_le.1 (hC y hy)).1
    show -6 * H y / κ ^ 2 ≤ 6 * C / κ ^ 2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · by_contra hcon
    push Not at hcon
    have hH : ∀ y ≥ 0, 0 ≤ H y := by
      intro y hy
      have h1 := hcon y hy
      by_contra hneg
      push Not at hneg
      have : 0 < -6 * H y / κ ^ 2 := div_pos (by linarith) (by positivity)
      linarith
    have hmono : MonotoneOn a (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y hy => (h.da y hy).continuousWithinAt)
      · intro x hx
        rw [interior_Ici] at hx
        exact ((h.da x (le_of_lt hx)).hasDerivAt (Ici_mem_nhds hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [((h.da x (le_of_lt hx)).hasDerivAt (Ici_mem_nhds hx)).deriv]
        exact mul_nonneg (hH x (le_of_lt hx)) (h.a_pos x (le_of_lt hx)).le
    have h0 := h.a_pos 0 le_rfl
    have : IntegrableOn (fun _ : ℝ => a 0 ^ 2) (Ioi 0) := by
      refine Integrable.mono' hi aestronglyMeasurable_const ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
      have h2 : a 0 ≤ a y := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (le_of_lt hy)) (le_of_lt hy)
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
    rw [integrableOn_const_iff] at this
    rcases this with h3 | h3
    · have : a 0 ^ 2 ≠ 0 := by positivity
      exact this (by simpa using h3)
    · simp at h3

theorem Good.shift (h : Good k J V φ p u) {s : ℝ} (hs : 0 ≤ s) :
    Good k J V (fun y => φ (y + s)) (fun y => p (y + s)) (fun y => u (y + s)) := by
  have key : ∀ {g : ℝ → ℝ} {g' : ℝ} {y : ℝ}, 0 ≤ y → HasDerivWithinAt g g' (Ici 0) (y + s) →
      HasDerivWithinAt (fun y => g (y + s)) g' (Ici 0) y := by
    intro g g' y hy hg
    have h1 : HasDerivWithinAt (fun y : ℝ => y + s) 1 (Ici 0) y :=
      (hasDerivWithinAt_id y _).add_const s
    have := hg.comp y h1 (fun z hz => by simp only [mem_Ici] at *; linarith)
    exact (by simpa using this : HasDerivWithinAt (g ∘ fun y => y + s) g' (Ici 0) y)
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨t, ht, hut⟩ := h.pos
  refine ⟨⟨fun y hy => h.mem _ (by linarith), fun y hy => key hy (h.dφ _ (by linarith)),
    fun y hy => key hy (h.dp _ (by linarith)), fun y hy => key hy (h.du _ (by linarith)),
    fun y hy => h.energy _ (by linarith)⟩, ⟨C, fun y hy => hC _ (by linarith)⟩, ⟨t, ht, ?_⟩⟩
  exact hut.trans_le (h.toSol.monoU (mem_Ici.2 ht) (mem_Ici.2 (by linarith)) (by linarith))

/-- Reflection `φ ↦ -φ`. -/
theorem Good.neg (h : Good k J V φ p u) :
    Good k (-J) (fun x => V (-x)) (fun y => -φ y) (fun y => -p y) u := by
  refine ⟨⟨fun y hy => by simpa using h.mem y hy, fun y hy => (h.dφ y hy).neg, fun y hy => ?_,
    fun y hy => by simpa using h.du y hy, fun y hy => by simpa using h.energy y hy⟩, h.bdd, h.pos⟩
  refine (h.dp y hy).neg.congr_deriv ?_
  rw [deriv_comp_neg]; simp; ring

/-- The vector field of the first-order system. -/
noncomputable def field (k : ℝ) (V : ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.2.1, 4 * k * x.2.2 * x.2.1 + deriv V x.1, 2 * x.2.1 ^ 2)

theorem contDiffOn_derivV (hJ : IsOpen J) (hV : ContDiffOn ℝ 2 V J) : ContDiffOn ℝ 1 (deriv V) J :=
  ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hJ).1 (by simpa [one_add_one_eq_two] using hV)).2.2

theorem contDiffOn_field (hJ : IsOpen J) (hV : ContDiffOn ℝ 2 V J) :
    ContDiffOn ℝ 1 (field k V) (J ×ˢ univ) := by
  have h1 : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ => deriv V x.1) (J ×ˢ univ) :=
    (contDiffOn_derivV hJ hV).comp contDiff_fst.contDiffOn (fun x hx => hx.1)
  unfold field
  refine ContDiffOn.prodMk (by fun_prop) (ContDiffOn.prodMk (ContDiffOn.add (by fun_prop) h1) (by fun_prop))

theorem Sol.traj (h : Sol k J V φ p u) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (fun y => (φ y, p y, u y)) (field k V (φ y, p y, u y)) (Ici 0) y :=
  (h.dφ y hy).prodMk ((h.dp y hy).prodMk (h.du y hy))

theorem Sol.unique_Icc (hJ : IsOpen J) (hJ' : J.OrdConnected) (hV : ContDiffOn ℝ 2 V J)
    (h₁ : Sol k J V φ₁ p₁ u₁) (h₂ : Sol k J V φ₂ p₂ u₂) {b : ℝ} (hb : 0 ≤ b) :
    ∃ (K : NNReal) (s : Set (ℝ × ℝ × ℝ)), LipschitzOnWith K (field k V) s ∧
      ∀ y ∈ Icc 0 b, (φ₁ y, p₁ y, u₁ y) ∈ s ∧ (φ₂ y, p₂ y, u₂ y) ∈ s := by
  have hc : IsCompact (Icc (0:ℝ) b) := isCompact_Icc
  have hsub : Icc (0:ℝ) b ⊆ Ici 0 := fun y hy => hy.1
  let S : Set ℝ := φ₁ '' Icc 0 b ∪ φ₂ '' Icc 0 b
  have hS : IsCompact S := (hc.image_of_continuousOn (h₁.contφ.mono hsub)).union
    (hc.image_of_continuousOn (h₂.contφ.mono hsub))
  have hSne : S.Nonempty := ⟨φ₁ 0, Or.inl ⟨0, ⟨le_rfl, hb⟩, rfl⟩⟩
  have hSJ : S ⊆ J := by
    rintro x (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [h₁.mem y hy.1, h₂.mem y hy.1]
  let P : Set (ℝ × ℝ) := (fun y => (p₁ y, u₁ y)) '' Icc 0 b ∪ (fun y => (p₂ y, u₂ y)) '' Icc 0 b
  have hP : IsCompact P :=
    (hc.image_of_continuousOn ((h₁.contp.mono hsub).prodMk (h₁.contu.mono hsub))).union
    (hc.image_of_continuousOn ((h₂.contp.mono hsub).prodMk (h₂.contu.mono hsub)))
  obtain ⟨R, hR⟩ := hP.isBounded.subset_closedBall 0
  have hKJ : Icc (sInf S) (sSup S) ⊆ J :=
    hJ'.out (hSJ (hS.sInf_mem hSne)) (hSJ (hS.sSup_mem hSne))
  have hSI : S ⊆ Icc (sInf S) (sSup S) := subset_Icc_csInf_csSup hS.bddBelow hS.bddAbove
  obtain ⟨K, hK⟩ := ((contDiffOn_field (k := k) hJ hV).mono
    (prod_mono hKJ (subset_univ (Metric.closedBall (0 : ℝ × ℝ) R)))).exists_lipschitzOnWith
    one_ne_zero ((convex_Icc _ _).prod (convex_closedBall _ _))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  exact ⟨K, _, hK, fun y hy => ⟨⟨hSI (Or.inl ⟨y, hy, rfl⟩), hR (Or.inl ⟨y, hy, rfl⟩)⟩,
    ⟨hSI (Or.inr ⟨y, hy, rfl⟩), hR (Or.inr ⟨y, hy, rfl⟩)⟩⟩⟩

/-- Uniqueness, forwards and backwards on `[0, ∞)`. -/
theorem Sol.unique (hJ : IsOpen J) (hJ' : J.OrdConnected) (hV : ContDiffOn ℝ 2 V J)
    (h₁ : Sol k J V φ₁ p₁ u₁) (h₂ : Sol k J V φ₂ p₂ u₂) {t : ℝ} (ht : 0 ≤ t)
    (e : φ₁ t = φ₂ t ∧ p₁ t = p₂ t ∧ u₁ t = u₂ t) :
    ∀ y ≥ 0, φ₁ y = φ₂ y ∧ p₁ y = p₂ y ∧ u₁ y = u₂ y := by
  intro y hy
  have hb : 0 < max t y + 1 := by have := le_max_left t y; linarith
  obtain ⟨K, s, hK, hs⟩ := Sol.unique_Icc hJ hJ' hV h₁ h₂ hb.le
  have c1 : ContinuousOn (fun y => (φ₁ y, p₁ y, u₁ y)) (Icc 0 (max t y + 1)) :=
    fun z hz => ((h₁.traj hz.1).continuousWithinAt).mono (fun w hw => hw.1)
  have c2 : ContinuousOn (fun y => (φ₂ y, p₂ y, u₂ y)) (Icc 0 (max t y + 1)) :=
    fun z hz => ((h₂.traj hz.1).continuousWithinAt).mono (fun w hw => hw.1)
  have hy' : y ∈ Icc 0 (max t y + 1) := ⟨hy, by have := le_max_right t y; linarith⟩
  have key : EqOn (fun y => (φ₁ y, p₁ y, u₁ y)) (fun y => (φ₂ y, p₂ y, u₂ y))
      (Icc 0 (max t y + 1)) := by
    rcases ht.eq_or_lt with rfl | ht0
    · refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => field k V) (s := fun _ => s)
        (K := K) (fun _ _ => hK) c1 ?_ (fun z hz => (hs z ⟨hz.1, hz.2.le⟩).1) c2 ?_
        (fun z hz => (hs z ⟨hz.1, hz.2.le⟩).2) (by simp [e.1, e.2.1, e.2.2])
      · exact fun z hz => (h₁.traj hz.1).mono (Ici_subset_Ici.2 hz.1)
      · exact fun z hz => (h₂.traj hz.1).mono (Ici_subset_Ici.2 hz.1)
    · refine ODE_solution_unique_of_mem_Icc (v := fun _ => field k V) (s := fun _ => s)
        (K := K) (t₀ := t) (fun _ _ => hK) ⟨ht0, by have := le_max_left t y; linarith⟩ c1 ?_
        (fun z hz => (hs z ⟨hz.1.le, hz.2.le⟩).1) c2 ?_
        (fun z hz => (hs z ⟨hz.1.le, hz.2.le⟩).2) (by simp [e.1, e.2.1, e.2.2])
      · exact fun z hz => (h₁.traj hz.1.le).hasDerivAt (Ici_mem_nhds hz.1)
      · exact fun z hz => (h₂.traj hz.1.le).hasDerivAt (Ici_mem_nhds hz.1)
  have := key hy'
  simp only [Prod.mk.injEq] at this
  exact this

end FlatBrane
