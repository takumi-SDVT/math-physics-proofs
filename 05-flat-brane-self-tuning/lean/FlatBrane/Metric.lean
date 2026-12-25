import FlatBrane.Null

/-! The theorem for a general metric `G(φ) dφ²` on field space, and a check that `Hidden`
can hold. -/

open MeasureTheory Set Filter Topology Pointwise

namespace FlatBrane

/-- A flat, reflection-symmetric brane solution, with kinetic term `½ G(φ) φ'²`; `v` is `φ'`. -/
structure FlatSolutionG (κ : ℝ) (J : Set ℝ) (G V : ℝ → ℝ) (a H φ v : ℝ → ℝ) : Prop where
  a_pos : ∀ y ≥ 0, 0 < a y
  mem : ∀ y ≥ 0, φ y ∈ J
  da : ∀ y ≥ 0, HasDerivWithinAt a (H y * a y) (Ici 0) y
  dφ : ∀ y ≥ 0, HasDerivWithinAt φ (v y) (Ici 0) y
  /-- scalar equation `φ'' + ½ (G'/G) φ'² + 4Hφ' = V'/G` -/
  dv : ∀ y ≥ 0, HasDerivWithinAt v (-(deriv G (φ y) / (2 * G (φ y))) * v y ^ 2 - 4 * H y * v y
    + deriv V (φ y) / G (φ y)) (Ici 0) y
  /-- Einstein equation `H' = -κ² G φ'²/3` -/
  dH : ∀ y ≥ 0, HasDerivWithinAt H (-κ ^ 2 / 3 * (G (φ y) * v y ^ 2)) (Ici 0) y
  /-- Einstein equation `6H² = κ²(½ G φ'² - V)` -/
  constraint : ∀ y ≥ 0, 6 * H y ^ 2 = κ ^ 2 * (G (φ y) * v y ^ 2 / 2 - V (φ y))

/-- `c` can be hidden, for the field-space metric `G`. The junction condition for the scalar is
`G φ'(0+) = ½ U'`. -/
def HiddenG (κ : ℝ) (J : Set ℝ) (G V T f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ a H φ v : ℝ → ℝ, FlatSolutionG κ J G V a H φ v ∧
    H 0 = -κ ^ 2 / 6 * (T (φ 0) + c * f (φ 0)) ∧
    G (φ 0) * v 0 = (deriv T (φ 0) + c * deriv f (φ 0)) / 2 ∧
    (∃ C, ∀ y ≥ 0, |H y| ≤ C) ∧
    IntegrableOn (fun y => a y ^ 2) (Ioi 0)

variable {J : Set ℝ} {G V T f : ℝ → ℝ}

/-- Arc length on field space: a coordinate `S` with `S' = √G`, and its inverse `ψ`. -/
theorem exists_arclength (hJ : IsOpen J) (hJ' : J.OrdConnected) (hG : ContDiffOn ℝ 1 G J)
    (hpos : ∀ x ∈ J, 0 < G x) :
    ∃ S ψ : ℝ → ℝ, (∀ x ∈ J, HasDerivAt S (Real.sqrt (G x)) x) ∧ (∀ x ∈ J, ψ (S x) = x) ∧
      IsOpen (S '' J) ∧ (S '' J).OrdConnected ∧
      (∀ x ∈ J, HasDerivAt ψ (Real.sqrt (G x))⁻¹ (S x)) ∧ ContDiffOn ℝ 2 ψ (S '' J) := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨id, id, by simp, by simp, by simp, by simpa using ordConnected_empty, by simp, by simp⟩
  have hsqrt : ContDiffOn ℝ 1 (fun x => Real.sqrt (G x)) J :=
    hG.sqrt fun x hx => (hpos x hx).ne'
  have hsub : ∀ {x}, x ∈ J → uIcc x₀ x ⊆ J := fun {x} hx => hJ'.uIcc_subset hx₀ hx
  set S : ℝ → ℝ := fun x => ∫ t in x₀..x, Real.sqrt (G t) with hS
  have hdS : ∀ x ∈ J, HasDerivAt S (Real.sqrt (G x)) x := by
    intro x hx
    refine intervalIntegral.integral_hasDerivAt_right
      ((hsqrt.continuousOn.mono (hsub hx)).intervalIntegrable) ?_
      (hsqrt.continuousOn.continuousAt (hJ.mem_nhds hx))
    exact hsqrt.continuousOn.stronglyMeasurableAtFilter hJ x hx
  have hconv : Convex ℝ J := hJ'.convex
  have hcS : ContinuousOn S J := fun x hx => (hdS x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn S J := by
    refine strictMonoOn_of_deriv_pos hconv hcS fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hdS x hx').deriv]; exact Real.sqrt_pos.2 (hpos x hx')
  let ψ := Function.invFunOn S J
  have hψ : ∀ x ∈ J, ψ (S x) = x := fun x hx => hmono.injOn.leftInvOn_invFunOn hx
  have himg : ∀ x ∈ J, S '' J ∈ 𝓝 (S x) := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ x hx
    have m1 : x - ε / 2 ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have m2 : x + ε / 2 ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    refine mem_of_superset (Icc_mem_nhds (hmono m1 hx (by linarith)) (hmono hx m2 (by linarith))) ?_
    intro z hz
    obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc (by linarith) (hcS.mono (hJ'.out m1 m2)) hz
    exact ⟨w, hJ'.out m1 m2 hw, rfl⟩
  have hopen : IsOpen (S '' J) := isOpen_iff_mem_nhds.2 (by rintro _ ⟨x, hx, rfl⟩; exact himg x hx)
  have hord : (S '' J).OrdConnected :=
    (hJ'.isPreconnected.image S hcS).ordConnected
  have hdψ : ∀ x ∈ J, HasDerivAt ψ (Real.sqrt (G x))⁻¹ (S x) := by
    intro x hx
    have hcont : ContinuousAt ψ (S x) := by
      refine continuousAt_of_monotoneOn_of_image_mem_nhds (s := S '' J) ?_ (himg x hx) ?_
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ hac
        rw [hψ a ha, hψ c hc]
        exact (hmono.le_iff_le ha hc).1 hac
      · rw [hψ x hx]
        refine mem_of_superset (hJ.mem_nhds hx) fun z hz => ?_
        exact ⟨S z, ⟨z, hz, rfl⟩, hψ z hz⟩
    refine HasDerivAt.of_local_left_inverse (f := S) hcont ?_ (Real.sqrt_pos.2 (hpos x hx)).ne' ?_
    · rw [hψ x hx]; exact hdS x hx
    · filter_upwards [himg x hx] with z hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [hψ w hw]
  have hmaps : MapsTo ψ (S '' J) J := by rintro _ ⟨x, hx, rfl⟩; rw [hψ x hx]; exact hx
  have hdiff : DifferentiableOn ℝ ψ (S '' J) := by
    rintro _ ⟨x, hx, rfl⟩; exact (hdψ x hx).differentiableAt.differentiableWithinAt
  have hder : EqOn (deriv ψ) (fun z => (Real.sqrt (G (ψ z)))⁻¹) (S '' J) := by
    rintro _ ⟨x, hx, rfl⟩; simp only [hψ x hx]; exact (hdψ x hx).deriv
  have hinv : ContDiffOn ℝ 1 (fun x => (Real.sqrt (G x))⁻¹) J :=
    hsqrt.inv fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne'
  have hψ1 : ContDiffOn ℝ 1 ψ (S '' J) := by
    have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := 0) (f := ψ) hopen).2
      ⟨hdiff, by simp, by
        rw [contDiffOn_zero]
        exact ContinuousOn.congr (hinv.continuousOn.comp hdiff.continuousOn hmaps) hder⟩
    simpa using this
  have hψ2 : ContDiffOn ℝ 2 ψ (S '' J) := by
    have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := 1) (f := ψ) hopen).2
      ⟨hdiff, by simp, (hinv.comp hψ1 hmaps).congr hder⟩
    simpa [one_add_one_eq_two] using this
  exact ⟨S, ψ, hdS, hψ, hopen, hord, hdψ, hψ2⟩

/-- **Theorem B for every metric on a one-dimensional field space.** -/
theorem hiddenG_null {κ : ℝ} (hκ : 0 < κ) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hG : ContDiffOn ℝ 1 G J) (hGpos : ∀ x ∈ J, 0 < G x)
    (hV : ContDiffOn ℝ 2 V J) (hT : DifferentiableOn ℝ T J) (hf : DifferentiableOn ℝ f J)
    (hpos : ∀ x ∈ J, 0 < f x) :
    volume {c : ℝ | HiddenG κ J G V T f c} = 0 := by
  obtain ⟨S, ψ, hdS, hψ, hopen, hord, hdψ, hψ2⟩ := exists_arclength hJ hJ' hG hGpos
  have hmaps : MapsTo ψ (S '' J) J := by rintro _ ⟨x, hx, rfl⟩; rw [hψ x hx]; exact hx
  have hψd : DifferentiableOn ℝ ψ (S '' J) := hψ2.differentiableOn two_ne_zero
  have chain : ∀ {g : ℝ → ℝ}, DifferentiableOn ℝ g J → ∀ x ∈ J,
      deriv (g ∘ ψ) (S x) = deriv g x * (Real.sqrt (G x))⁻¹ := by
    intro g hg x hx
    have h1 : HasDerivAt g (deriv g x) (ψ (S x)) := by
      rw [hψ x hx]; exact (hg.differentiableAt (hJ.mem_nhds hx)).hasDerivAt
    exact (h1.comp (S x) (hdψ x hx)).deriv
  refine measure_mono_null ?_ (hidden_null (J := S '' J) (V := V ∘ ψ) (T := T ∘ ψ) (f := f ∘ ψ)
    hκ hopen hord (hV.comp hψ2 hmaps) (hT.comp hψd hmaps) (hf.comp hψd hmaps)
    (fun z hz => hpos _ (hmaps hz)))
  rintro c ⟨a, H, φ, v, h, h1, h2, h3, h4⟩
  have hsq : ∀ y ≥ 0, Real.sqrt (G (φ y)) ^ 2 = G (φ y) := fun y hy =>
    Real.sq_sqrt (hGpos _ (h.mem y hy)).le
  have hs0 : ∀ y ≥ 0, 0 < Real.sqrt (G (φ y)) := fun y hy => Real.sqrt_pos.2 (hGpos _ (h.mem y hy))
  refine ⟨a, H, fun y => S (φ y), fun y => Real.sqrt (G (φ y)) * v y,
    ⟨h.a_pos, fun y hy => ⟨φ y, h.mem y hy, rfl⟩, h.da, ?_, ?_, ?_, ?_⟩, ?_, ?_, h3, h4⟩
  · intro y hy
    exact (hdS _ (h.mem y hy)).comp_hasDerivWithinAt y (h.dφ y hy)
  · intro y hy
    have hx := h.mem y hy
    have dG : HasDerivAt G (deriv G (φ y)) (φ y) :=
      ((hG.differentiableOn one_ne_zero).differentiableAt (hJ.mem_nhds hx)).hasDerivAt
    have b1 := (dG.sqrt (hGpos _ hx).ne').comp_hasDerivWithinAt y (h.dφ y hy)
    refine (b1.mul (h.dv y hy)).congr_deriv ?_
    rw [chain (hV.differentiableOn two_ne_zero) _ hx]
    have e1 := hsq y hy
    have e2 := (hs0 y hy).ne'
    simp only [Function.comp]
    set r := Real.sqrt (G (φ y))
    rw [← e1]
    field_simp
    ring
  · intro y hy
    refine (h.dH y hy).congr_deriv ?_
    rw [mul_pow, hsq y hy]
  · intro y hy
    simp only [Function.comp, hψ _ (h.mem y hy), mul_pow, hsq y hy]
    exact h.constraint y hy
  · simp only [Function.comp, hψ _ (h.mem 0 le_rfl)]; exact h1
  · have hx := h.mem 0 le_rfl
    rw [chain hT _ hx, chain hf _ hx]
    have e1 := hsq 0 le_rfl
    have e2 := (hs0 0 le_rfl).ne'
    rw [← e1] at h2
    field_simp at h2 ⊢
    linarith

/-- The definition is not empty: the Randall–Sundrum brane with its tuned tension. -/
theorem hidden_randall_sundrum {κ : ℝ} (hκ : 0 < κ) :
    Hidden κ univ (fun _ => -6 / κ ^ 2) (fun _ => 0) (fun _ => 1) (6 / κ ^ 2) := by
  have hexp : ∀ y : ℝ, HasDerivAt (fun y => Real.exp (-y)) (-1 * Real.exp (-y)) y := by
    intro y
    simpa using (hasDerivAt_neg y).exp
  refine ⟨fun y => Real.exp (-y), fun _ => -1, fun _ => 0, fun _ => 0,
    ⟨fun y _ => Real.exp_pos _, fun _ _ => mem_univ _, fun y _ => (hexp y).hasDerivWithinAt,
      fun y _ => hasDerivWithinAt_const _ _ _, fun y _ => ?_, fun y _ => ?_, fun y _ => ?_⟩,
    ?_, by simp, ⟨1, fun y _ => by simp⟩, ?_⟩
  · simpa using hasDerivWithinAt_const y (Ici 0) (0:ℝ)
  · simpa using hasDerivWithinAt_const y (Ici 0) (-1:ℝ)
  · field_simp; norm_num
  · field_simp; norm_num
  · have : (fun y : ℝ => Real.exp (-y) ^ 2) = fun y => Real.exp (-2 * y) := by
      ext y; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [this]
    exact integrableOn_exp_mul_Ioi (by norm_num) 0

end FlatBrane
