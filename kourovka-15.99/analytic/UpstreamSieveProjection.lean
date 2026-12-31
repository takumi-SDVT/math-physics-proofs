import InfiniteSieveJoin

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory

/-- The denominator convention of the pinned TG large-sieve major arcs. -/
def projectedQt (q : ℕ) : ℕ := if Even q then q else 2*q

lemma projectedQt_bounds (q : ℕ) : q≤projectedQt q ∧ projectedQt q≤2*q := by
  unfold projectedQt
  split_ifs <;> omega

/-- Exact rational projection, in an explicit form independent of imported TG
notation. This is the source-level seam required by the upstream adapter. -/
theorem projectedArcs_explicit {X Q α : ℝ} (hX : 0<X) (hQ : 0<Q)
    (hα : α∈projectedArcs X Q) :
    ∃ q : ℕ, 1≤q ∧ (projectedQt q:ℝ)≤2*Q ∧ ∃ a : ℤ, IsCoprime a (q:ℤ) ∧
      |α-(a:ℝ)/q|<30*Q/(projectedQt q*X) := by
  obtain ⟨r,hq,hr⟩:=hα
  have hqpos : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hqt : (projectedQt r.den:ℝ)≤2*r.den := by exact_mod_cast (projectedQt_bounds r.den).2
  have hqtp : (0:ℝ)<projectedQt r.den := by exact_mod_cast (lt_of_lt_of_le r.den_pos (projectedQt_bounds r.den).1)
  refine ⟨r.den,r.den_pos,by linarith,r.num,?_,?_⟩
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
  · have hcast : (r:ℝ)=(r.num:ℝ)/r.den := Rat.cast_def _
    rw [←hcast]
    apply hr.trans_le
    apply (div_le_div_iff₀ (mul_pos hqpos hX) (mul_pos hqtp hX)).2
    nlinarith only [mul_nonneg (show 0≤15*Q by positivity) (mul_nonneg hX.le (sub_nonneg.mpr hqt))]
/-- The remaining analytic transfer is pure restriction monotonicity.
The upstream major arcs and sieve theorem are explicit arguments. -/
theorem sieve_of_projected_subset (arcs : ℝ → ℝ → Set ℝ)
    (hsub : ∀ {X Q : ℝ}, 0<X → 0<Q → projectedArcs X Q⊆arcs X Q)
    (hS : ∀ {X Q : ℝ} (a : ℕ→ℂ),
      (∀ n, a n≠0 → n.Prime ∧ sqrt X<(n:ℝ)) →
      Summable (fun n=>‖a n‖) →
      1e5≤Q → (20000*Q)^2≤X/60 →
      2*Q≤(2*sqrt (X/60))^(0.6:ℝ) →
      (∫ α in Ioc (0:ℝ) 1 ∩ arcs X Q,‖A17Local.expTsum a α‖^2)≤
        sieveQuot X Q*(∑' n,‖a n‖^2)) : SieveInput := by
  intro X Q a hprime hsum hQ hx hρ
  have hQp : 0<Q := by linarith
  have hXp : 0<X := by nlinarith
  have hcont := (A17Local.continuous_expTsum hsum).norm.pow 2
  have hi : IntegrableOn (fun α=>‖A17Local.expTsum a α‖^2) (Ioc (0:ℝ) 1 ∩ arcs X Q) :=
    hcont.integrableOn_Icc.mono_set (inter_subset_left.trans Ioc_subset_Icc_self)
  have hm := setIntegral_mono_set hi (Filter.Eventually.of_forall (fun α=>sq_nonneg _))
    (Filter.Eventually.of_forall (inter_subset_inter_right _ (hsub hXp hQp)))
  exact hm.trans (hS a hprime hsum hQ hx hρ)

#print axioms projectedArcs_explicit
#print axioms sieve_of_projected_subset
end Kourovka.Analytic
