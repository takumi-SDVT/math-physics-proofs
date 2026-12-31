import A18Kernel
open A17 A17.Raw Real MeasureTheory Set
noncomputable section
namespace A18
variable {X : ℝ}
lemma ca (T δ : ℝ) : ContinuousOn (fun u => EA T (δ*u)) I := by
  by_cases h : δ = 0
  · simp [h,EA,continuousOn_const]
  refine ContinuousOn.congr (f:=fun u => 0.588 * (T / (π * |δ*u|)) ^ 2 *
    exp (-0.1065 * (T / (π * |δ*u|)) ^ 2)) ?_ ?_
  · fun_prop (disch:= intro x hx; have := ip hx; positivity)
  · intro u hu
    simp [EA,h,(ip hu).ne']
lemma ra (x : ℝ) : 1 - rhoA x ≠ 0 := by
  apply ne_of_gt
  rw [sub_pos, rhoA,exp_lt_one_iff]
  exact neg_neg_of_pos (by positivity)
lemma ce (q : ℕ) (T δ : ℝ) (hx : 0 < X) :
    ContinuousOn (fun u => err932N q T (δ*u) (X*u)) I := by
  have a := ca T δ
  have t (x : ℝ) : thetaD x ≠ 0 := by unfold thetaD; positivity
  have b : ContinuousOn (fun u => rhoA (δ*u)) I := by
    unfold rhoA
    fun_prop (disch:= intros; positivity)
  have c : ContinuousOn (fun u => thetaD (δ*u)) I := by
    unfold thetaD
    fun_prop (disch:= intros; positivity)
  unfold err932N errZ errNew E2b E2g Vb Vz
  by_cases h : q = 1 <;> simp only [h, if_true, if_false] <;>
    fun_prop (disch:= intro x hx'; have := ip hx'; first | apply ra | apply t | exact pow_ne_zero _ (ra _) | exact pow_ne_zero _ (t _) | positivity)
theorem contE {m d : ℕ} [NeZero m] [NeZero d] (h : m ∣ d) (β T δ : ℝ) (hx : 0 < X) :
    ContinuousOn (fun u => E h β T (X*u) (δ*u)) I := by
  unfold E
  exact continuousOn_const.add (continuousOn_finsetSum _ fun χ _ =>
    continuousOn_const.mul (continuousOn_const.add ((ce _ T δ hx).mul
      (continuousOn_const.mul continuousOn_id))))
#print axioms contE
end A18
