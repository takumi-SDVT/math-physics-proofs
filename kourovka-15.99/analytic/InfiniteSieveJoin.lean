import InfiniteMeasure
import InfiniteOmitNumeric
import ActualMinorL2Join

noncomputable section
namespace Kourovka.Analytic
open Real Set MeasureTheory ReducedDenominator A17Local
set_option maxHeartbeats 1000000

def sieveQuot (X Q : ℝ) : ℝ := (log (2*Q)+2)/(log (2*sqrt (X/60))+1.33258)

/-- Local interface: cor_12_2_5 with delta0=30, restricted to the smaller
rational arcs used in the projection. The exact upstream adapter is separate. -/
def SieveInput : Prop :=
  ∀ {X Q : ℝ} (a : ℕ→ℂ),
    (∀ n, a n≠0 → n.Prime ∧ sqrt X<(n:ℝ)) →
    Summable (fun n=>‖a n‖) →
    1e5≤Q → (20000*Q)^2≤X/60 →
    2*Q≤(2*sqrt (X/60))^(0.6:ℝ) →
    (∫ α in Ioc (0:ℝ) 1 ∩ projectedArcs X Q,‖expTsum a α‖^2)≤
      sieveQuot X Q*(∑' n,‖a n‖^2)

def sieveUpper (X R : ℝ) : ℝ :=
  sieveQuot X (205*R)*(X*A17.B2/4*(log X+0.4))

lemma sqrt_inner_eq {X : ℝ} (hX : 0<X) : 2*sqrt (X/60)=sqrt (X/15) := by
  calc
    _ = sqrt 4*sqrt (X/60) := by rw [show sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ)≤2)]]
    _ = _ := by rw [←sqrt_mul (by norm_num : (0:ℝ)≤4)]; congr 1; ring

lemma sieveQuot_eq {X R : ℝ} (hX : 0<X) :
    sieveQuot X (205*R)=(log (410*R)+2)/(0.5*log (X/15)+1.33258) := by
  unfold sieveQuot
  rw [sqrt_inner_eq hX, log_sqrt (by positivity),show (2*(205*R):ℝ)=410*R by ring]
  ring

lemma sieveQuot_nonneg {X R : ℝ} (hx : 1e33≤X) (hR : 300000≤R) :
    0≤sieveQuot X (205*R) := by
  rw [sieveQuot_eq (by linarith : 0<X)]
  have h1 : 0≤log (410*R) := log_nonneg (by linarith)
  have h2 : 0≤log (X/15) := log_nonneg (by linarith)
  exact div_nonneg (by linarith) (by linarith)

lemma sieveUpper_lower {X R : ℝ} (hx : 1e33≤X) (hR : 300000≤R) :
    X/4≤sieveUpper X R := by
  have hp : 0<X := by linarith
  have hlog : 0≤log X := log_nonneg (by linarith)
  have hl : 3≤log X := by
    apply (le_log_iff_exp_le hp).2
    rw [show (3:ℝ)=(3:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1≤(2.72:ℝ)) 3).trans (by norm_num; linarith)
  have hlo : 0≤log (410*R) := log_nonneg (by linarith)
  have hden : 0<0.5*log (X/15)+1.33258 := by
    linarith [log_nonneg (show 1≤X/15 by linarith)]
  have hs : 1≤(log X+0.4)/(0.5*log (X/15)+1.33258) := by
    apply (le_div_iff₀ hden).2
    rw [log_div hp.ne' (by norm_num)]
    linarith [log_nonneg (show (1:ℝ)≤15 by norm_num)]
  have hB : 0.5≤A17.B2 := by linarith [B2_lower]
  unfold sieveUpper
  rw [sieveQuot_eq hp]
  have hmul := mul_le_mul (by linarith : (2:ℝ)≤log (410*R)+2) hs (by norm_num) (by linarith)
  have hm := mul_le_mul_of_nonneg_right hmul (show 0≤X*A17.B2/4 by positivity)
  have hscale : X/4≤2*(X*A17.B2/4) := by nlinarith only [mul_le_mul_of_nonneg_left hB hp.le]
  simp only [mul_one] at hm
  refine hscale.trans (hm.trans_eq ?_)
  field_simp <;> ring

lemma expTsum_periodic (a : ℕ→ℂ) : Function.Periodic (expTsum a) 1 := by
  intro α
  apply tsum_congr
  intro n
  have he : e (n:ℝ)=1 := by
    unfold e
    push_cast
    rw [show (2*(Real.pi:ℂ)*Complex.I*n)=n*(2*(Real.pi:ℂ)*Complex.I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  rw [mul_add,mul_one,e_add,he,mul_one]

lemma split_expTsum {X : ℝ} (hx : 0<X) (α : ℝ) :
    A17.S X α=expTsum (keptCoeff X) α+expTsum (omittedCoeff X) α := by
  unfold A17.S expTsum
  have ha : Summable (fun n : ℕ => keptCoeff X n*e (n*α)) := Summable.of_norm (by simpa only [norm_mul_e] using kept_summable hx)
  have hb : Summable (fun n : ℕ => omittedCoeff X n*e (n*α)) := Summable.of_norm (by simpa only [norm_mul_e] using omit_summable hx)
  rw [←ha.tsum_add hb]
  apply tsum_congr
  intro n
  unfold keptCoeff omittedCoeff
  split <;> simp

lemma norm_sq_split_bound (a b : ℂ) :
    ‖a+b‖^2≤1.000005*‖a‖^2+200001*‖b‖^2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg (a+b)) (norm_add_le a b) 2
  have h2 := sq_nonneg (‖a‖-200000*‖b‖)
  nlinarith only [h1,h2]

lemma kept_sum_le (major : A17.R12Major) {X : ℝ} (hx : 1e33≤X) :
    (∑' n,‖keptCoeff X n‖^2) ≤ X*A17.B2/4*(log X+0.4) := by
  have hX : 0<X := by linarith
  refine (Summable.tsum_le_tsum (fun n=>?_) (summable_norm_sq_of_summable_norm (kept_summable hX))
      (A17.summable_term hX)).trans (A17.of_r12Major major (by linarith))
  unfold keptCoeff
  split <;> rw [←A17.square] <;> simp

theorem projected_full_sieve (major : A17.R12Major) (hnp : A22.NonprimeCumulative)
    (sieve : SieveInput) {N R : ℝ} (hN : Ninf≤N) (hR : 300000≤R) (hR1 : R≤R1inf N) (j : Fin 2) :
    (∫ α in Ioc (0:ℝ) 1 ∩ projectedArcs (r12X N (bRow j)) (205*R), ‖A17.S (r12X N (bRow j)) α‖^2)≤
     1.00001*sieveUpper (r12X N (bRow j)) R := by
  let X := r12X N (bRow j)
  let P := Ioc (0:ℝ) 1 ∩ projectedArcs X (205*R)
  have hx : 1e33≤X := bScale_infinite hN j
  have hp : 0<X := by linarith
  obtain ⟨hQ,hXQ,hlogQ⟩:=sieve_conditions hN hR hR1 j
  have hkept := sieve (keptCoeff X) (fun n hn=>kept_prime hn) (kept_summable hp) hQ hXQ hlogQ
  have hk := hkept.trans (mul_le_mul_of_nonneg_left (kept_sum_le major hx) (sieveQuot_nonneg hx hR))
  change (∫ α in P,‖expTsum (keptCoeff X) α‖^2)≤sieveUpper X R at hk
  have hkc : Continuous (fun α=>‖expTsum (keptCoeff X) α‖^2) := (continuous_expTsum (kept_summable hp)).norm.pow 2
  have hoc : Continuous (fun α=>‖expTsum (omittedCoeff X) α‖^2) := (continuous_expTsum (omit_summable hp)).norm.pow 2
  have hf : Continuous (fun α=>‖A17.S X α‖^2) := (continuous_expTsum (A17.absSum hp)).norm.pow 2
  have hsub : P⊆Icc 0 1 := inter_subset_left.trans Ioc_subset_Icc_self
  have ho : (∫ α in P,‖expTsum (omittedCoeff X) α‖^2)≤1e-13*X := by
    calc
      _ ≤ ∫ α in Ioc (0:ℝ) 1,‖expTsum (omittedCoeff X) α‖^2 :=
        setIntegral_mono_set (hoc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (Filter.Eventually.of_forall fun _=>sq_nonneg _) (Filter.Eventually.of_forall inter_subset_left)
      _ = ∑' n,‖omittedCoeff X n‖^2 := setIntegral_norm_sq_expTsum (omit_summable hp)
      _ ≤ _ := omitted_square_small hnp hx
  have hki : IntegrableOn (fun α=>1.000005*‖expTsum (keptCoeff X) α‖^2) P :=
    (hkc.integrableOn_Icc.mono_set hsub).const_mul _
  have hoi : IntegrableOn (fun α=>200001*‖expTsum (omittedCoeff X) α‖^2) P :=
    (hoc.integrableOn_Icc.mono_set hsub).const_mul _
  have hM : (∫ α in P,‖A17.S X α‖^2) ≤
      ∫ α in P,1.000005*‖expTsum (keptCoeff X) α‖^2+200001*‖expTsum (omittedCoeff X) α‖^2 := by
    apply integral_mono ((hf.integrableOn_Icc).mono_set hsub)
      (hki.add hoi)
    intro α
    change ‖A17.S X α‖^2 ≤ _
    rw [split_expTsum hp]
    exact norm_sq_split_bound _ _
  rw [integral_add hki hoi,integral_const_mul,integral_const_mul] at hM
  have hpre := sieveUpper_lower hx hR
  have h1 := mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ)≤1.000005)
  have h2 := mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ)≤200001)
  change (∫ α in P,‖A17.S X α‖^2)≤1.00001*sieveUpper X R
  have hcalc : (∫ α in P,‖A17.S X α‖^2)≤1.000005*sieveUpper X R+200001*(1e-13*X) :=
    hM.trans (add_le_add h1 h2)
  refine hcalc.trans ?_
  have hs : 200001*(1e-13*X)≤0.000005*sieveUpper X R := by
    have hx0 : 0≤X := hp.le
    linarith only [hpre,hx0]
  linarith only [hs]

#print axioms projected_full_sieve
end Kourovka.Analytic
