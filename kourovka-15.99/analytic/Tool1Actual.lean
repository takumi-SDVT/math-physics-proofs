import A18Major
import G34OrdinaryPrimitiveGauss
import Tool1RawUniform

noncomputable section
namespace Kourovka.Analytic
open Real Finset DirichletCharacter
open A17 A18

lemma tool1_B_small {q : ℕ} [NeZero q] (hq : q≤300000) : A18.B q≤100 := by
  have hqpos := NeZero.pos q
  have hp (p : ℕ) (h : p∈q.primeFactors) : (0:ℝ)<p :=
    by exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
  have hprodpos : 0<(∏ p∈q.primeFactors,(p:ℝ)) :=
    prod_pos fun p h=>hp p h
  have hprod : (∏ p∈q.primeFactors,(p:ℝ))≤q := by
    rw [←Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hqpos (Nat.prod_primeFactors_dvd q)
  have hlog := log_le_log hprodpos hprod
  rw [Real.log_prod (fun p h=>(hp p h).ne')] at hlog
  have hqlog : log (q:ℝ)≤19*log 2 := by
    have h := log_le_log (by exact_mod_cast hqpos) (show (q:ℝ)≤(2:ℝ)^19 by
      have : (q:ℝ)≤300000 := by exact_mod_cast hq
      norm_num
      linarith)
    rwa [log_pow] at h
  unfold A18.B
  rw [←mul_sum]
  linarith [log_two_lt_d9]

lemma tool1_T_valid {q d : ℕ} (hd : 0<d) (hdq : d≤q) (hq : q≤300000)
    {δ : ℝ} (hδ : |δ|≤1.2e6/(q:ℝ)) :
    max (10*π*|δ|) 50 ≤ 1e8/(d:ℝ) := by
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  have hqp : 0<(q:ℝ) := by exact_mod_cast hd.trans_le hdq
  have hδd : |δ|≤1.2e6/(d:ℝ) :=
    hδ.trans (div_le_div_of_nonneg_left (by norm_num) hdp (by exact_mod_cast hdq))
  apply max_le
  · have h1 : 10*π*|δ|≤40*|δ| := by
      nlinarith only [mul_le_mul_of_nonneg_right (show π≤4 from Real.pi_lt_four.le) (abs_nonneg δ)]
    have h2 := mul_le_mul_of_nonneg_left hδd (by norm_num : 0≤(40:ℝ))
    apply h1.trans (h2.trans _)
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) hdp.le
  · apply (le_div_iff₀ hdp).2
    have hh : (d:ℝ)≤300000 := by exact_mod_cast hdq.trans hq
    linarith

lemma tool1_raw_coef_product {q : ℕ} [NeZero q] (hq : q≤300000)
    (a : ℕ) (ha : a.Coprime q) {X δ : ℝ} (hx : Tool1Raw.Xmin≤X)
    (hδ : |δ|≤1.2e6/(q:ℝ)) (χ : A18.Ch q) :
    ‖A18.coef (one_dvd q) (A18.phase (one_dvd q) ((a:ℝ)/q)) χ‖ *
      (A17.Raw.err932N χ.conductor (1e8/(χ.conductor:ℝ)) δ X*X)
    ≤ ((0.000099-1e-12)*√(π/2)*X)/(q.totient:ℝ) := by
  let d := χ.conductor
  have hd : 0<d := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hdq : d≤q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  have ht : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hX7 : 7e20≤Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
  have hX : 0<X := by linarith [hX7.trans hx]
  have hδd : |δ|≤1.2e6/(d:ℝ) :=
    hδ.trans (div_le_div_of_nonneg_left (by norm_num) hdp (by exact_mod_cast hdq))
  have hr := Tool1Raw.tool1_raw_uniform hd (hdq.trans hq) hx hδd rfl
  have hL : 0<√(π/2) := by positivity
  have hr' : √(d:ℝ)*A17.Raw.err932N d (1e8/(d:ℝ)) δ X ≤
      (0.000099-1e-12)*√(π/2) :=
    (div_le_iff₀ hL).1 (by linarith)
  have hc := G34.norm_coef_phase_le (one_dvd q) ha χ
  change ‖A18.coef _ _ χ‖ * (A17.Raw.err932N d (1e8/(d:ℝ)) δ X*X)≤_
  by_cases hneg : 0≤A17.Raw.err932N d (1e8/(d:ℝ)) δ X
  · refine (mul_le_mul_of_nonneg_right hc (mul_nonneg hneg hX.le)).trans ?_
    rw [show √(χ.conductor:ℝ)/(q.totient:ℝ)*(A17.Raw.err932N d (1e8/(d:ℝ)) δ X*X)=
      (√(d:ℝ)*A17.Raw.err932N d (1e8/(d:ℝ)) δ X*X)/(q.totient:ℝ) by change √(d:ℝ)/(q.totient:ℝ)*(A17.Raw.err932N d (1e8/(d:ℝ)) δ X*X)=_;ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr' hX.le) ht.le
  · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg) hX.le)).trans (by positivity)

theorem actual_b_tool1_error (major : A17.R12Major)
    {q : ℕ} [NeZero q] (hq : q≤300000) (a : ℕ) (ha : a.Coprime q)
    {X δ : ℝ} (hx : Tool1Raw.Xmin≤X) (hδ : |δ|≤1.2e6/(q:ℝ)) :
    ‖A18.S 1 A17.b X ((a:ℝ)/q+δ/X)-X*A18.C (one_dvd q) ((a:ℝ)/q)*A18.hat δ‖
      ≤0.000099*√(π/2)*X := by
  classical
  let h : 1∣q := one_dvd q
  let β : ℝ := (a:ℝ)/q
  let co := A18.coef h (A18.phase h β)
  let F := fun χ : A18.Ch q => ∑' n,A18.tw χ X (δ/X) n
  let M := fun χ : A18.Ch q => if χ=1 then A18.hat δ*X else 0
  have hX7 : 7e20≤Tool1Raw.Xmin := by norm_num [Tool1Raw.Xmin]
  have hX : 0<X := by linarith [hX7.trans hx]
  have hX1 : 1≤X := by linarith [hX7.trans hx]
  have hL : 1≤√(π/2) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [Real.pi_gt_three])
  have hβ : ∃ k : ℕ, (q:ℝ)*β=k := by
    refine ⟨a,?_⟩
    unfold β
    field_simp [show (q:ℝ)≠0 by exact_mod_cast NeZero.ne q]
  have hphi : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (A18.Ch q)=q.totient := by
    rw [←Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hB := tool1_B_small hq
  have hB0 : 0≤A18.B q := by
    unfold A18.B
    exact sum_nonneg fun p hp=>mul_nonneg (by norm_num) (log_nonneg (by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))
  have hper (χ : A18.Ch q) :
      ‖co χ*(F χ-M χ)‖ ≤ (55000+((0.000099-1e-12)*√(π/2))*X)/(q.totient:ℝ) := by
    let d := χ.conductor
    have hd : 0<d := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hdq : d≤q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
    have hsd : √(d:ℝ)≤550 := by
      apply (sqrt_le_iff).2
      constructor
      · norm_num
      · have hh : (d:ℝ)≤300000 := by exact_mod_cast hdq.trans hq
        norm_num
        linarith
    have hg := A18.primitive major hX1 (tool1_T_valid hd hdq hq hδ) χ
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans
    rw [mul_add]
    have hco : ‖co χ‖≤550/(q.totient:ℝ) :=
      (G34.norm_coef_phase_le h ha χ).trans (div_le_div_of_nonneg_right hsd hphi.le)
    have h1 := mul_le_mul hco hB hB0 (by positivity : 0≤550/(q.totient:ℝ))
    have h2 := tool1_raw_coef_product hq a ha hx hδ χ
    change ‖co χ‖*B q+‖co χ‖*(Raw.err932N d (1e8/(d:ℝ)) δ X*X)≤_
    apply (add_le_add h1 h2).trans_eq
    ring
  have hz : ∑ χ,co χ*M χ=X*A18.C h β*A18.hat δ := by
    simp [M,mul_ite,co,A18.principal]
    <;> ring
  have he := A18.bound hX (A18.en hX 1 q (β+δ/X))
  change ‖A18.S 1 A17.b X (β+δ/X)-X*A18.C h β*A18.hat δ‖≤_
  rw [A18.expansion h hX hβ,←hz,add_comm,add_sub_assoc,←Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add he (norm_sum_le _ _)).trans ?_)
  change B q + ∑ χ, ‖co χ*F χ-co χ*M χ‖≤_
  simp_rw [←mul_sub]
  have hs : (∑ χ, ‖co χ*(F χ-M χ)‖) ≤
      ∑ _χ:A18.Ch q, (55000+((0.000099-1e-12)*√(π/2))*X)/(q.totient:ℝ) :=
    sum_le_sum fun χ _=>hper χ
  refine (add_le_add (le_refl (B q)) hs).trans ?_
  rw [sum_const,nsmul_eq_mul,Finset.card_univ,hcard]
  rw [show (q.totient:ℝ)*((55000+((0.000099-1e-12)*√(π/2))*X)/(q.totient:ℝ))=
    55000+((0.000099-1e-12)*√(π/2))*X by field_simp]
  have hLX : 7e20≤√(π/2)*X := (hX7.trans hx).trans (le_mul_of_one_le_left hX.le hL)
  linarith only [hLX,hB]

#print axioms actual_b_tool1_error
end Kourovka.Analytic
