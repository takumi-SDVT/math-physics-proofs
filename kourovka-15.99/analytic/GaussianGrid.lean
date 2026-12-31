import Base
import GridSampling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Kourovka.Analytic
open Real MeasureTheory Set Finset

lemma grid_b_nonneg (t : ℝ) : 0≤A17.b t := by unfold A17.b;split <;> positivity
lemma grid_b_sup (t : ℝ) : A17.b t≤0.736 := by
  unfold A17.b
  split
  · have hh : t^2/2≤exp (t^2/2-1) := by linarith [add_one_le_exp (t^2/2-1)]
    have h := mul_le_mul_of_nonneg_right hh (exp_pos (-(t^2)/2)).le
    rw [← exp_add,show t^2/2-1+ -(t^2)/2 = -1 by ring] at h
    have hE : 2*exp (-1)≤0.736 := by
      rw [exp_neg,← div_eq_mul_inv]
      apply (div_le_iff₀ (exp_pos _)).2
      linarith [exp_one_gt_d9]
    linarith
  · norm_num

def gridB0 (t : ℝ) := t^2*exp (-(t^2)/2)

lemma grid_b_max (t : ℝ) : A17.b t=gridB0 (max t 0) := by
  unfold A17.b gridB0
  by_cases h : 0<t
  · rw [if_pos h,max_eq_left h.le]
  · rw [if_neg h,max_eq_right (by linarith)]
    norm_num

lemma grid_b_cont : Continuous A17.b := by
  rw [show A17.b=(fun t=>gridB0 (max t 0)) from funext grid_b_max]
  unfold gridB0
  fun_prop

lemma gridB0_deriv (t : ℝ) : HasDerivAt gridB0 (t*(2-t^2)*exp (-(t^2)/2)) t := by
  unfold gridB0
  have h1 := (hasDerivAt_id' t).pow 2
  have h2 := (h1.neg.div_const 2).exp
  convert h1.mul h2 using 1 <;> simp only [Pi.pow_apply,Pi.neg_apply] <;> norm_num <;> ring

lemma gridB0_inc : MonotoneOn gridB0 (Icc 0 (√2:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro x hx
    exact (gridB0_deriv x).continuousAt.continuousWithinAt
  · intro x hx
    exact (gridB0_deriv x).differentiableAt.differentiableWithinAt
  · intro x hx
    have h : x∈Icc (0:ℝ) √2 := interior_subset hx
    have ht : x^2≤2 := (pow_le_pow_left₀ h.1 h.2 2).trans_eq (sq_sqrt (by norm_num))
    rw [(gridB0_deriv x).deriv]
    exact mul_nonneg (mul_nonneg h.1 (sub_nonneg.mpr ht)) (exp_pos _).le

lemma gridB0_dec : AntitoneOn gridB0 (Ici (√2:ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro x hx
    exact (gridB0_deriv x).continuousAt.continuousWithinAt
  · intro x hx
    exact (gridB0_deriv x).differentiableAt.differentiableWithinAt
  · intro x hx
    have h : (√2:ℝ)≤x := interior_subset hx
    have hp : 0≤x := (sqrt_nonneg _).trans h
    have ht : 2≤x^2 := by
      calc
        (2:ℝ) = (√2)^2 := (sq_sqrt (by norm_num)).symm
        _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) h 2
    rw [(gridB0_deriv x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr ht)) (exp_pos _).le

lemma grid_b_inc : MonotoneOn A17.b (Iic (√2:ℝ)) := by
  intro x hx y hy hxy
  rw [grid_b_max,grid_b_max]
  apply gridB0_inc
  · exact ⟨le_max_right _ _,max_le hx (sqrt_nonneg _)⟩
  · exact ⟨le_max_right _ _,max_le hy (sqrt_nonneg _)⟩
  · exact max_le_max_right _ hxy

lemma grid_b_dec : AntitoneOn A17.b (Ici (√2:ℝ)) := by
  intro x hx y hy hxy
  rw [grid_b_max,grid_b_max,max_eq_left ((sqrt_nonneg _).trans hx),
    max_eq_left ((sqrt_nonneg _).trans hy)]
  exact gridB0_dec hx hy hxy

lemma grid_b_indicator : A17.b=(Ioi (0:ℝ)).indicator (fun t=>t^2*exp (-(1/2)*t^2)) := by
  ext t
  simp only [A17.b,indicator,Set.mem_Ioi]
  split <;> ring_nf

lemma grid_b_integrable : Integrable A17.b := by
  rw [grid_b_indicator,integrable_indicator_iff measurableSet_Ioi]
  have h := integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (s:=2) (by norm_num) (by norm_num)
  norm_num at h
  simpa only [neg_mul] using (h.integrableOn (s:=Ioi (0:ℝ)))

lemma grid_b_mass : (∫ x : ℝ,A17.b x)=√π/√2 := by
  rw [grid_b_indicator,integral_indicator measurableSet_Ioi]
  have g := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=2) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at g
  simp only [neg_mul]
  rw [g,show (3:ℝ)/2=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  rw [rpow_neg (by norm_num),rpow_add (by norm_num),rpow_one,←sqrt_eq_rpow,sqrt_div (by norm_num),sqrt_one]
  field_simp <;> ring_nf <;> norm_num

theorem actual_b_grid (X p : ℝ) (hX : 0<X) (hp : 0<p) (N : ℕ) :
    (∑ j∈range (N+1),A17.b ((1+p*j)/X))≤(X/p)*(√(π/2))+2*0.736 := by
  let g : ℝ→ℝ := fun x=>A17.b ((1+p*x)/X)
  let q := (√2*X-1)/p
  have hq (x : ℝ) : x≤q ↔ (1+p*x)/X≤√2 := by
    unfold q
    rw [le_div_iff₀ hp,div_le_iff₀ hX]
    constructor <;> intro h <;> nlinarith
  have hq' (x : ℝ) : q≤x ↔ √2≤(1+p*x)/X := by
    unfold q
    rw [div_le_iff₀ hp,le_div_iff₀ hX]
    constructor <;> intro h <;> nlinarith
  have hmono : MonotoneOn g (Iic q) := by
    intro x hx y hy hxy
    apply grid_b_inc ((hq x).mp hx) ((hq y).mp hy)
    exact div_le_div_of_nonneg_right (by nlinarith) hX.le
  have hanti : AntitoneOn g (Ici q) := by
    intro x hx y hy hxy
    apply grid_b_dec ((hq' x).mp hx) ((hq' y).mp hy)
    exact div_le_div_of_nonneg_right (by nlinarith) hX.le
  have hcont : Continuous g := grid_b_cont.comp (by fun_prop)
  have h := grid_unimodal_sum N hcont (fun x=>grid_b_nonneg _) (fun x=>grid_b_sup _) hmono hanti
  change _ ≤ _
  apply h.trans
  have he : g = fun x=>A17.b (x*(p/X)+1/X) := by funext x;unfold g;congr 1;ring
  rw [he,show (fun x=>A17.b (x*(p/X)+1/X))=(fun x=>A17.b ((p/X)*x+1/X)) by funext x;rw [mul_comm x],
    intervalIntegral.integral_comp_mul_add A17.b (by positivity : p/X≠0) (1/X)]
  simp only [smul_eq_mul,mul_zero,zero_add]
  have hle : (1/X:ℝ)≤p/X*N+1/X := le_add_of_nonneg_left (by positivity)
  rw [intervalIntegral.integral_of_le hle]
  have hh := setIntegral_le_integral (s:=Ioc (1/X) (p/X*N+1/X)) grid_b_integrable
    (Filter.Eventually.of_forall grid_b_nonneg)
  rw [grid_b_mass] at hh
  rw [sqrt_div (by positivity : 0≤π)]
  have he' : (p/X)⁻¹=X/p := by field_simp
  rw [he']
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0≤X/p)]

#print axioms actual_b_grid
end Kourovka.Analytic
