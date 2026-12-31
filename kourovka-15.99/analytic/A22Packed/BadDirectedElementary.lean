import A22Packed.Numeric

noncomputable section
namespace A22
open Real Finset
def directedElementary (x : ℝ) (i j : I) :=
  log x*(S i*log x*(1+log x))/(L*X x i) +
  log x*(2*S j*1.01)/(L*X x j)
def epsElementary : ℝ := 1e-15
namespace Scale
variable {x t : ℝ} (h : Scale x t)
include h

lemma den4 (i : I) : 2.5e21*t^4≤L*X x i := by
  have hh := h.xl i
  have hr : (50000000000:ℝ)≤r i := (data i).2.2.2.2.1
  have h0 : (50000000000*t^2)^2≤(r i*t^2)^2 := by gcongr
  have he : 2.5e21*t^4=(50000000000*t^2)^2 := by ring
  rw [he]
  exact (h0.trans hh).trans (le_mul_of_one_le_left (h.xpI i).le (by linarith [Llow]))

lemma elementary_part (i : I) : t*(log x*(S i*log x*(1+log x))/(L*X x i))≤epsElementary/2 := by
  have ht := h.tp
  have hl := h.lp
  have h1 : 1+log x≤65*t := by linarith [h.lg,h.t1]
  have hb : S i*log x*(1+log x)≤1.5*(64*t)*(65*t) := by
    apply mul_le_mul
    · exact mul_le_mul (su i) h.lg hl (by norm_num)
    · exact h1
    · linarith
    · positivity
  have hd := mul_le_mul h.lg hb (mul_nonneg (mul_nonneg (sp i) hl) (by linarith)) (by positivity)
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos Lpos (h.xpI i))]
  unfold epsElementary
  nlinarith only [mul_le_mul_of_nonneg_left hd ht.le,h.den4 i,show 0≤t^4 by positivity]

lemma dirElementaryU (i j : I) : t*directedElementary x i j≤epsElementary := by
  unfold directedElementary
  rw [mul_add]
  have h1 := h.elementary_part i
  have h2 := h.part j (show 2*S j*1.01≤110*t by linarith [su j,h.t1])
  unfold epsElementary at h1 ⊢
  norm_num [eps] at h2
  linarith
end Scale

def certElementary (x : ℝ) := combined (cap x) (fun i => pp x i+small x i) (equal x) (directedElementary x)
def pairCostElementary := (1.01:ℝ)^2*epsElementary*600000
lemma rational_check_elementary :
    (∑ i, unitCost i) + ((∑ _i : I, ∑ _j : I, pairCostElementary) +
      (∑ _i : I, ∑ _j : I, pairCostElementary)) < 0.00004*M := by
  norm_num [I,Fin.sum_univ_succ,unitCost,pairCostElementary,epsElementary,eps,F,fix,r,M]
lemma pair_term_elementary {x t v : ℝ} (h : Scale x t) (e : I)
    (p : Prop) [Decidable p] (hv : t*v≤epsElementary) :
    x*(if p then 1.01^2*v*cap x e else 0)≤pairCostElementary := by
  split
  · exact (term h e (by norm_num) (by norm_num [epsElementary]) hv).trans
      (mul_le_mul_of_nonneg_left (data e).2.2.2.2.2.2.1 (by norm_num [epsElementary]))
  norm_num [pairCostElementary,epsElementary]
theorem numerical_elementary {x : ℝ} (hx : (Nmin:ℝ)≤x) :
    x/M*certElementary x<0.00004 := by
  obtain ⟨t,h⟩ := scale_exists hx
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num [M] : 0<M)]
  refine lt_of_le_of_lt ?_ rational_check_elementary
  unfold certElementary combined
  rw [mul_add,mul_add x (∑ i,∑ j,if i<j then (1.01:ℝ)^2*equal x i j*cap x (fix i j) else 0)]
  simp only [mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    have hr := rp i
    exact term (K:=12/r i+eps) (v:=pp x i+small x i) (A:=1.01^3) h (fix i i) (by norm_num)
      (by unfold eps; positivity) (by rw [mul_add];exact add_le_add (h.ppU i) (h.smallU i))
  exact add_le_add
    (sum_le_sum fun i _ => sum_le_sum fun j _ => pair_term_elementary h _ _
      ((h.eqU i j).trans (by norm_num [eps,epsElementary])) )
    (sum_le_sum fun i _ => sum_le_sum fun j _ => pair_term_elementary h _ _ (h.dirElementaryU i j))

#print axioms numerical_elementary
end A22
