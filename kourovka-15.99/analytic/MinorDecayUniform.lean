import MinorNUniformity

noncomputable section
namespace MinorEnvelope
open Real Set

def uniformLog (C a b L : ℝ) : ℝ :=
  3.5*log L - a*(L+C) + b*log (L+C)

lemma uniformLog_deriv (C a b L : ℝ) (hL : 0<L) (hC : 0<L+C) :
    HasDerivAt (uniformLog C a b) (3.5/L-a+b/(L+C)) L := by
  have h1 := (hasDerivAt_log hL.ne').const_mul (3.5:ℝ)
  have h2 := ((hasDerivAt_id' L).add_const C).const_mul a
  have h3 := (((hasDerivAt_id' L).add_const C).log hC.ne').const_mul b
  convert (h1.sub h2).add h3 using 1 <;> first | rfl | (simp only [div_eq_mul_inv, mul_one, one_mul] <;> ring)

theorem uniformLog_antitone {C a b : ℝ} (hC : -14≤C)
    (ha : 1/6≤a) (hb0 : 0≤b) (hb : b≤1.5) :
    AntitoneOn (uniformLog C a b) (Ici 83) := by
  have hder (L : ℝ) (hL : 83≤L) := uniformLog_deriv C a b L (by linarith) (by linarith)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro L hL
    exact (hder L hL).continuousAt.continuousWithinAt
  · intro L hL
    exact (hder L (interior_subset hL)).differentiableAt.differentiableWithinAt
  · intro L hL
    have h83 : 83≤L := interior_subset hL
    rw [(hder L h83).deriv]
    have h1 : 3.5/L≤3.5/83 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) h83
    have h2 : b/(L+C)≤1.5/69 := by
      calc
        _ ≤ b/69 := div_le_div_of_nonneg_left hb0 (by norm_num) (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right hb (by norm_num)
    linarith

theorem R1_power_log_antitone {C a b : ℝ} (hC : -14≤C)
    (ha : 1/6≤a) (hb0 : 0≤b) (hb : b≤1.5) :
    AntitoneOn (fun L : ℝ => L^(3.5:ℝ) * exp (-a*(L+C)) * (L+C)^b) (Ici 83) := by
  intro s hs t ht hst
  have hh := uniformLog_antitone hC ha hb0 hb hs ht hst
  have eq (L : ℝ) (hL : 83≤L) :
      exp (uniformLog C a b L) = L^(3.5:ℝ)*exp (-a*(L+C))*(L+C)^b := by
    unfold uniformLog
    rw [sub_eq_add_neg,exp_add,exp_add,show 3.5*log L=log L*3.5 by ring,
      exp_mul,exp_log (by linarith : 0<L),show b*log (L+C)=log (L+C)*b by ring,
      exp_mul,exp_log (by linarith : 0<L+C)]
    ring
  have h := exp_le_exp.mpr hh
  rwa [eq t ht,eq s hs] at h

theorem far_log_factor_antitone :
    AntitoneOn (fun L : ℝ => L^(-2.1:ℝ)*(L+0.4)) (Ici 83) := by
  have hv (L : ℝ) (hL : 83≤L) : HasDerivAt (fun x : ℝ => x^(-2.1:ℝ)*(x+0.4))
      ((-2.1)*L^(-2.1-1:ℝ)*(L+0.4)+L^(-2.1:ℝ)) L := by
    have h1 := (hasDerivAt_id' L).rpow_const (p:=(-2.1:ℝ)) (Or.inl (by linarith : L≠0))
    convert h1.mul ((hasDerivAt_id' L).add_const 0.4) using 1 <;> simp
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro L hL
    exact (hv L hL).continuousAt.continuousWithinAt
  · intro L hL
    exact (hv L (interior_subset hL)).differentiableAt.differentiableWithinAt
  · intro L hL
    have h83 : 83≤L := interior_subset hL
    have hp : 0<L := by linarith
    rw [(hv L h83).deriv, rpow_sub_one hp.ne']
    have hpos := rpow_pos_of_pos hp (-2.1:ℝ)
    have he : (-2.1)*(L^(-2.1:ℝ)/L)*(L+0.4)+L^(-2.1:ℝ) =
      L^(-2.1:ℝ) * (1-2.1*((L+0.4)/L)) := by ring
    rw [he]
    apply mul_nonpos_of_nonneg_of_nonpos hpos.le
    have h : 1≤(L+0.4)/L := (le_div_iff₀ hp).2 (by linarith)
    linarith

#print axioms R1_power_log_antitone
#print axioms far_log_factor_antitone
end MinorEnvelope
