import Tool2PointMonotone
import Tool2GaussianMass

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set
set_option maxHeartbeats 800000

lemma C0_eq {X : ℝ} (hX : 0<X) : C0 X=G31.c0Of X := by
  unfold C0 Q G31.c0Of
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤10) hX.le]
  have hp : 0<X^(2/3:ℝ) := rpow_pos_of_pos hX _
  have h10 : 0<(10:ℝ)^(2/3:ℝ) := by positivity
  have he : X^(1/3:ℝ)*X^(2/3:ℝ)=X := by
    rw [←rpow_add hX,show (1/3:ℝ)+2/3=1 by norm_num,rpow_one]
  field_simp
  nlinarith only [he]

lemma c0_mono {a b : ℝ} (ha : 0≤a) (hab : a≤b) : G31.c0Of a≤G31.c0Of b := by
  unfold G31.c0Of
  gcongr

lemma c0_lower {X : ℝ} (hX : 7e20≤X) : 300000≤G31.c0Of X := by
  have hX0 : 0<X := by linarith
  have h : (300000:ℝ)*3*10^(2/3:ℝ) ≤ X^(1/3:ℝ) := by
    have ht : (10:ℝ)^(2/3:ℝ)≤5 := by
      have h := rpow_le_rpow (show (0:ℝ)≤100 by norm_num) (show (100:ℝ)≤5^3 by norm_num)
        (show (0:ℝ)≤1/3 by norm_num)
      rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤5)] at h
      norm_num at h
      rw [show (100:ℝ)=(10:ℝ)^2 by norm_num,←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤10)] at h
      norm_num at h
      exact h
    have hh := rpow_le_rpow (show (0:ℝ)≤4500000^3 by positivity)
      (show (4500000:ℝ)^3≤X by linarith) (show (0:ℝ)≤1/3 by norm_num)
    rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤4500000)] at hh
    norm_num at hh
    linarith
  unfold G31.c0Of
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

lemma tLower_ge {XL : ℝ} (hXL : 7e20≤XL) (j : Fin 1000) (ha : 1/100≤G31.vA j) (i : Fin 3) :
    3000≤G31.tLower XL j i := by
  fin_cases i
  · norm_num [G31.tLower,G31.R0]
  · unfold G31.tLower G31.R0
    norm_num
    linarith
  · unfold G31.tLower G31.R0
    apply le_min (by norm_num)
    have h := mul_le_mul (c0_lower hXL) ha (by norm_num) ((by norm_num : (0:ℝ)≤300000).trans (c0_lower hXL))
    linarith

lemma branch_choice {θ X : ℝ} (hX : 0<X) (hout : outsideTool1 θ X) :
    ∃ i : Fin 3, ∀ v : ℝ, 0<v → v≤10 → x0≤X*v →
      ∃ r : ℚ, close θ (X*v) r ∧
        (if i=0 then (300000:ℝ) else if i=1 then 300000*v else min 300000 (C0 X*v))≤t θ (X*v) r := by
  classical
  by_cases h : ∃ r : ℚ,nearSmall θ r
  · obtain ⟨r,hr⟩ := h
    by_cases hc : C θ X r≤C0 X
    · refine ⟨1,?_⟩
      intro v hv hv10 hx
      simpa using finite_choice_low hX hv hv10 hx hout hr hc
    · refine ⟨2,?_⟩
      intro v hv hv10 hx
      simpa using finite_choice_high hv hx hr (lt_of_not_ge hc)
  · refine ⟨0,?_⟩
    intro v hv hv10 hx
    simpa using finite_choice_none hx h

lemma branch_lower_bin {XL X v : ℝ} (hXL : 0<XL) (hX : XL≤X) {j : Fin 1000}
    (hv : G31.vA j≤v) (i : Fin 3) :
    G31.tLower XL j i ≤
      (if i=0 then (300000:ℝ) else if i=1 then 300000*v else min 300000 (C0 X*v)) := by
  have ha := vA_nonneg j
  fin_cases i
  · norm_num [G31.tLower,G31.R0]
  · norm_num [G31.tLower,G31.R0]
    linarith
  · rw [C0_eq (hXL.trans_le hX)]
    norm_num [G31.tLower,G31.R0]
    right
    exact mul_le_mul (c0_mono hXL.le hX) hv ha (by unfold G31.c0Of; exact div_nonneg (Real.rpow_nonneg (hXL.trans_le hX).le _) (by positivity))

lemma t_primorial_upper {x t : ℝ} (hx : 0≤x) (hxmax : x≤2e35) (ht : t≤x^(1/3:ℝ)/3) :
    t<2*(G31.P ⟨17,by decide⟩:ℝ) := by
  have h := rpow_le_rpow hx (show x≤(1e12:ℝ)^3 by linarith) (show (0:ℝ)≤1/3 by norm_num)
  rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤1e12)] at h
  norm_num at h
  have hh : (1e12:ℝ)<2*(G31.P ⟨17,by decide⟩:ℝ) := by
    norm_num [G31.P,G31.PNat,G31.primorialPrimes,List.getD]
  linarith

lemma x0_log40 {x : ℝ} (hx : x0≤x) : 40≤log x := by
  have he : exp 40< (3:ℝ)^40 := by
    rw [show (40:ℝ)=(40:ℕ)*1 by norm_num,exp_nat_mul]
    exact pow_lt_pow_left₀ (exp_one_lt_d9.trans (by norm_num)) (exp_pos _).le (by norm_num)
  unfold x0 at hx
  exact (le_log_iff_exp_le (by linarith)).2 (he.le.trans (by linarith))

#print axioms tLower_ge
#print axioms branch_choice
#print axioms branch_lower_bin
#print axioms t_primorial_upper
end Kourovka.Analytic.Tool2
