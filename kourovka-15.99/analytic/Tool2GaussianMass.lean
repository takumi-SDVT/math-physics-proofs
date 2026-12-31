import Tool2Trivial
import Kourovka.Analytic.GaussianVariation
import Kourovka.Analytic.FourierBJoin
import G31.Spec
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 500000

lemma cert_L1_pos : 0<G31.L1 := by norm_num [G31.L1]

lemma cert_L1_le : G31.L1≤Kourovka.Analytic.L1 := by
  unfold G31.L1 Kourovka.Analytic.L1
  apply le_sqrt_of_sq_le
  linarith [pi_gt_d6]

lemma actual_density_le (v : ℝ) (hv : 0≤v) :
    A17.b v/Kourovka.Analytic.L1≤G31.dens v := by
  have he : A17.b v=v*v*exp (-(v*v)/2) := by
    unfold A17.b
    split
    · ring_nf
    · have : v=0 := by linarith
      simp [this]
  rw [G31.dens,←he]
  exact div_le_div_of_nonneg_left (grid_b_nonneg _) cert_L1_pos cert_L1_le

lemma dens_eq_b {v : ℝ} (hv : 0≤v) : G31.dens v=A17.b v/G31.L1 := by
  unfold G31.dens A17.b
  split
  · ring_nf
  · have : v=0 := by linarith
    simp [this]

lemma dens_mono : MonotoneOn G31.dens (Icc 0 √2) := by
  intro a ha b hb hab
  rw [dens_eq_b ha.1,dens_eq_b hb.1]
  exact div_le_div_of_nonneg_right (grid_b_inc ha.2 hb.2 hab) cert_L1_pos.le

lemma dens_anti : AntitoneOn G31.dens (Ici √2) := by
  intro a ha b hb hab
  rw [dens_eq_b ((sqrt_nonneg _).trans ha),dens_eq_b ((sqrt_nonneg _).trans hb)]
  exact div_le_div_of_nonneg_right (grid_b_dec ha hb hab) cert_L1_pos.le

lemma dens_peak : G31.dens √2=2*exp (-1)/G31.L1 := by
  unfold G31.dens
  rw [mul_self_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num

lemma vA_nonneg (j : Fin 1000) : 0≤G31.vA j := by unfold G31.vA; positivity
lemma vA_le_vB (j : Fin 1000) : G31.vA j≤G31.vB j := by
  unfold G31.vA G31.vB
  push_cast
  linarith
lemma vB_le_ten (j : Fin 1000) : G31.vB j≤10 := by
  unfold G31.vB
  have h : (j.val+1:ℕ)≤1000 := by omega
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast h)

/-- The maximum in the exact certificate dominates density at every x in the bin. -/
lemma density_bin_bound (j : Fin 1000) {v : ℝ} (h : v∈Icc (G31.vA j) (G31.vB j)) :
    G31.dens v ≤
      if G31.vA j≤√2 ∧ √2≤G31.vB j then
        max (max (G31.dens (G31.vA j)) (G31.dens (G31.vB j))) (2*exp (-1)/G31.L1)
      else max (G31.dens (G31.vA j)) (G31.dens (G31.vB j)) := by
  by_cases hp : G31.vA j≤√2 ∧ √2≤G31.vB j
  · rw [if_pos hp,←dens_peak]
    apply le_trans _ (le_max_right _ _)
    by_cases hv : v≤√2
    · exact dens_mono ⟨(vA_nonneg j).trans h.1,hv⟩ ⟨sqrt_nonneg _,le_rfl⟩ hv
    · exact dens_anti (show (√2:ℝ)∈Ici √2 by simp) (show v∈Ici √2 from le_of_not_ge hv) (le_of_not_ge hv)
  · rw [if_neg hp]
    by_cases ha : G31.vA j≤√2
    · have hb : G31.vB j≤√2 := le_of_not_ge (fun hh=>hp ⟨ha,hh⟩)
      exact (dens_mono ⟨(vA_nonneg j).trans h.1,h.2.trans hb⟩
        ⟨(vA_nonneg j).trans (vA_le_vB j),hb⟩ h.2).trans (le_max_right _ _)
    · exact (dens_anti (le_of_not_ge ha) ((le_of_not_ge ha).trans h.1) h.1).trans (le_max_left _ _)

theorem actual_bin_mass (j : Fin 1000) :
    (∫ v in Ioc (G31.vA j) (G31.vB j), A17.b v/Kourovka.Analytic.L1)≤G31.mass j := by
  let a := G31.vA j
  let b := G31.vB j
  let M := if a≤√2 ∧ √2≤b then max (max (G31.dens a) (G31.dens b)) (2*exp (-1)/G31.L1)
    else max (G31.dens a) (G31.dens b)
  have hi : IntegrableOn (fun v=>A17.b v/Kourovka.Analytic.L1) (Ioc a b) :=
    (grid_b_integrable.div_const _).integrableOn
  have hc : IntegrableOn (fun _ : ℝ=>M) (Ioc a b) := integrableOn_const (by simp)
  have hh := integral_mono_ae hi hc (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact (actual_density_le v ((vA_nonneg j).trans hv.1.le)).trans (density_bin_bound j ⟨hv.1.le,hv.2⟩))
  calc
    _ ≤ ∫ v in Ioc a b,M := hh
    _ = G31.mass j := by
      rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (vA_le_vB j)),smul_eq_mul]
      unfold G31.mass
      change (b-a)*M=M*(b-a)
      ring

lemma gterm3_tail : (∫ v in Ioi (10:ℝ),gterm 3 v)=102*exp (-50) := by
  have hi := (gterm_integrable 3).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤10))
  have hd (v : ℝ) : HasDerivAt (fun t=> -gterm 2 t-2*gterm 0 t) (gterm 3 v) v := by
    have h := (gterm_deriv 2 v).neg.sub ((gterm_deriv 0 v).const_mul 2)
    convert h using 1 <;> norm_num <;> ring
  have hlim : Tendsto (fun t=> -gterm 2 t-2*gterm 0 t) atTop (𝓝 0) := by
    have h := (gterm_decay 2).neg.sub ((gterm_decay 0).const_mul 2)
    simpa using h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _=>hd v) hi hlim]
  norm_num [gterm,gauss]
  ring

theorem actual_tail_mass :
    (∫ v in Ioi (10:ℝ), A17.b v)≤10.2*exp (-50) := by
  have hi := grid_b_integrable.integrableOn (s:=Ioi (10:ℝ))
  have hj := ((gterm_integrable 3).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤10))).const_mul (1/10:ℝ)
  have h := integral_mono_ae hi hj (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    change (10:ℝ)<v at hv
    have hv' : 0<v := by linarith
    unfold A17.b gterm gauss
    rw [if_pos hv']
    have h1 : v^2≤(1/10:ℝ)*v^3 := by nlinarith only [mul_nonneg (sq_nonneg v) (show 0≤v-10 by linarith)]
    calc
      _ ≤ ((1/10:ℝ)*v^3)*exp (-v^2/2) := mul_le_mul_of_nonneg_right h1 (exp_nonneg _)
      _ = _ := by ring)
  rw [integral_const_mul,gterm3_tail] at h
  linarith

lemma TRIV_nonneg : 0≤G31.TRIV := by
  unfold G31.TRIV
  positivity [log_nonneg (show (1:ℝ)≤2 by norm_num)]

lemma TRIV_lt_three : G31.TRIV<3 := by
  unfold G31.TRIV
  linarith [log_two_lt_d9]

theorem actual_tail_error :
    G31.TRIV*(∫ v in Ioi (10:ℝ), A17.b v/Kourovka.Analytic.L1) < 1e-18 := by
  have hL : 0<Kourovka.Analytic.L1 := L1_pos
  have hL1 : 1≤Kourovka.Analytic.L1 := (by norm_num [G31.L1] : (1:ℝ)≤G31.L1).trans cert_L1_le
  rw [integral_div]
  have hnon : 0≤∫ v in Ioi (10:ℝ), A17.b v := setIntegral_nonneg measurableSet_Ioi (fun v _=>grid_b_nonneg v)
  have h1 : (∫ v in Ioi (10:ℝ),A17.b v)/Kourovka.Analytic.L1 ≤ 10.2*exp (-50) :=
    (div_le_self hnon hL1).trans actual_tail_mass
  have hE : exp (-50)<1/ (2.7:ℝ)^50 := by
    rw [exp_neg,←one_div,show (50:ℝ)=(50:ℕ)*1 by norm_num,exp_nat_mul]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]) (by norm_num) (by norm_num))
  calc
    _ ≤ G31.TRIV*(10.2*exp (-50)) := mul_le_mul_of_nonneg_left h1 TRIV_nonneg
    _ ≤ 3*(10.2*exp (-50)) := mul_le_mul_of_nonneg_right TRIV_lt_three.le (by positivity)
    _ < 1e-18 := by
      have hh := mul_lt_mul_of_pos_left hE (by norm_num : (0:ℝ)<30.6)
      norm_num at hh
      nlinarith only [hh]

#print axioms actual_bin_mass
#print axioms actual_tail_error
end Kourovka.Analytic.Tool2
