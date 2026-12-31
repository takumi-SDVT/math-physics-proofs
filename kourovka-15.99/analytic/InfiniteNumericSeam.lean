import InfiniteLayerJoin
import G42.Spec

noncomputable section
namespace Kourovka.Analytic
open Real Tool2 MinorEnvelope
set_option maxHeartbeats 1000000

lemma g42_N0_eq : G42.N0=Ninf := by norm_num [G42.N0,G42.N0Nat,Ninf]
lemma g42_L0_eq : G42.L0=log Ninf := by rw [G42.L0,g42_N0_eq]
lemma g42_R0_eq : G42.R0=Rinf0 := by
  unfold G42.R0 Rinf0 R1inf
  rw [g42_L0_eq]
  congr 1 <;> norm_num
lemma g42_X0_eq : G42.X0=XinfS := by
  unfold G42.X0 XinfS cS
  rw [g42_N0_eq]
  ring
lemma g42_X4_eq : G42.X4=XinfMin := by
  unfold G42.X4 XinfMin
  rw [g42_N0_eq]
  ring
lemma g42_Z_eq (r : ℝ) : G42.Z r=Z r := by unfold G42.Z Z; ring
lemma g42_Ru_eq (r : ℝ) : G42.Ru r=Ru r := by
  unfold G42.Ru Ru
  norm_num
lemma g42_A_eq (r : ℝ) : G42.A r (G42.Ru r)=A r := by
  unfold G42.A A
  rw [g42_Z_eq,g42_Ru_eq]
  ring
lemma g42_B_eq (r : ℝ) : G42.B r=B r := by
  unfold G42.B B
  rw [g42_Z_eq]
  ring
lemma g42_h_eq (x : ℝ) : G42.h x=pointHigh x := by
  unfold G42.h pointHigh
  rw [show (-(1:ℝ)/6)=-(1/6:ℝ) by ring,show (-(1:ℝ)/3)=-(1/3:ℝ) by ring]
  ring
lemma g42_V_eq : G42.V=Vinf := by norm_num [G42.V,Vinf]
lemma g42_L1_eq : G42.L1=L1inf := by norm_num [G42.L1,L1inf]
lemma g42_H0_eq : G42.H0=Hinf := by
  unfold G42.H0 Hinf hInf
  rw [g42_V_eq,g42_X0_eq,g42_R0_eq,g42_h_eq,show (-(1:ℝ)/6)=-(1/6:ℝ) by ring]
  ring
lemma g42_mhalf_eq : G42.mhalf=mhalfInf := by
  unfold G42.mhalf mhalfInf
  rw [g42_V_eq,g42_L1_eq,show (5/2:ℝ)=2.5 by norm_num]
lemma g42_mone_eq : G42.mone=moneInf := by
  unfold G42.mone moneInf
  rw [g42_V_eq,g42_L1_eq]
  ring
lemma g42_small_h_eq : G42.small_h=smallHinf := by
  unfold G42.small_h smallHinf
  rw [g42_L1_eq,g42_V_eq,g42_R0_eq,g42_X0_eq,
    show (3/2:ℝ)=1.5 by norm_num,show (-(1:ℝ)/6)=-(1/6:ℝ) by ring,
    show (-(1:ℝ)/3)=-(1/3:ℝ) by ring]
  ring
lemma g42_small_cub_eq : G42.small_cub=smallCubInf := by
  unfold G42.small_cub G42.tr G42.Xfloor smallCubInf x0
  rw [g42_L1_eq,g42_R0_eq,g42_X0_eq]
  norm_num
lemma g42_kappa_eq : G42.kappa=kappa := by
  unfold G42.kappa kappa sieveRatio
  rw [g42_X4_eq,log_div (by linarith [XinfMin_large] : XinfMin≠0) (by norm_num : (15:ℝ)≠0)]
  ring
lemma g42_Lc_eq (r : ℝ) : G42.Lc r=cumulativeBound r := by
  unfold G42.Lc cumulativeBound
  rw [g42_kappa_eq]
  ring

lemma g42_cap_denominator_eq {r : ℝ} (hr : 0<r) :
    log (9*(Vinf*XinfS)^(1/3:ℝ)/(2.004*(10*min r Rinf0))) =
      baseC (log Ninf)-log (min r Rinf0) := by
  have hm : 0<min r Rinf0 := lt_min hr Rinf0_pos
  have hX : 0<Vinf*XinfS := mul_pos (by norm_num [Vinf]) XinfS_pos
  rw [show 9*(Vinf*XinfS)^(1/3:ℝ)/(2.004*(10*min r Rinf0)) =
    (9/20.04)*((0.01*0.12/969)*Ninf)^(1/3:ℝ)/min r Rinf0 by
      unfold Vinf XinfS cS; ring_nf]
  have hb : 0<(0.01*0.12/969:ℝ)*Ninf := mul_pos (by norm_num) Ninf_pos
  have hpow : 0<((0.01*0.12/969:ℝ)*Ninf)^(1/3:ℝ) := rpow_pos_of_pos hb _
  rw [log_div (mul_ne_zero (by norm_num) hpow.ne') hm.ne',log_mul (by norm_num) hpow.ne',
    log_rpow hb,log_mul (by norm_num) Ninf_pos.ne']
  unfold baseC nC
  ring

lemma g42_cap_eq {r : ℝ} (hr : 0<r) : G42.cap r=capInf r := by
  unfold G42.cap capInf capCore
  dsimp only
  rw [g42_R0_eq,g42_V_eq,g42_X0_eq]
  have he : (2004/1000:ℝ)=2.004 := by norm_num
  rw [he,g42_cap_denominator_eq hr]
  rw [show (4:ℝ)*(10*min r Rinf0)=40*min r Rinf0 by ring]
  unfold Rinf0
  ring

lemma g42_maxA_eq {r : ℝ} (hr : 0<r) :
    max (G42.A r (G42.cap r)) (G42.A (10*r) (G42.Ru (10*r))/√10)=maxAInf r := by
  unfold maxAInf ACapInf
  rw [g42_A_eq,g42_cap_eq hr]
  unfold G42.A
  rw [g42_Z_eq]
  congr 1 <;> ring
lemma g42_maxB_eq (r : ℝ) :
    max (G42.B r) (G42.B (10*r)/10)=maxBInf r := by
  unfold maxBInf
  rw [g42_B_eq,g42_B_eq]

lemma g42_eps_eq {r : ℝ} (hr : 0<r) : G42.eps r=epsInf r := by
  unfold G42.eps epsInf
  dsimp only
  rw [g42_maxA_eq hr,g42_maxB_eq,g42_H0_eq,g42_R0_eq,g42_mhalf_eq,g42_mone_eq,
    g42_A_eq,g42_B_eq,g42_small_h_eq,g42_small_cub_eq]
  unfold G42.Mhalf G42.Mone
  ring

lemma g42_E_eq {r : ℝ} (hr : 0<r) : G42.E r=EInf r := by
  unfold G42.E EInf
  rw [g42_eps_eq hr]

lemma g42_mesh_eq (i : ℕ) : G42.rMesh i=infMesh i := by
  unfold G42.rMesh G42.r0 infMesh
  rw [show (51/50:ℝ)=102/100 by norm_num]

lemma g42_total_eq :
    G42.totalBound=213.221*(infLayerBudget+EInf Rinf0*(log Ninf+0.4)) := by
  unfold G42.totalBound infLayerBudget G42.meshSum
  have hm (i : ℕ) : 0< infMesh i := (by norm_num : (0:ℝ)<300000).trans_le (infMesh_ge i)
  have hs : (∑ i ∈ Finset.range 1000, G42.E (G42.rMesh i)*
      (G42.Lc (G42.rMesh (i+1))-G42.Lc (G42.rMesh i))) =
      ∑ i ∈ Finset.range 1000, EInf (infMesh i)*
      (cumulativeBound (infMesh (i+1))-cumulativeBound (infMesh i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [g42_mesh_eq,g42_mesh_eq,g42_E_eq (hm i),g42_Lc_eq,g42_Lc_eq]
  rw [hs,g42_mesh_eq,g42_mesh_eq,infMesh_zero,g42_R0_eq,g42_L0_eq,g42_kappa_eq,
    g42_E_eq (by norm_num : (0:ℝ)<300000),g42_E_eq (hm 1000),g42_E_eq Rinf0_pos,g42_Lc_eq]
  unfold G42.K
  ring

#print axioms g42_total_eq
end Kourovka.Analytic
