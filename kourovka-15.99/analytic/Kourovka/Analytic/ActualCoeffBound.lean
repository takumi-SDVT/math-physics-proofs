import Kourovka.Analytic.CharacterNormBound
import Kourovka.Analytic.GoodPart
namespace Kourovka.Analytic
open scoped BigOperators
open Kourovka.Analytic.FiniteFourier
open Kourovka.Analytic.ReducedDenominator

noncomputable def charAPCoeff (d m k : ℕ) : ℂ :=
  if hd : 0<d then
    letI : NeZero d := ⟨hd.ne'⟩
    (d.totient : ℂ)⁻¹ * ∑ r ∈ apAllowed d (fun _ : Unit => m) (), ZMod.stdAddChar ((k : ZMod d)*r)
  else 0

theorem localCoeff_eq_charAPCoeff {m c A Q : ℕ} (hm : 0<m) (hQ : 0<Q) :
    localCoeff m c A Q =
      charAPCoeff (dMod m c Q) m (A*(c/Nat.gcd Q c)*(dMod m c Q/qMod c Q)) := by
  classical
  haveI : NeZero (dMod m c Q) := ⟨(dMod_pos hm c hQ).ne'⟩
  rw [localCoeff_eq_stdAddChar hm hQ]
  unfold charAPCoeff
  rw [dif_pos (dMod_pos hm c hQ)]
  congr 1
  congr 1
  ext r
  rw [mem_apAllowed,Finset.mem_filter]
  simp [Nat.gcd_eq_right (dvd_dMod_left m c Q)]

theorem qMod_mul_good {b n c : ℕ} (hbn : b.Coprime n) (hcn : c.Coprime n) :
    qMod c (b*n) = qMod c b * n := by
  have hg : Nat.gcd (b*n) c = Nat.gcd b c := by
    rw [Nat.gcd_comm (b*n) c, hbn.gcd_mul c,hcn.gcd_eq_one,mul_one,Nat.gcd_comm]
  unfold qMod
  rw [hg,Nat.mul_comm b n,Nat.mul_div_assoc n (Nat.gcd_dvd_left b c),Nat.mul_comm]

theorem dMod_mul_good {b n c m : ℕ} (hbn : b.Coprime n)
    (hcn : c.Coprime n) (hmn : m.Coprime n) :
    dMod m c (b*n) = dMod m c b * n := by
  rw [dMod,qMod_mul_good hbn hcn]
  have hq : (qMod c b).Coprime n := hbn.of_dvd_left (qMod_dvd_self c b)
  have hd : (dMod m c b).Coprime n :=
    (hmn.mul_left hq).of_dvd_left
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · exact dvd_trans (dvd_dMod_left m c b) (dvd_mul_right _ _)
    · exact Nat.mul_dvd_mul_right (qMod_dvd_dMod m c b) n
  · apply hd.mul_dvd_of_dvd_of_dvd
    · apply Nat.lcm_dvd
      · exact Nat.dvd_lcm_left _ _
      · exact (dvd_mul_right _ _).trans (Nat.dvd_lcm_right _ _)
    · exact (dvd_mul_left _ _).trans (Nat.dvd_lcm_right _ _)

theorem actual_coeff_bound_split {b n m c A : ℕ} (hb : 0<b) (hn : 0<n)
    (hm : 0<m) (hbn : b.Coprime n) (hcn : c.Coprime n) (hmn : m.Coprime n)
    (hsq : Squarefree n) (hA : A.Coprime (b*n)) :
    ‖localCoeff m c A (b*n)‖ ≤ (n.totient : ℝ)⁻¹ := by
  have hg : Nat.gcd (b*n) c = Nat.gcd b c := by
    rw [Nat.gcd_comm (b*n) c, hbn.gcd_mul c,hcn.gcd_eq_one,mul_one,Nat.gcd_comm]
  rw [localCoeff_eq_charAPCoeff hm (Nat.mul_pos hb hn),dMod_mul_good hbn hcn hmn,
    qMod_mul_good hbn hcn,hg,Nat.mul_div_mul_right _ _ hn]
  let d := dMod m c b
  have hd : 0<d := dMod_pos hm c hb
  have hdn : d.Coprime n :=
    (hmn.mul_left (hbn.of_dvd_left (qMod_dvd_self c b))).of_dvd_left
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hk : (A*(c/Nat.gcd b c)*(d/qMod c b)).Coprime n :=
    ((hA.of_dvd_right (dvd_mul_left _ _)).mul_left
      (hcn.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b c)))).mul_left
      (hdn.of_dvd_left (Nat.div_dvd_of_dvd (qMod_dvd_dMod m c b)))
  unfold charAPCoeff
  rw [dif_pos (Nat.mul_pos hd hn)]
  letI : NeZero d := ⟨hd.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (d*n) := ⟨(Nat.mul_pos hd hn).ne'⟩
  exact normalized_char_ap_bound hdn hsq m _ (dvd_dMod_left m c b) hk

#print axioms actual_coeff_bound_split
end Kourovka.Analytic
