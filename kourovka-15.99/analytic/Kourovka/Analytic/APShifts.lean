import Kourovka.Analytic.CircleSums
import Kourovka.Analytic.FiniteFourier

noncomputable section
namespace Kourovka.Analytic
open A17Local
open scoped BigOperators

def shift4 : Fin 3→ℝ := ![0,1/4,3/4]
def coeff4 : Fin 3→ℂ := ![1/2,-Complex.I/4,Complex.I/4]
def shift6 (i : Fin 3) : ℝ := (i.val:ℝ)/3
def coeff6 (i : Fin 3) : ℂ := e (-(i.val:ℝ)/3)/3

lemma e_quarter : e (1/4)=Complex.I := by
  unfold e
  have he : (2 * (Real.pi:ℂ) * Complex.I * ((1/4:ℝ):ℂ)) = (Real.pi:ℂ)/2*Complex.I := by push_cast; ring
  rw [he,Complex.exp_pi_div_two_mul_I]

lemma e_threequarter : e (3/4)=-Complex.I := by
  have hhalf : e (1/2)=-1 := by
    unfold e
    rw [← Complex.exp_pi_mul_I]
    congr 1; push_cast; ring
  rw [show (3/4:ℝ)=1/2+1/4 by norm_num,e_add,hhalf,e_quarter,neg_one_mul]

lemma e_mod_four (n b : ℕ) :
    e ((n:ℝ)*b/4)=e (((n%4:ℕ):ℝ)*b/4) := by
  have h : (n:ℝ)=(n%4:ℕ)+4*(n/4:ℕ) := by exact_mod_cast (Nat.mod_add_div n 4).symm
  rw [show (n:ℝ)*b/4=((n%4:ℕ):ℝ)*b/4 + ((n/4*b:ℕ):ℝ) by push_cast; nlinarith [congrArg (fun x:ℝ=>x*(b:ℝ)) h],
    e_add,e_nat,mul_one]

theorem ap4_odd_projection (n : ℕ) (hn : n%2=1) :
    (if n%4=1 then (1:ℂ) else 0)=∑ i:Fin 3, coeff4 i*e ((n:ℝ)*shift4 i) := by
  rw [Fin.sum_univ_three]
  change _ = (1/2:ℂ)*e (n*0)+(-Complex.I/4)*e (n*(1/4))+ (Complex.I/4)*e (n*(3/4))
  simp only [mul_zero,e_zero,mul_one]
  have hh1 : e ((n:ℝ)*(1/4))=e (((n%4:ℕ):ℝ)/4) := by
    convert e_mod_four n 1 using 1 <;> congr 1 <;> ring
  have hh3 : e ((n:ℝ)*(3/4))=e (((n%4:ℕ):ℝ)*3/4) := by
    convert e_mod_four n 3 using 1 <;> congr 1 <;> ring
  rw [hh1,hh3]
  have hn4 : n%4=1 ∨ n%4=3 := by omega
  rcases hn4 with h|h
  · rw [h,if_pos rfl]
    norm_num [e_quarter,e_threequarter]
    ring_nf
    norm_num [Complex.I_sq]
  · rw [h,if_neg (by decide : (3:ℕ)≠1)]
    have hh : e (9/4)=Complex.I := by
      rw [show (9/4:ℝ)=1/4+2 by norm_num,e_add,show e (2:ℝ)=1 from e_nat 2,e_quarter,mul_one]
    norm_num [e_threequarter,hh]
    ring_nf
    norm_num [Complex.I_sq]

lemma mod3_char (n : ℕ) (i : Fin 3) :
    e (((n:ℝ)-1)*i.val/3)=ZMod.stdAddChar ((ZMod.finEquiv 3 i)*((n:ZMod 3)-1)) := by
  have he : ((ZMod.finEquiv 3 i)*((n:ZMod 3)-1)) = (((i.val:ℤ)*((n:ℤ)-1):ℤ):ZMod 3) := by
    push_cast
    have hh : ZMod.finEquiv 3 i = (i.val:ZMod 3) := by
      apply ZMod.val_injective
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
      rfl
    rw [hh]
  rw [he,ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

theorem ap6_odd_projection (n : ℕ) (hn : n%2=1) :
    (if n%6=1 then (1:ℂ) else 0)=∑ i:Fin 3, coeff6 i*e ((n:ℝ)*shift6 i) := by
  have hm (i : Fin 3) : coeff6 i*e ((n:ℝ)*shift6 i) =
      ZMod.stdAddChar ((ZMod.finEquiv 3 i)*((n:ZMod 3)-1))/3 := by
    unfold coeff6 shift6
    rw [div_mul_eq_mul_div,← e_add,show -(i.val:ℝ)/3+n*((i.val:ℝ)/3)=
       ((n:ℝ)-1)*i.val/3 by ring,mod3_char]
  simp_rw [hm]
  rw [← Finset.sum_div]
  have hh := AddChar.sum_mulShift ((n:ZMod 3)-1) (ZMod.isPrimitive_stdAddChar 3)
  have hsum : ∑ i:Fin 3, ZMod.stdAddChar ((ZMod.finEquiv 3 i)*((n:ZMod 3)-1)) =
      ∑ i:ZMod 3, ZMod.stdAddChar (i*((n:ZMod 3)-1)) :=
    Fintype.sum_equiv (ZMod.finEquiv 3).toEquiv _ _ (fun _ => rfl)
  rw [hsum,hh]
  have hmod : ((n:ZMod 3)-1=0) ↔ n%6=1 := by
    rw [sub_eq_zero]
    have h := ZMod.natCast_eq_natCast_iff' n 1 3
    simp only [Nat.cast_one, Nat.reduceMod] at h
    rw [h]
    omega
  rw [if_congr hmod rfl rfl]
  simp [ZMod.card]
  split <;> norm_num

theorem coeff4_l1 : ∑ i:Fin 3,‖coeff4 i‖=1 := by
  rw [Fin.sum_univ_three]
  norm_num [coeff4,norm_div,Complex.norm_I]

theorem coeff6_l1 : ∑ i:Fin 3,‖coeff6 i‖=1 := by
  rw [Fin.sum_univ_three]
  norm_num [coeff6,norm_div,norm_e]

#print axioms ap4_odd_projection
#print axioms ap6_odd_projection
#print axioms coeff4_l1
#print axioms coeff6_l1
end Kourovka.Analytic
