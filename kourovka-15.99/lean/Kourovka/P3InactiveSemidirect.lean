import Kourovka.P3Count
import Kourovka.A5.AbelianPowerSeries
import Kourovka.A5.PrimeFlagRigidity
import Mathlib.Data.Nat.Choose.Dvd

/-! A characteristic prime flag in the nonabelian exponent-p² model of order p³.
Power formulas adapted from Li Xiang, P3Group.NonAbelianCase (Apache-2.0;
vendored original 822647a, see vendor/p3group/NOTICE-ORIGIN.md).
The characteristic flag, cardinalities, and rigidity below are new joins. -/
noncomputable section
namespace Kourovka1599.P3InactiveSemidirect
open P3Group P3Group.SemidirectP2P Subgroup
open Kourovka1599.A5
private theorem pp_eq_zero (p : ℕ) [Fact (Nat.Prime p)] :
    (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  have h : ((p * p : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [show p * p = p ^ 2 from (sq p).symm]
    exact CharP.cast_eq_zero (ZMod (p ^ 2)) (p ^ 2)
  rwa [Nat.cast_mul] at h

private theorem val_mul_p_add (p : ℕ) [hp : Fact (Nat.Prime p)]
    (k1 k2 : ZMod p) :
    ((k1 + k2).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
    (k1.val : ZMod (p ^ 2)) * ↑p + (k2.val : ZMod (p ^ 2)) * ↑p := by
  rw [← add_mul, ← Nat.cast_add, ZMod.val_add]
  set n := k1.val + k2.val
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [Nat.cast_add, Nat.cast_mul, add_mul,
      mul_comm (↑p : ZMod (p ^ 2)) (↑(n / p) : ZMod (p ^ 2)),
      mul_assoc, pp_eq_zero, mul_zero, zero_add]

private theorem semidirectP2P_pow_b (p : ℕ) [hp : Fact (Nat.Prime p)]
    (x : SemidirectP2P p) (n : ℕ) : (x ^ n).b = (n : ZMod p) * x.b := by
  induction n with
  | zero => simp [pow_zero, one_b']
  | succ n ih =>
    have h_eq := congr_arg SemidirectP2P.b (pow_succ x n)
    rw [h_eq, mul_b', ih, Nat.cast_succ, add_mul, one_mul]

private theorem semidirectP2P_pow_a (p : ℕ) [hp : Fact (Nat.Prime p)]
    (x : SemidirectP2P p) (n : ℕ) :
    (x ^ n).a = (n : ZMod (p ^ 2)) * x.a +
      (Nat.choose n 2 : ZMod (p ^ 2)) * ((x.b.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * x.a) := by
  induction n with
  | zero => simp [pow_zero, one_a']
  | succ n ih =>
    have h_eq := congr_arg SemidirectP2P.a (pow_succ x n)
    rw [h_eq, mul_a', ih, semidirectP2P_pow_b]
    have hval : ((↑n * x.b).val : ZMod (p ^ 2)) * (↑p : ZMod (p ^ 2)) =
        (n : ZMod (p ^ 2)) * (↑x.b.val * ↑p) := by
      clear ih h_eq
      induction n with
      | zero => simp [ZMod.val_zero]
      | succ m ihm =>
        rw [Nat.cast_succ, add_mul (↑m : ZMod p), one_mul,
            val_mul_p_add, ihm, Nat.cast_succ, add_mul, one_mul]
    rw [hval, Nat.cast_succ, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.cast_add, add_mul, add_mul, one_mul]
    ring


variable (p : ℕ) [Fact p.Prime] [Fact (3<p)]
abbrev G := SemidirectP2P p

theorem pow_p_a (x : G p) : (x^p).a = (p : ZMod (p^2))*x.a := by
  rw [semidirectP2P_pow_a]
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).dvd_choose_self (k:=2) (by decide) (by have := (Fact.out : 3<p); omega)
  rw [hk,Nat.cast_mul]
  have hpp := pp_eq_zero p
  calc
    _ = (p : ZMod (p^2))*x.a + (p*p)*((k : ZMod (p^2))*x.b.val*x.a) := by ring
    _ = _ := by rw [hpp,zero_mul,add_zero]

theorem pow_p_b (x : G p) : (x^p).b=0 := by
  rw [semidirectP2P_pow_b,CharP.cast_eq_zero (ZMod p) p,zero_mul]

def omegaOne : Subgroup (G p) where
  carrier := {x | (p : ZMod (p^2))*x.a=0}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change (p : ZMod (p^2))*x.a=0 at hx
    change (p : ZMod (p^2))*y.a=0 at hy
    change (p : ZMod (p^2))*(x*y).a=0
    rw [mul_a']
    calc
      _ = (p : ZMod (p^2))*x.a + p*y.a + (p*p)*(x.b.val*y.a) := by ring
      _ = 0 := by rw [hx,hy,pp_eq_zero,zero_mul]; simp
  inv_mem' := by
    intro x hx
    change (p : ZMod (p^2))*x.a=0 at hx
    change (p : ZMod (p^2))*(-x.a+(x.b.val : ZMod (p^2))*p*x.a)=0
    calc
      _ = -((p : ZMod (p^2))*x.a)+(p*p)*(x.b.val*x.a) := by ring
      _ = 0 := by rw [hx,pp_eq_zero,zero_mul]; simp

theorem mem_omegaOne (x : G p) : x∈omegaOne p ↔ x^p=1 := by
  change (p : ZMod (p^2))*x.a=0 ↔ x^p=1
  constructor
  · intro h
    ext
    · rw [pow_p_a,h,one_a']
    · rw [pow_p_b,one_b']
  · intro h
    have he := congrArg SemidirectP2P.a h
    rwa [pow_p_a,one_a'] at he

instance : (omegaOne p).Characteristic := by
  apply characteristic_iff_comap_eq.mpr
  intro σ
  ext x
  rw [mem_comap,mem_omegaOne,mem_omegaOne,← map_pow]
  exact map_eq_one_iff σ.toMonoidHom σ.injective

theorem omega_card : Nat.card (omegaOne p)=p^2 := by
  let e : omegaOne p ≃ {a : ZMod (p^2) // p • a=0} × ZMod p := {
    toFun x := (⟨x.1.a,by rw [nsmul_eq_mul]; exact x.2⟩,x.1.b)
    invFun x := ⟨⟨x.1.1,x.2⟩,by change (p : ZMod (p^2))*x.1.1=0; rw [← nsmul_eq_mul]; exact x.1.2⟩
    left_inv x := by cases x; rfl
    right_inv x := by cases x; rfl }
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_zmod]
  have h := AbelianPowerSeries.card_zmod_pow_torsion_general (p:=p) (e:=2) (d:=1) (Fact.out : p.Prime)
  simp only [pow_one,min_eq_left (by decide : 1≤2)] at h
  rw [h,pow_two]

theorem cast_val_mul_p_zero {b : ZMod p}
    (h : (b.val : ZMod (p^2))*p=0) : b=0 := by
  have hd : p^2∣b.val*p := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h)
  obtain ⟨k,hk⟩ := hd
  have eq : b.val*p=(p*k)*p := hk.trans (by ring)
  have e := Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos eq
  have hlt := ZMod.val_lt b
  have hz : b.val=0 := by
    by_contra hn
    have hd : p∣b.val := ⟨k,e⟩
    exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  exact (ZMod.val_eq_zero b).mp hz

theorem center_iff (x : G p) :
    x∈center (G p) ↔ x.b=0 ∧ (p : ZMod (p^2))*x.a=0 := by
  constructor
  · intro hx
    have h1 := congrArg SemidirectP2P.a ((mem_center_iff.mp hx) (⟨1,0⟩ : G p))
    have h2 := congrArg SemidirectP2P.a ((mem_center_iff.mp hx) (⟨0,1⟩ : G p))
    have e1 : (x.b.val : ZMod (p^2))*p=0 := by
      change 1+x.a+((0 : ZMod p).val : ZMod (p^2))*p*x.a =
        x.a+1+(x.b.val : ZMod (p^2))*p*1 at h1
      simp only [ZMod.val_zero,Nat.cast_zero,zero_mul,mul_zero,add_zero,mul_one] at h1
      linear_combination -h1
    have e2 : (p : ZMod (p^2))*x.a=0 := by
      change 0+x.a+((1 : ZMod p).val : ZMod (p^2))*p*x.a =
        x.a+0+(x.b.val : ZMod (p^2))*p*0 at h2
      simp only [ZMod.val_one,Nat.cast_one,zero_add,add_zero,mul_zero,one_mul,add_eq_left] at h2
      exact h2
    exact ⟨cast_val_mul_p_zero p e1,e2⟩
  · rintro ⟨hb,ha⟩
    apply mem_center_iff.mpr
    intro y
    ext
    · rw [mul_a',mul_a',hb,ZMod.val_zero,Nat.cast_zero,zero_mul,zero_mul,add_zero,mul_assoc,ha,mul_zero,add_zero,add_comm]
    · rw [mul_b',mul_b',add_comm]

theorem center_card : Nat.card (center (G p))=p := by
  let e : center (G p) ≃ {a : ZMod (p^2) // p • a=0} := {
    toFun x := ⟨x.1.a,by simpa [nsmul_eq_mul] using (center_iff p x.1).mp x.2 |>.2⟩
    invFun a := ⟨⟨a.1,0⟩,(center_iff p _).mpr ⟨rfl,by simpa [nsmul_eq_mul] using a.2⟩⟩
    left_inv x := by apply Subtype.ext; ext; rfl; exact ((center_iff p x.1).mp x.2).1.symm
    right_inv a := rfl }
  rw [Nat.card_congr e]
  simpa only [pow_one,min_eq_left (by decide : 1≤2)] using
    AbelianPowerSeries.card_zmod_pow_torsion_general (p:=p) (e:=2) (d:=1) (Fact.out : p.Prime)

theorem semidirect_trivial {x : ℕ} (σ : MulAut (G p)) (hpow : σ^x=1)
    (hcop : x.Coprime (p*(p-1))) : σ=1 := by
  let B : ℕ→Subgroup (G p) := fun i => if i=0 then ⊥ else if i=1 then center _ else if i=2 then omegaOne p else ⊤
  have hbot : B 0=⊥ := rfl
  have htop : B 3=⊤ := by simp [B]
  have hle : ∀ i<3, B i≤B (i+1) := by
    intro i hi
    interval_cases i <;> simp [B]
    intro g hg
    exact (center_iff p g).mp hg |>.2
  have hc : ∀ i≤3,Nat.card (B i)=p^i := by
    intro i hi
    interval_cases i
    · simp [B]
    · change Nat.card (center (G p)) = p^1
      rw [center_card,pow_one]
    · exact omega_card p
    · change Nat.card (⊤ : Subgroup (G p))=p^3
      rw [Subgroup.card_top,SemidirectP2P.card_semidirectP2P]
  have hchar : ∀ i≤3,(B i).Characteristic := by
    intro i hi
    interval_cases i <;> simp [B] <;> infer_instance
  exact PrimeFlagRigidity.eq_one_of_characteristic_prime_flag B 3 hbot htop hle hc hchar
    (Fact.out : p.Prime) σ hpow hcop

#print axioms semidirect_trivial
end Kourovka1599.P3InactiveSemidirect
