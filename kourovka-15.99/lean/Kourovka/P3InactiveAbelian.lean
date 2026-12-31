import Kourovka.P3Count
import Kourovka.A5.AbelianPowerSeries

namespace Kourovka1599.P3InactiveAbelian
open Kourovka1599.P3
open Kourovka1599.A5.AbelianPowerSeries
open Kourovka1599.SeriesAction
open Subgroup

variable {p x : ℕ} [hp : Fact p.Prime]

theorem M1_trivial (σ : MulAut (M1 p)) (hpow : σ^x = 1)
    (hcop : x.Coprime (p*(p-1))) : σ = 1 := by
  have hc : Nat.card (M1 p) = p^3 := P3Group.card_cyclicP3 p
  have hqty : Nat.card (MulAut (M1 p)) = p^2*(p-1) := by
    rw [IsCyclic.card_mulAut, hc, Nat.totient_prime_pow hp.out (by decide : 0 < 3)]
  have hxp : x.Coprime p := hcop.coprime_dvd_right (dvd_mul_right p (p-1))
  have hx1 : x.Coprime (p-1) := hcop.coprime_dvd_right (dvd_mul_left (p-1) p)
  have hx : x.Coprime (p^2*(p-1)) := (hxp.pow_right 2).mul_right hx1
  apply orderOf_eq_one_iff.mp
  have hd := orderOf_dvd_natCard σ
  rw [hqty] at hd
  exact Nat.eq_one_of_dvd_coprimes hx (orderOf_dvd_iff_pow_eq_one.mpr hpow) hd

theorem M2_ker_card :
    Nat.card (powerHom (G:=M2 p) p).ker = p^2 := by
  classical
  let e : (powerHom (G:=M2 p) p).ker ≃
      {y : ZMod (p^2) // p • y = 0} × {y : ZMod p // p • y = 0} :=
    { toFun := fun y => ⟨⟨y.val.1.toAdd, congrArg Prod.fst y.property⟩,
                         ⟨y.val.2.toAdd, congrArg Prod.snd y.property⟩⟩
      invFun := fun y => ⟨(Multiplicative.ofAdd y.1.val, Multiplicative.ofAdd y.2.val),
        Prod.ext y.1.property y.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod]
  have h1 := card_zmod_pow_torsion_general (p:=p) (e:=2) (d:=1) hp.out
  simp only [pow_one, min_eq_left (by decide : 1 ≤ 2)] at h1
  have h2 : Nat.card {y : ZMod p // p • y = 0} = p := by
    have hz (y : ZMod p) : p • y = 0 := by
      simpa only [Nat.card_zmod] using (card_nsmul_eq_zero' (x:=y))
    let e' : ZMod p ≃ {y : ZMod p // p • y = 0} :=
      ⟨fun y => ⟨y,hz y⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    rw [← Nat.card_congr e',Nat.card_zmod]
  rw [h1,h2,pow_two]

theorem M2_range_card :
    Nat.card (powerHom (G:=M2 p) p).range = p := by
  have h := card_ker_mul_card_range (powerHom (G:=M2 p) p)
  rw [M2_ker_card, show Nat.card (M2 p) = p^3 from P3Group.card_abelianP2P p,
    show p^3 = p^2*p by ring] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h

theorem M2_range_le_ker :
    (powerHom (G:=M2 p) p).range ≤ (powerHom (G:=M2 p) p).ker := by
  rintro _ ⟨y,rfl⟩
  change (y^p)^p = 1
  rw [← pow_mul, ← pow_two]
  have he : Monoid.exponent (M2 p) = p^2 := P3Group.abelianP2P_exponent p
  have hy := Monoid.pow_exponent_eq_one y
  rw [he] at hy
  exact hy

theorem M2_trivial (σ : MulAut (M2 p)) (hpow : σ^x = 1)
    (hcop : x.Coprime (p*(p-1))) : σ = 1 := by
  classical
  let B : ℕ → Subgroup (M2 p) := fun i =>
    if i=0 then ⊥ else if i=1 then (powerHom p).range else
      if i=2 then (powerHom p).ker else ⊤
  have hbot : B 0 = ⊥ := rfl
  have htop : B 3 = ⊤ := by simp [B]
  have hle : ∀ i < 3, B i ≤ B (i+1) := by
    intro i hi
    interval_cases i <;> simp [B, M2_range_le_ker]
  have hc : ∀ i ≤ 3, Nat.card (B i) = p^i := by
    intro i hi
    have hG : Nat.card (M2 p) = p^3 := P3Group.card_abelianP2P p
    interval_cases i
    · rw [hbot,Subgroup.card_bot,pow_zero]
    · change Nat.card (powerHom (G:=M2 p) p).range = p^1
      rw [M2_range_card,pow_one]
    · change Nat.card (powerHom (G:=M2 p) p).ker = p^2
      exact M2_ker_card
    · rw [htop,Subgroup.card_top,hG]
  have hchar : ∀ i ≤ 3, (B i).Characteristic := by
    intro i hi
    interval_cases i <;> simp [B] <;> first | infer_instance | exact range_power_char p | exact ker_power_char p
  have hn (i : ℕ) (hi : i < 3) : ((B i).subgroupOf (B (i+1))).Normal := inferInstance
  have hq (i : ℕ) (hi : i < 3) : let := hn i hi
      Nat.card (B (i+1) ⧸ (B i).subgroupOf (B (i+1))) = p := by
    letI := hn i hi
    have h := card_eq_card_quotient_mul_card_subgroup ((B i).subgroupOf (B (i+1)))
    rw [Nat.card_congr (subgroupOfEquivOfLe (hle i hi)).toEquiv,
      hc i hi.le,hc (i+1) (by omega),pow_succ'] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) h.symm
  exact eq_one_of_prime_series B 3 hbot htop hle hn hq
    (fun i hi => characteristic_iff_map_eq.mp (hchar i hi) σ)
    hp.out hpow hcop

#print axioms M1_trivial
#print axioms M2_trivial
end Kourovka1599.P3InactiveAbelian
