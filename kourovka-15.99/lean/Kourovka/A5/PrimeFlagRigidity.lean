import Kourovka.A5.SmallCenter
import Kourovka.A5.SeriesAction

/-! A characteristic series with prime-sized successive factors forbids
all prime-order actors not dividing p(p−1). Small-center p⁴ kernels have
such a series, by their verified structural flag. -/
noncomputable section
namespace Kourovka1599.A5.PrimeFlagRigidity
open Subgroup
open Kourovka1599.SeriesAction
open Kourovka1599.A5.SmallCenter

variable {G : Type*} [Group G] [Finite G] {p x : ℕ}

theorem eq_one_of_characteristic_prime_flag (B : ℕ → Subgroup G) (n : ℕ)
    (hbot : B 0=⊥) (htop : B n=⊤)
    (hle : ∀ i<n, B i ≤ B (i+1))
    (hc : ∀ i≤n, Nat.card (B i)=p^i)
    (hchar : ∀ i≤n, (B i).Characteristic)
    (hp : p.Prime) (σ : MulAut G) (hpow : σ^x=1) (hcop : x.Coprime (p*(p-1))) :
    σ=1 := by
  have hn : ∀ i<n, ((B i).subgroupOf (B (i+1))).Normal := by
    intro i hi
    letI : (B i).Characteristic := hchar i hi.le
    infer_instance
  apply eq_one_of_prime_series B n hbot htop hle hn ?_ ?_ hp hpow hcop
  · intro i hi
    letI := hn i hi
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=((B i).subgroupOf (B (i+1)))))
    rw [← card_eq_card_quotient_mul_card_subgroup]
    have he := Nat.card_congr (subgroupOfEquivOfLe (hle i hi)).toEquiv
    rw [he,hc i hi.le,hc (i+1) (by omega),pow_succ]
    exact Nat.mul_comm _ _
  · exact fun i hi => characteristic_iff_map_eq.mp (hchar i hi) σ

theorem small_center_no_order {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G=p^4) (hZ : Nat.card (center G)=p)
    (hx : x.Prime) (hndvd : ¬ x ∣ p*(p-1)) (σ : MulAut G) :
    orderOf σ ≠ x := by
  intro hord
  obtain ⟨F⟩ := flag_exists hG hZ
  let B : ℕ → Subgroup G := fun i =>
    if i=0 then ⊥ else if i=1 then center G else if i=2 then F.H else if i=3 then F.D else ⊤
  have hbot : B 0=⊥ := by simp [B]
  have htop : B 4=⊤ := by simp [B]
  have hle : ∀ i<4, B i ≤ B (i+1) := by
    intro i hi
    interval_cases i <;> simp [B,F.zh,F.hd]
  have hc : ∀ i≤4, Nat.card (B i)=p^i := by
    intro i hi
    interval_cases i <;> simp [B,hZ,F.sizeH,F.sizeD,hG]
  have hchar : ∀ i≤4, (B i).Characteristic := by
    intro i hi
    interval_cases i <;> simp [B]
    · infer_instance
    · infer_instance
    · exact F.charH
    · exact F.charD
    · infer_instance
  have he := eq_one_of_characteristic_prime_flag B 4 hbot htop hle hc hchar
    (Fact.out : p.Prime) σ (hord ▸ pow_orderOf_eq_one σ) (hx.coprime_iff_not_dvd.mpr hndvd)
  exact hx.ne_one (by simpa [he] using hord.symm)

#print axioms eq_one_of_characteristic_prime_flag
#print axioms small_center_no_order
end Kourovka1599.A5.PrimeFlagRigidity
