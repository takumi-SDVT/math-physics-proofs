import Kourovka.Deg3
import Kourovka.A5.HighDegreeExclusion
import Kourovka.A5.AbelianPowerSeries

/-! Fixed-point proof of the R8 local exclusions: nonchild primes of
degree above d act trivially on every d-power kernel; a nontrivial
degree-d action forces the kernel itself to be elementary abelian.
No local classification or unproved Burnside automorphism-order
formula is needed. -/
noncomputable section
namespace Kourovka1599.R8KernelRestriction
open Subgroup A5.HighDegreeExclusion
private theorem local_dvd_iff {p x : ℕ} [Fact p.Prime] [Fact x.Prime] (j : ℕ) :
    x∣p^j-1 ↔ orderOf (p : ZMod x) ∣ j := by
  have hp1 : 1≤p^j := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [orderOf_dvd_iff_pow_eq_one,← Nat.cast_pow]
  rw [← ZMod.natCast_eq_zero_iff (p^j-1) x, Nat.cast_sub hp1,Nat.cast_one,sub_eq_zero]
variable {P Q : Type*} [Group P] [Finite P] [Group Q] [Finite Q] [MulDistribMulAction Q P]
variable {q x d : ℕ} [Fact q.Prime] [Fact x.Prime]
variable (hxq : x≠q) (hQ : IsPGroup x Q) (hP : Nat.card P=q^d)
include hxq hQ hP

theorem fixed_top_of_high (hdeg : d<orderOf (q : ZMod x)) :
    FixedPoints.subgroup Q P=⊤ := by
  obtain ⟨w,hw,hcard,hdiv⟩ := fixed_card_dvd (Q:=Q) (Fact.out : q.Prime) hQ hP
  have hwd : w=d := by
    by_contra hne
    have hpos : 0<d-w := by omega
    have hd := prime_dvd_pow_sub_one_of (Fact.out : x.Prime) (Fact.out : q.Prime) hxq hw hdiv
    have ho := Nat.le_of_dvd hpos ((local_dvd_iff (p:=q) (x:=x) (d-w)).mp hd)
    omega
  apply Subgroup.eq_top_of_card_eq
  rw [hcard,hP,hwd]

theorem fixed_bot_or_top (hdeg : d≤orderOf (q : ZMod x)) :
    FixedPoints.subgroup Q P=⊥ ∨ FixedPoints.subgroup Q P=⊤ := by
  obtain ⟨w,hw,hcard,hdiv⟩ := fixed_card_dvd (Q:=Q) (Fact.out : q.Prime) hQ hP
  by_cases hwd : w=d
  · right
    apply Subgroup.eq_top_of_card_eq
    rw [hcard,hP,hwd]
  · have hpos : 0<d-w := by omega
    have hd := prime_dvd_pow_sub_one_of (Fact.out : x.Prime) (Fact.out : q.Prime) hxq hw hdiv
    have ho := Nat.le_of_dvd hpos ((local_dvd_iff (p:=q) (x:=x) (d-w)).mp hd)
    have hw0 : w=0 := by omega
    left
    apply Subgroup.eq_bot_of_card_eq
    rw [hcard,hw0,pow_zero]

theorem invariant_small_fixed (hdeg : d≤orderOf (q : ZMod x)) (H : Subgroup P)
    (hH : ∀ (a : Q) (g : P),g∈H → a • g∈H) (hproper : H≠⊤) :
    H≤FixedPoints.subgroup Q P := by
  obtain ⟨k,hk,hkc⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp (hP ▸ card_subgroup_dvd_card H)
  have hkd : k<d := by
    by_contra hn
    have he : k=d := by omega
    exact hproper (Subgroup.eq_top_of_card_eq H (by rw [hkc,hP,he]))
  obtain ⟨w,hw,hwc,hdiv⟩ := inv_count (Q:=Q) (Fact.out : q.Prime) hQ H hH hkc
  have hwk : w=k := by
    by_contra hn
    have hpos : 0<k-w := by omega
    have hd := prime_dvd_pow_sub_one_of (Fact.out : x.Prime) (Fact.out : q.Prime) hxq hw hdiv
    have ho := Nat.le_of_dvd hpos ((local_dvd_iff (p:=q) (x:=x) (k-w)).mp hd)
    omega
  have he : H⊓FixedPoints.subgroup Q P=H :=
    Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hwc,hkc,hwk])
  exact he ▸ inf_le_right

theorem characteristic_bot_or_top (hdeg : d≤orderOf (q : ZMod x))
    (hfix : FixedPoints.subgroup Q P=⊥) (H : Subgroup P) [H.Characteristic] :
    H=⊥ ∨ H=⊤ := by
  by_cases ht : H=⊤
  · exact Or.inr ht
  · left
    have hH (a : Q) (g : P) (hg : g∈H) : a • g∈H := by
      have hh := (inferInstance : H.Characteristic).fixed (MulDistribMulAction.toMulAut Q P a)
      rw [← hh] at hg
      exact hg
    have hh := invariant_small_fixed hxq hQ hP hdeg H hH ht
    rw [hfix] at hh
    exact le_antisymm hh bot_le

theorem elementary_of_nontrivial (hD : 0<d) (hdeg : d≤orderOf (q : ZMod x))
    (hn : FixedPoints.subgroup Q P≠⊤) :
    (∀ a b : P,a*b=b*a) ∧ ∀ g : P,g^q=1 := by
  have hbot := (fixed_bot_or_top hxq hQ hP hdeg).resolve_right hn
  have hPG : IsPGroup q P := IsPGroup.of_card hP
  haveI : Nontrivial P := (hPG.nontrivial_iff_card).mpr ⟨d,hD,hP⟩
  haveI : Nontrivial (center P) := hPG.center_nontrivial
  have hZ : center P=⊤ := by
    rcases characteristic_bot_or_top hxq hQ hP hdeg hbot (center P) with h0|ht
    · have hcard : Nat.card (center P)=1 := by rw [h0,Subgroup.card_bot]
      exact ((Finite.one_lt_card (α:=center P)).ne' hcard).elim
    · exact ht
  have hcomm (a b : P) : a*b=b*a :=
    ((Subgroup.mem_center_iff.mp (show b∈center P by rw [hZ]; trivial)) a)
  letI : CommGroup P := { (inferInstance : Group P) with mul_comm := hcomm }
  let H := (A5.AbelianPowerSeries.powerHom (G:=P) q).ker
  letI : H.Characteristic := A5.AbelianPowerSeries.ker_power_char q
  have ht : H≠⊥ := by
    have hqdiv : q∣Nat.card P := by rw [hP]; exact dvd_pow_self q hD.ne'
    obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' q hqdiv
    have hmem : g∈H := by
      change g^q=1
      rw [← hg]
      exact pow_orderOf_eq_one g
    intro he
    have hg1 : g=1 := by rw [he] at hmem; exact hmem
    exact (Fact.out : q.Prime).ne_one (by simpa [hg1] using hg.symm)
  have ht' := (characteristic_bot_or_top hxq hQ hP hdeg hbot H).resolve_left ht
  exact ⟨hcomm, fun g => show g∈H from ht' ▸ mem_top g⟩

#print axioms fixed_top_of_high
#print axioms characteristic_bot_or_top
#print axioms elementary_of_nontrivial
end Kourovka1599.R8KernelRestriction
