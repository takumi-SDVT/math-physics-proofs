import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! R12b exact major denominator enumeration, via divisor × multiplier
rather than an unnecessarily large exhaustive search. -/
namespace Kourovka.Analytic.MajorDenominators
open scoped BigOperators
def shifts : Finset ℕ := {3876,456,816}
def denomsFor (a : ℕ) : Finset ℕ :=
  (a.divisors ×ˢ Finset.Icc 1 90).image (fun x => x.1*x.2)
def denoms : Finset ℕ := shifts.biUnion denomsFor

theorem mem_denomsFor {a q : ℕ} (ha : 0 < a) :
    q ∈ denomsFor a ↔ 0 < q ∧ q/q.gcd a ≤ 90 := by
  constructor
  · intro h
    obtain ⟨⟨d,t⟩,hdt,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hd,ht⟩ := Finset.mem_product.mp hdt
    have hda := (Nat.mem_divisors.mp hd).1
    have hdpos := Nat.pos_of_dvd_of_pos hda ha
    have htpos := (Finset.mem_Icc.mp ht).1
    refine ⟨Nat.mul_pos hdpos (by omega),?_⟩
    have hgd : d ∣ (d*t).gcd a := Nat.dvd_gcd (dvd_mul_right d t) hda
    have hgp : 0 < (d*t).gcd a := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hdpos (by omega))
    have hle := Nat.div_le_div_left (a:=d*t) (Nat.le_of_dvd hgp hgd) hdpos
    rw [Nat.mul_div_cancel_left t hdpos] at hle
    exact hle.trans (Finset.mem_Icc.mp ht).2
  · rintro ⟨hq,hbound⟩
    have hg := Nat.gcd_pos_of_pos_left a hq
    have hgd := Nat.gcd_dvd_left q a
    have htpos := Nat.div_pos (Nat.le_of_dvd hq hgd) hg
    apply Finset.mem_image.mpr
    refine ⟨(q.gcd a,q/q.gcd a),Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q a,ha.ne'⟩,Finset.mem_Icc.mpr ⟨htpos,hbound⟩⟩,?_⟩
    rw [mul_comm,Nat.div_mul_cancel hgd]

theorem mem_denoms {q : ℕ} :
    q ∈ denoms ↔ 0 < q ∧ ∃ a ∈ shifts, q/q.gcd a ≤ 90 := by
  rw [denoms, Finset.mem_biUnion]
  constructor
  · rintro ⟨a,ha,hq⟩
    have hap : 0 < a := by simp [shifts] at ha; omega
    have h := (mem_denomsFor hap).mp hq
    exact ⟨h.1,a,ha,h.2⟩
  · rintro ⟨hq,a,ha,hb⟩
    have hap : 0 < a := by simp [shifts] at ha; omega
    exact ⟨a,ha,(mem_denomsFor hap).mpr ⟨hq,hb⟩⟩



set_option maxRecDepth 20000 in
theorem denoms_bound {q : ℕ} (hq : q ∈ denoms) : q ≤ 348840 := by
  obtain ⟨hpos,a,ha,hba⟩ := (mem_denoms).mp hq
  have hapos : 0<a := by simp [shifts] at ha; omega
  have hable : a≤3876 := by simp [shifts] at ha; omega
  have hg : q.gcd a ≤ a := Nat.le_of_dvd hapos (Nat.gcd_dvd_right q a)
  have h : q = q / q.gcd a * q.gcd a := (Nat.div_mul_cancel (Nat.gcd_dvd_left q a)).symm
  calc
    q = q / q.gcd a * q.gcd a := h
    _ ≤ 90*3876 := Nat.mul_le_mul hba (hg.trans hable)
    _ = 348840 := by decide

set_option maxRecDepth 20000 in
theorem denoms_max : denoms.sup id = 348840 := by
  apply le_antisymm
  · exact Finset.sup_le (fun q hq => denoms_bound hq)
  · have h : 348840 ∈ denoms := (mem_denoms).mpr ⟨by decide,3876,by decide,by decide⟩
    exact Finset.le_sup (s:=denoms) (f:=id) h

#print axioms mem_denoms
#print axioms denoms_bound
#print axioms denoms_max
end Kourovka.Analytic.MajorDenominators
