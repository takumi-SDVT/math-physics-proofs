import Kourovka.Analytic.ReducedSupport

namespace Kourovka.Analytic.FiniteFourier
open scoped BigOperators

theorem reducedCoeff_zero_of_reduced_exponent {A Q c m p : ℕ}
    (hQ : 0 < Q) (hm : 0 < m) (hp : p.Prime)
    (hA : A.Coprime Q)
    (hhigh : max 1 (m.factorization p) < (Q / Nat.gcd Q c).factorization p) :
    reducedCoeff A Q c m = 0 := by
  let g := Nat.gcd Q c
  let b := Q/g
  let d := reducedMod Q c m
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left c hQ
  have hgQ : g ∣ Q := Nat.gcd_dvd_left Q c
  have hgc : g ∣ c := Nat.gcd_dvd_right Q c
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hQ hgQ) hg0
  have hd : 0 < d := reducedMod_pos hQ hm
  change max 1 (m.factorization p) < b.factorization p at hhigh
  have hpb : p ∣ b := (hp.dvd_iff_one_le_factorization hb.ne').mpr (by omega)
  have hcop : b.Coprime (c/g) := Nat.coprime_div_gcd_div_gcd hg0
  have hdm : m ∣ d := Nat.dvd_lcm_left m b
  have hdb : b ∣ d := Nat.dvd_lcm_right m b
  have hdf : d.factorization p = b.factorization p := by
    change (Nat.lcm m b).factorization p = _
    rw [Nat.factorization_lcm hm.ne' hb.ne', Finsupp.sup_apply]
    exact max_eq_right (by omega)
  have hpsq : p^2 ∣ d := (hp.pow_dvd_iff_le_factorization hd.ne').mpr (by omega)
  have hpd : p ∣ d/m := by
    have hpos := Nat.div_pos (Nat.le_of_dvd hd hdm) hm
    apply (hp.dvd_iff_one_le_factorization hpos.ne').mpr
    rw [Nat.factorization_div hdm, Finsupp.tsub_apply,hdf]
    omega
  have hap : Nat.gcd d m ∣ d/p := by
    apply (Nat.gcd_dvd_right d m).trans
    apply Nat.dvd_div_of_mul_dvd
    rw [mul_comm]
    exact Nat.mul_dvd_of_dvd_div hdm hpd
  have hpcg : ¬ p ∣ c/g := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb h)
  have hpA : ¬ p ∣ A := by
    intro ha
    have hpQ : p ∣ Q := hpb.trans (Nat.div_dvd_of_dvd hgQ)
    exact hp.not_dvd_one (hA.gcd_eq_one ▸ Nat.dvd_gcd ha hpQ)
  have hpdb : ¬ p ∣ d/b := by
    intro h
    have hpos := Nat.div_pos (Nat.le_of_dvd hd hdb) hb
    have hh := (hp.dvd_iff_one_le_factorization hpos.ne').mp h
    rw [Nat.factorization_div hdb,Finsupp.tsub_apply,hdf,Nat.sub_self] at hh
    omega
  have hpk : ¬p ∣ reducedFreq A Q c m := by
    change ¬p ∣ A*(c/g)*(d/b)
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact hpA h
      · exact hpcg h
    · exact hpdb h
  unfold reducedCoeff
  rw [dif_pos hd]
  letI : NeZero d := ⟨hd.ne'⟩
  have hzero := prime_square_ap_sum_zero (q:=d) hp hpsq m
    (reducedFreq A Q c m) hap hpk
  rw [hzero,zero_div]

#print axioms reducedCoeff_zero_of_reduced_exponent
end Kourovka.Analytic.FiniteFourier
