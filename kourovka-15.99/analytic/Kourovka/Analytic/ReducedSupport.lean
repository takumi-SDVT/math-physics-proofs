import Kourovka.Analytic.PrimePowerCancellation
import Mathlib.Data.Nat.Factorization.Basic

/-! Cancellation for the reduced rational phase in R12b §1.
Only the additive-character finite coefficient is defined here; its
identification with the original exponential sum is a separate theorem. -/
namespace Kourovka.Analytic.FiniteFourier
open scoped BigOperators

def reducedMod (Q c m : ℕ) : ℕ := Nat.lcm m (Q / Nat.gcd Q c)

def reducedFreq (A Q c m : ℕ) : ℕ :=
  A * (c / Nat.gcd Q c) * (reducedMod Q c m / (Q / Nat.gcd Q c))

theorem reducedMod_pos {Q c m : ℕ} (hQ : 0 < Q) (hm : 0 < m) :
    0 < reducedMod Q c m := by
  unfold reducedMod
  have hg := Nat.gcd_pos_of_pos_left c hQ
  have hdiv := Nat.div_pos (Nat.le_of_dvd hQ (Nat.gcd_dvd_left Q c)) hg
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' hdiv.ne')

noncomputable def reducedCoeff (A Q c m : ℕ) : ℂ :=
  if hd : 0 < reducedMod Q c m then
    letI : NeZero (reducedMod Q c m) := ⟨hd.ne'⟩
    (∑ r ∈ apAllowed (reducedMod Q c m) (fun _ : Unit => m) (),
      ZMod.stdAddChar ((reducedFreq A Q c m : ZMod (reducedMod Q c m))*r)) /
      ((Nat.totient (reducedMod Q c m) : ℕ) : ℂ)
  else 0

theorem reducedCoeff_zero_of_exponent {A Q c m p : ℕ}
    (hQ : 0 < Q) (hm : 0 < m) (hp : p.Prime)
    (hA : A.Coprime Q) (hc : ¬ p ∣ c)
    (hhigh : max 1 (m.factorization p) < Q.factorization p) :
    reducedCoeff A Q c m = 0 := by
  let g := Nat.gcd Q c
  let b := Q/g
  let d := reducedMod Q c m
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left c hQ
  have hgQ : g ∣ Q := Nat.gcd_dvd_left Q c
  have hgc : g ∣ c := Nat.gcd_dvd_right Q c
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hQ hgQ) hg0
  have hd : 0 < d := reducedMod_pos hQ hm
  have hpg : ¬ p ∣ g := fun h => hc (h.trans hgc)
  have hgf : g.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpg
  have hbf : b.factorization p = Q.factorization p := by
    change (Q/g).factorization p = _
    rw [Nat.factorization_div hgQ, Finsupp.tsub_apply, hgf, Nat.sub_zero]
  have hdm : m ∣ d := Nat.dvd_lcm_left m b
  have hdb : b ∣ d := Nat.dvd_lcm_right m b
  have hdf : d.factorization p = Q.factorization p := by
    change (Nat.lcm m b).factorization p = _
    rw [Nat.factorization_lcm hm.ne' hb.ne', Finsupp.sup_apply, hbf]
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
  have hpcg : ¬ p ∣ c/g := fun h => hc (h.trans (Nat.div_dvd_of_dvd hgc))
  have hpA : ¬ p ∣ A := by
    intro ha
    have hpQ : p ∣ Q := (hp.dvd_iff_one_le_factorization hQ.ne').mpr (by omega)
    exact hp.not_dvd_one (hA.gcd_eq_one ▸ Nat.dvd_gcd ha hpQ)
  have hpdb : ¬ p ∣ d/b := by
    intro h
    have hpos := Nat.div_pos (Nat.le_of_dvd hd hdb) hb
    have hh := (hp.dvd_iff_one_le_factorization hpos.ne').mp h
    rw [Nat.factorization_div hdb,Finsupp.tsub_apply,hdf,hbf,Nat.sub_self] at hh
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

def r12c : Fin 5 → ℕ := ![969,152,38,136,204]
def r12m : Fin 5 → ℕ := ![4,6,12,12,4]

noncomputable def r12CoeffProduct (A Q : ℕ) : ℂ :=
  ∏ i : Fin 5, reducedCoeff A Q (r12c i) (r12m i)

theorem r12_active_coeff {p : ℕ} (hp : p.Prime) :
    ∃ i : Fin 5, ¬ p ∣ r12c i := by
  by_contra! h
  have h0 : p ∣ 969 := h 0
  have h1 : p ∣ 152 := h 1
  have h3 : p ∣ 136 := h 3
  have hg := Nat.dvd_gcd (Nat.dvd_gcd h0 h1) h3
  have he : Nat.gcd (Nat.gcd 969 152) 136 = 1 := by decide
  exact hp.not_dvd_one (he ▸ hg)

theorem r12_mod_pos (i : Fin 5) : 0 < r12m i := by
  fin_cases i <;> decide

theorem r12_mod_dvd12 (i : Fin 5) : r12m i ∣ 12 := by
  fin_cases i <;> decide

theorem r12_prime_ge5_zero {A Q p : ℕ} (hQ : 0 < Q) (hA : A.Coprime Q)
    (hp : p.Prime) (h5 : 5 ≤ p) (hsq : p^2 ∣ Q) :
    r12CoeffProduct A Q = 0 := by
  obtain ⟨i,hc⟩ := r12_active_coeff hp
  have hn : ¬ p ∣ 12 := by
    intro h
    have h' : p ∣ 2^2*3 := h
    rcases hp.dvd_mul.mp h' with h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      omega
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      omega
  have hmzero := Nat.factorization_eq_zero_of_not_dvd
    (show ¬p ∣ r12m i from fun h => hn (h.trans (r12_mod_dvd12 i)))
  have hv := (hp.pow_dvd_iff_le_factorization hQ.ne').mp hsq
  have hz := reducedCoeff_zero_of_exponent hQ (r12_mod_pos i) hp hA hc (by rw [hmzero]; omega)
  exact Finset.prod_eq_zero (Finset.mem_univ i) hz

theorem r12_prime_two_zero {A Q : ℕ} (hQ : 0 < Q) (hA : A.Coprime Q)
    (h8 : 8 ∣ Q) : r12CoeffProduct A Q = 0 := by
  have hv : 3 ≤ Q.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hQ.ne').mp h8
  have hm : (r12m 0).factorization 2 < 3 := by
    have hn : ¬ 2^3 ∣ r12m 0 := by decide
    exact lt_of_not_ge (fun h => hn ((Nat.prime_two.pow_dvd_iff_le_factorization (r12_mod_pos 0).ne').mpr h))
  have hz := reducedCoeff_zero_of_exponent hQ (r12_mod_pos 0) Nat.prime_two hA
    (show ¬ 2 ∣ r12c 0 by decide) (by omega)
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 5)) hz

theorem r12_prime_three_zero {A Q : ℕ} (hQ : 0 < Q) (hA : A.Coprime Q)
    (h9 : 9 ∣ Q) : r12CoeffProduct A Q = 0 := by
  have hv : 2 ≤ Q.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hQ.ne').mp h9
  have hm : (r12m 1).factorization 3 < 2 := by
    have hn : ¬ 3^2 ∣ r12m 1 := by decide
    exact lt_of_not_ge (fun h => hn ((Nat.prime_three.pow_dvd_iff_le_factorization (r12_mod_pos 1).ne').mpr h))
  have hz := reducedCoeff_zero_of_exponent hQ (r12_mod_pos 1) Nat.prime_three hA
    (show ¬ 3 ∣ r12c 1 by decide) (by omega)
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 5)) hz

#print axioms reducedCoeff_zero_of_exponent
#print axioms r12_prime_ge5_zero
#print axioms r12_prime_two_zero
#print axioms r12_prime_three_zero
end Kourovka.Analytic.FiniteFourier
