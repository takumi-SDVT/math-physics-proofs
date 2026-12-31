import Kourovka.Analytic.ReducedExactSupport
import Kourovka.Analytic.CharacterNormExact

namespace Kourovka.Analytic
open scoped BigOperators
open Kourovka.Analytic.FiniteFourier
open Kourovka.Analytic.ReducedDenominator
open Kourovka.Analytic.SingularFiniteJoin

/-- The exact criterion implemented by the rational major-arc checker. -/
def normSupport (m c Q : ℕ) : Prop :=
  ∀ p, p.Prime → (qMod c Q).factorization p ≤ max 1 (m.factorization p)

theorem actual_coeff_exact_good {m c A Q : ℕ} (hm : 0<m) (hQ : 0<Q)
    (hA : A.Coprime Q) (hs : normSupport m c Q) :
    ‖localCoeff m c A Q‖ = ((dMod m c Q).totient : ℝ)⁻¹ := by
  let g := Nat.gcd Q c
  let b := qMod c Q
  let d := dMod m c Q
  let n := d/m
  have hg : 0<g := Nat.gcd_pos_of_pos_left c hQ
  have hb : 0<b := qMod_pos c hQ
  have hd : 0<d := dMod_pos hm c hQ
  have hdm : m∣d := dvd_dMod_left m c Q
  have hdb : b∣d := qMod_dvd_dMod m c Q
  have hn : 0<n := Nat.div_pos (Nat.le_of_dvd hd hdm) hm
  have he : m*n = d := Nat.mul_div_cancel' hdm
  have hdf (p : ℕ) : d.factorization p = max (m.factorization p) (b.factorization p) := by
    change (Nat.lcm m b).factorization p = _
    rw [Nat.factorization_lcm hm.ne' hb.ne',Finsupp.sup_apply]
  have hnf (p : ℕ) : n.factorization p = b.factorization p - m.factorization p := by
    change (d/m).factorization p = _
    rw [Nat.factorization_div hdm,Finsupp.tsub_apply,hdf]
    omega
  have hcap (p : ℕ) (hp : p.Prime) : b.factorization p ≤ max 1 (m.factorization p) := hs p hp
  have hzero {p : ℕ} (hp : p.Prime) (hpm : p∣m) : n.factorization p = 0 := by
    have hm' := (hp.dvd_iff_one_le_factorization hm.ne').mp hpm
    rw [hnf]
    have := hcap p hp
    omega
  have hcop : m.Coprime n := by
    by_contra h
    obtain ⟨p,hp,hpm,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hv := (hp.dvd_iff_one_le_factorization hn.ne').mp hpn
    rw [hzero hp hpm] at hv
    omega
  have hsq : Squarefree n := by
    apply (Nat.squarefree_iff_factorization_le_one hn.ne').mpr
    intro p
    by_cases hp : p.Prime
    · have hh := hcap p hp
      rw [hnf]
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  let k := A*(c/g)*(d/b)
  have hkn : k.Coprime n := by
    by_contra h
    obtain ⟨p,hp,hpk,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpnf := (hp.dvd_iff_one_le_factorization hn.ne').mp hpn
    have hmzero : m.factorization p = 0 := by
      have hh : ¬p∣m := fun h => by
        have hz := hzero hp h
        omega
      exact Nat.factorization_eq_zero_of_not_dvd hh
    rw [hnf,hmzero,Nat.sub_zero] at hpnf
    have hpb : p∣b := (hp.dvd_iff_one_le_factorization hb.ne').mpr hpnf
    have hpQ : p∣Q := hpb.trans (qMod_dvd_self c Q)
    have hpc : ¬p∣c/g := fun h => hp.not_dvd_one
      ((Nat.coprime_div_gcd_div_gcd hg).gcd_eq_one ▸ Nat.dvd_gcd hpb h)
    have hpA : ¬p∣A := fun h => hp.not_dvd_one (hA.gcd_eq_one ▸ Nat.dvd_gcd h hpQ)
    have hpd : ¬p∣d/b := by
      intro h
      have hpos := Nat.div_pos (Nat.le_of_dvd hd hdb) hb
      have hv := (hp.dvd_iff_one_le_factorization hpos.ne').mp h
      rw [Nat.factorization_div hdb,Finsupp.tsub_apply,hdf,hmzero,zero_max,Nat.sub_self] at hv
      omega
    change p∣A*(c/g)*(d/b) at hpk
    rcases hp.dvd_mul.mp hpk with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact hpA h
      · exact hpc h
    · exact hpd h
  have hh : ‖charAPCoeff (m*n) m k‖ = ((m*n).totient : ℝ)⁻¹ := by
    unfold charAPCoeff
    rw [dif_pos (Nat.mul_pos hm hn)]
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    letI : NeZero (m*n) := ⟨(Nat.mul_pos hm hn).ne'⟩
    exact normalized_char_ap_exact hcop hsq k hkn
  rw [he] at hh
  rw [localCoeff_eq_charAPCoeff hm hQ]
  exact hh

noncomputable instance (m c Q : ℕ) : Decidable (normSupport m c Q) := Classical.propDecidable _

theorem actual_coeff_norm_exact {m c A Q : ℕ} (hm : 0<m) (hQ : 0<Q)
    (hA : A.Coprime Q) :
    ‖localCoeff m c A Q‖ =
      if normSupport m c Q then ((dMod m c Q).totient : ℝ)⁻¹ else 0 := by
  classical
  split_ifs with hs
  · exact actual_coeff_exact_good hm hQ hA hs
  · unfold normSupport at hs
    push_neg at hs
    obtain ⟨p,hp,hhigh⟩ := hs
    rw [localCoeff_eq_reducedCoeff hm hQ,
      reducedCoeff_zero_of_reduced_exponent hQ hm hp hA hhigh,norm_zero]

theorem normSupport_iff_finset (m c Q : ℕ) (hQ : 0<Q) :
    normSupport m c Q ↔ ∀ p ∈ (qMod c Q).primeFactors,
      (qMod c Q).factorization p ≤ max 1 (m.factorization p) := by
  constructor
  · intro h p hp
    exact h p (Nat.mem_primeFactors.mp hp).1
  · intro h p hp
    by_cases hpd : p∣qMod c Q
    · exact h p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(qMod_pos c hQ).ne'⟩)
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]

def normCoeffRat (m c Q : ℕ) : ℚ :=
  if ∀ p ∈ (qMod c Q).primeFactors,
      (qMod c Q).factorization p ≤ max 1 (m.factorization p)
  then (1 : ℚ) / (dMod m c Q).totient else 0

theorem actual_coeff_norm_rat {m c A Q : ℕ} (hm : 0<m) (hQ : 0<Q)
    (hA : A.Coprime Q) :
    ‖localCoeff m c A Q‖ = (normCoeffRat m c Q : ℝ) := by
  rw [actual_coeff_norm_exact hm hQ hA]
  unfold normCoeffRat
  by_cases hs : normSupport m c Q
  · rw [if_pos hs,if_pos ((normSupport_iff_finset m c Q hQ).mp hs)]
    simp [div_eq_mul_inv]
  · rw [if_neg hs,if_neg (fun h => hs ((normSupport_iff_finset m c Q hQ).mpr h))]
    simp

theorem reducedNumerators_card (Q : ℕ) : (reducedNumerators Q).card = Q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  unfold reducedNumerators
  ext a
  simp [Nat.coprime_comm]

#print axioms actual_coeff_norm_rat
#print axioms reducedNumerators_card
#print axioms actual_coeff_exact_good
#print axioms actual_coeff_norm_exact
end Kourovka.Analytic
