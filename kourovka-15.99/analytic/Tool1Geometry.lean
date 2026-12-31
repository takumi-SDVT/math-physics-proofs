import Tool1Cap
import Kourovka.Analytic.MajorDenominators

noncomputable section
namespace Kourovka.Analytic
open Real

lemma reduced_denom_dvd {Q t q : ℕ} (hQ : 0<Q) (hh : Q∣t*q) :
    Q/Q.gcd t ∣ q := by
  let g := Q.gcd t
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ hQ
  have hc : (Q/g).Coprime (t/g) := Nat.coprime_div_gcd_div_gcd gp
  have HQ : Q/g*g=Q := Nat.div_mul_cancel (Nat.gcd_dvd_left Q t)
  have HT : t/g*g=t := Nat.div_mul_cancel (Nat.gcd_dvd_right Q t)
  apply hc.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left gp
  rwa [mul_comm g (Q/g),HQ,←mul_assoc,mul_comm g (t/g),HT]

/-- The actual major denominator set; integer numerators account for periodicity. -/
def OutsideMajor (N α : ℝ) : Prop :=
  ∀ z:ℚ, z.den ∈ MajorDenominators.denoms → 30/N < |α-(z:ℝ)|

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem tool1_small_denom_excluded {N α X δ : ℝ} {c s q : ℕ}
    (hN : 0<N) (hX : 0.07*N≤(c:ℝ)*X) (hc : 0<c) (hs : 0<s) (hq : 0<q)
    (ht : c*s∈MajorDenominators.shifts)
    (a b : ℕ) (hminor : OutsideMajor N α)
    (hphase : (c:ℝ)*α+(b:ℝ)/s=(a:ℝ)/q+δ/X) :
    91≤q ∨ 2 < |δ| := by
  by_contra! hn
  have q90 : q≤90 := by omega
  have hcR : 0<(c:ℝ) := by exact_mod_cast hc
  have xp : 0<X := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hcR.le h]
  let z : ℚ := Rat.divInt ((a:ℤ)*s-(b:ℤ)*q) ((c:ℤ)*s*q)
  have hdvd : z.den ∣ c*s*q := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact Rat.den_dvd _ _
  have hred : z.den/z.den.gcd (c*s)∣q := reduced_denom_dvd z.den_pos hdvd
  have hzD : z.den∈MajorDenominators.denoms := MajorDenominators.mem_denoms.mpr
    ⟨z.den_pos,c*s,ht,(Nat.le_of_dvd hq hred).trans q90⟩
  have hsR : 0<(s:ℝ) := by exact_mod_cast hs
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hz : (z:ℝ)=((a:ℝ)/q-(b:ℝ)/s)/c := by
    unfold z
    rw [Rat.cast_divInt]
    push_cast
    field_simp [hcR.ne',hsR.ne',hqR.ne'] <;> ring
  have hdiff : α-(z:ℝ)=δ/(X*c) := by
    rw [hz]
    apply (eq_div_iff (mul_ne_zero xp.ne' hcR.ne')).mpr
    field_simp [hcR.ne',hsR.ne',hqR.ne'] at hphase ⊢
    linear_combination hphase
  have htpos : 0<X*c := mul_pos xp hcR
  have hden : 0.07*N≤X*c := by simpa [mul_comm] using hX
  have hclose : |α-(z:ℝ)|≤30/N := by
    rw [hdiff,abs_div,abs_of_pos htpos]
    apply (div_le_iff₀ htpos).mpr
    have h1 := mul_le_mul_of_nonneg_left hden (show 0≤30/N by positivity)
    have h2 : (30/N)*(0.07*N)=2.1 := by field_simp <;> norm_num
    linarith [hn.2]
  exact (not_lt_of_ge hclose) (hminor z hzD)

#print axioms reduced_denom_dvd
#print axioms tool1_small_denom_excluded
end Kourovka.Analytic
