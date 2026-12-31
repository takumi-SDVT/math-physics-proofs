import Tool1Geometry
import Kourovka.Analytic.MinorTotient

noncomputable section
namespace Kourovka.Analytic
open A17 A18 Real

theorem tool1_reduce_half {X θ : ℝ} {q : ℕ} (hq : 0<q) (hqmax : q≤150000)
    (a : ℕ) (hX : 0<X) (happrox : |2*θ-(a:ℝ)/q|≤1.2e6/((q:ℝ)*X)) :
    ∃ d : ℕ, 0<d ∧ d≤300000 ∧ ∃ b : ℕ, b.Coprime d ∧ ∃ δ : ℝ,
      θ=(b:ℝ)/d+δ/X ∧ |δ|≤1.2e6/(d:ℝ) := by
  let z : ℚ := Rat.divInt (a:ℤ) (2*(q:ℤ))
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hzQ : 0≤z := by
    unfold z
    rw [Rat.divInt_eq_div]
    positivity
  have hnum : 0≤z.num := Rat.num_nonneg.mpr hzQ
  have hcast : (z.num.natAbs:ℝ)=(z.num:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℝ)) (Int.natAbs_of_nonneg hnum)
  have hz : (z:ℝ)=(a:ℝ)/(2*q) := by
    unfold z
    rw [Rat.cast_divInt]
    push_cast
    rfl
  have hb : (z.num.natAbs:ℝ)/z.den=(a:ℝ)/(2*q) := by
    rw [hcast,←Rat.cast_def]; exact hz
  have hdvd : z.den∣2*q := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact Rat.den_dvd _ _
  have hd2q := Nat.le_of_dvd (show 0<2*q by omega) hdvd
  let δ := X*(θ-(z.num.natAbs:ℝ)/z.den)
  refine ⟨z.den,z.den_pos,by omega,z.num.natAbs,z.reduced,δ,?_,?_⟩
  · unfold δ
    field_simp [hX.ne']
    <;> ring
  have hdisc : |θ-(z.num.natAbs:ℝ)/z.den|=|2*θ-(a:ℝ)/q|/2 := by
    rw [hb,show θ-(a:ℝ)/(2*q)=(2*θ-(a:ℝ)/q)/2 by field_simp [hqR.ne'] <;> ring,abs_div]
    norm_num
  have hdR : 0<(z.den:ℝ) := by exact_mod_cast z.den_pos
  have hdle : (z.den:ℝ)≤2*(q:ℝ) := by exact_mod_cast hd2q
  unfold δ
  rw [abs_mul,abs_of_pos hX,hdisc]
  calc
    _ ≤ X*(1.2e6/((q:ℝ)*X)/2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right happrox (by norm_num)) hX.le
    _ = 1.2e6/(2*(q:ℝ)) := by field_simp [hX.ne',hqR.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hdR hdle

theorem actual_s_tool1_minor (major : A17.R12Major)
    {N α X : ℝ} {c s q : ℕ} (hN : 0<N) (hX : 0.07*N≤(c:ℝ)*X)
    (hx : 4*Tool1Raw.Xmin≤X) (hc : 0<c) (hs : 0<s) (hq : 0<q)
    (hqmax : q≤150000) (ht : c*s∈MajorDenominators.shifts)
    (a b : ℕ) (hminor : OutsideMajor N α)
    (happrox : |2*((c:ℝ)*α+(b:ℝ)/s)-(a:ℝ)/q|≤1.2e6/((q:ℝ)*X)) :
    ‖A18.S 1 A18.s X ((c:ℝ)*α+(b:ℝ)/s)‖ < 0.032*L1*X := by
  have hcR : 0<(c:ℝ) := by exact_mod_cast hc
  have xp : 0<X := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hcR.le h]
  obtain ⟨d,dp,dm,k,hk,δ,hphase,hδ⟩ := tool1_reduce_half hq hqmax a xp happrox
  letI : NeZero d := ⟨dp.ne'⟩
  have hg := tool1_small_denom_excluded hN hX hc hs dp ht k b hminor hphase
  rw [hphase]
  exact actual_s_tool1_cap major dm k hk hx hδ
    (hg.imp (fun h=>minor_totient_ge32 h) id)

theorem actual_b_tool1_minor (major : A17.R12Major)
    {N α X : ℝ} {c s q : ℕ} (hN : 0<N) (hX : 0.07*N≤(c:ℝ)*X)
    (hx : Tool1Raw.Xmin≤X) (hc : 0<c) (hs : 0<s) (hq : 0<q)
    (hqmax : q≤150000) (ht : c*s∈MajorDenominators.shifts)
    (a b : ℕ) (hminor : OutsideMajor N α)
    (happrox : |2*((c:ℝ)*α+(b:ℝ)/s)-(a:ℝ)/q|≤1.2e6/((q:ℝ)*X)) :
    ‖A18.S 1 A17.b X ((c:ℝ)*α+(b:ℝ)/s)‖ < 0.032*L1*X := by
  have hcR : 0<(c:ℝ) := by exact_mod_cast hc
  have xp : 0<X := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hcR.le h]
  obtain ⟨d,dp,dm,k,hk,δ,hphase,hδ⟩ := tool1_reduce_half hq hqmax a xp happrox
  letI : NeZero d := ⟨dp.ne'⟩
  have hg := tool1_small_denom_excluded hN hX hc hs dp ht k b hminor hphase
  rw [hphase]
  exact actual_b_tool1_cap major dm k hk hx hδ
    (hg.imp (fun h=>minor_totient_ge32 h) id)

#print axioms tool1_reduce_half
#print axioms actual_s_tool1_minor
#print axioms actual_b_tool1_minor
end Kourovka.Analytic
