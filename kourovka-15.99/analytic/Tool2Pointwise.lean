import Tool2ApproxExact
import Tool2MellinSum
import Mathlib.Data.Nat.Totient

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real

/-- Transcribed exactly from TG MinorArcs.PointwiseBound. -/
def R (x t : ℝ) : ℝ :=
  0.27125 * Real.log (1 + Real.log (4*t) /
    (2*Real.log (9*x^(1/3:ℝ)/(2.004*t)))) + 0.41415

def L (t : ℝ) (q : ℕ) : ℝ :=
  q / Nat.totient q * (13 / 4 * Real.log t + 7.82) + 13.66 * Real.log t + 37.55

/-- Upstream theorem's precise type with the actual local eta2 expression.
No upstream theorem is assumed silently: the argument is explicit. -/
def PointwiseInput : Prop :=
  ∀ {α x δ : ℝ} {a : ℤ} {q : ℕ}, 2.16e20 ≤ x →
    Approx2 α x δ a q (3 / 4 * x ^ (2 / 3 : ℝ)) →
    let δ₀ := max 2 (|δ| / 4)
    ((q : ℝ) ≤ x ^ (1 / 3 : ℝ) / 6 →
      ‖A18.S 1 eta2Local x α‖ ≤
        (R x (δ₀ * q) * Real.log (δ₀ * q) + 0.8764) / √(δ₀ * Nat.totient q) * x +
          2.526 * x / √(δ₀ * q) + 2 * x / (δ₀ * q) * L (δ₀ * q) q + 3.8 * x ^ (5 / 6 : ℝ)) ∧
    (x ^ (1 / 3 : ℝ) / 6 < q →
      ‖A18.S 1 eta2Local x α‖ ≤
        0.276 * x ^ (5 / 6 : ℝ) * Real.log x ^ (3 / 2 : ℝ) + 1234 * x ^ (2 / 3 : ℝ) * Real.log x)

def zRat (q : ℕ) : ℝ := q/(q.totient:ℝ)
def Lz (t z : ℝ) : ℝ := z*(3.25*log t+7.82)+13.66*log t+37.55
def pointLow (x t z : ℝ) : ℝ :=
  ((R x t*log t+0.8764)*√z+2.526)/√t+2*Lz t z/t+3.8*x^(-(1/6):ℝ)
def pointHigh (x : ℝ) : ℝ :=
  0.276*x^(-(1/6):ℝ)*log x^(3/2:ℝ)+1234*x^(-(1/3):ℝ)*log x

lemma pow_div_x {x : ℝ} (hx : 0<x) (a : ℝ) : x^a/x=x^(a-1) := by
  calc
    x^a/x = x^a/x^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_sub hx a 1).symm

lemma L_exact (t : ℝ) (q : ℕ) : L t q=Lz t (zRat q) := by
  unfold L Lz zRat
  norm_num

theorem actual_pointwise_low (hp : PointwiseInput) {θ x : ℝ} (hx : x0≤x)
    {r : ℚ} (hr : close θ x r) (hq : (r.den:ℝ)≤x^(1/3:ℝ)/6) :
    ‖A18.S 1 eta2Local x θ‖/x≤pointLow x (t θ x r) (zRat r.den) := by
  have xp : 0<x := lt_of_lt_of_le (by norm_num [x0]) hx
  have hqp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hφ : 0<(r.den.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr r.den_pos
  let d := max 2 (|delta θ x r|/4)
  have dp : 0<d := (by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)
  have ht : t θ x r=d*r.den := t_eq_delta xp r
  have htpos : 0<t θ x r := ht.symm ▸ mul_pos dp hqp
  have hh := (hp (α:=θ) (x:=x) (δ:=delta θ x r) (a:=r.num) (q:=r.den) hx (close_approx2 xp hr)).1 hq
  change ‖A18.S 1 eta2Local x θ‖≤(R x (d*r.den)*log (d*r.den)+0.8764)/√(d*r.den.totient)*x+
    2.526*x/√(d*r.den)+2*x/(d*r.den)*L (d*r.den) r.den+3.8*x^(5/6:ℝ) at hh
  rw [←ht,L_exact] at hh
  have hroot : √(zRat r.den)/√(t θ x r)=1/√(d*r.den.totient) := by
    rw [ht,zRat,sqrt_div hqp.le,sqrt_mul dp.le,sqrt_mul dp.le]
    field_simp [ne_of_gt (sqrt_pos_of_pos hφ),ne_of_gt (sqrt_pos_of_pos hqp),
      ne_of_gt (sqrt_pos_of_pos dp)]
  apply (div_le_iff₀ xp).mpr
  refine hh.trans_eq ?_
  unfold pointLow
  have hmain : (R x (t θ x r)*log (t θ x r)+0.8764)/√(d*r.den.totient) =
      ((R x (t θ x r)*log (t θ x r)+0.8764)*√(zRat r.den))/√(t θ x r) := by
    rw [mul_div_assoc,hroot,mul_one_div]
  rw [hmain]
  have hpow := pow_div_x xp (5/6:ℝ)
  norm_num at hpow
  have hpow' := (div_eq_iff xp.ne').mp hpow
  rw [hpow']
  ring

theorem actual_pointwise_high (hp : PointwiseInput) {θ x : ℝ} (hx : x0≤x)
    {r : ℚ} (hr : close θ x r) (hq : x^(1/3:ℝ)/6<(r.den:ℝ)) :
    ‖A18.S 1 eta2Local x θ‖/x≤pointHigh x := by
  have xp : 0<x := lt_of_lt_of_le (by norm_num [x0]) hx
  have hh := (hp (α:=θ) (x:=x) (δ:=delta θ x r) (a:=r.num) (q:=r.den) hx (close_approx2 xp hr)).2 hq
  apply (div_le_iff₀ xp).mpr
  refine hh.trans_eq ?_
  have h1 := pow_div_x xp (5/6:ℝ)
  have h2 := pow_div_x xp (2/3:ℝ)
  norm_num at h1 h2
  have h1' := (div_eq_iff xp.ne').mp h1
  have h2' := (div_eq_iff xp.ne').mp h2
  unfold pointHigh
  rw [h1',h2']
  ring

#print axioms actual_pointwise_low
#print axioms actual_pointwise_high
end Kourovka.Analytic.Tool2
