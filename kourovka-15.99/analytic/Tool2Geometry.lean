import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real

def x0 : ℝ := 2.16e20
def Q (x : ℝ) : ℝ := (3/4)*x^(2/3:ℝ)
def t (θ x : ℝ) (r : ℚ) : ℝ := max (2*(r.den:ℝ)) (x*r.den*|2*θ-r|/4)
def close (θ x : ℝ) (r : ℚ) : Prop := (r.den:ℝ)≤Q x ∧ |2*θ-r|≤1/((r.den:ℝ)*Q x)
def nearSmall (θ : ℝ) (r : ℚ) : Prop := r.den≤150000 ∧ |2*θ-r|≤1/((r.den:ℝ)*Q x0)
def outsideTool1 (θ X : ℝ) : Prop :=
  ∀ r : ℚ,r.den≤150000 → 1.2e6/((r.den:ℝ)*X) < |2*θ-r|
def C (θ X : ℝ) (r : ℚ) : ℝ := X*r.den*|2*θ-r|/4
def C0 (X : ℝ) : ℝ := X/(4*Q (10*X))

lemma Q_mono {x y : ℝ} (hx : 0≤x) (hxy : x≤y) : Q x≤Q y := by
  unfold Q
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx hxy (by norm_num)) (by norm_num)

lemma Q_x0_lower : (300000:ℝ)<Q x0 := by
  have h₁ : (0:ℝ)≤6e6 := by norm_num
  have he : x0=(6e6:ℝ)^3 := by norm_num [x0]
  rw [Q,he,←Real.rpow_natCast,←Real.rpow_mul h₁]
  norm_num

lemma Q_lower {x : ℝ} (hx : x0≤x) : 300000<Q x :=
  Q_x0_lower.trans_le (Q_mono (by norm_num [x0]) hx)

lemma rational_gap {r s : ℚ} (hne : r≠s) :
    1/((r.den:ℝ)*s.den)≤|(r:ℝ)-s| := by
  have hr : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hs : (0:ℝ)<s.den := by exact_mod_cast s.den_pos
  let z : ℤ := r.num*s.den-s.num*r.den
  have hz : z≠0 := by
    intro he
    have ha : (r.num:ℤ)*s.den=(s.num:ℤ)*r.den := sub_eq_zero.mp he
    apply hne
    rw [←Rat.num_divInt_den r,←Rat.num_divInt_den s]
    exact (Rat.divInt_eq_divInt_iff (by exact_mod_cast r.den_ne_zero) (by exact_mod_cast s.den_ne_zero)).mpr ha
  have h : (r:ℝ)-s=(z:ℝ)/(r.den*s.den) := by
    rw [Rat.cast_def r,Rat.cast_def s]
    unfold z
    push_cast
    field_simp [hr.ne',hs.ne'] <;> ring
  rw [h,abs_div,abs_of_pos (mul_pos hr hs)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.one_le_abs hz

theorem nearSmall_unique {θ : ℝ} {r s : ℚ} (hr : nearSmall θ r) (hs : nearSmall θ s) : r=s := by
  by_contra hne
  have hgap := rational_gap hne
  have hrp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hsp : (0:ℝ)<s.den := by exact_mod_cast s.den_pos
  have hQ := Q_x0_lower
  have hQr : 0<Q x0 := by linarith
  have hg : (|(r:ℝ)-s|)≤|2*θ-r|+|2*θ-s| := by
    rw [show (r:ℝ)-s=-(2*θ-r)+(2*θ-s) by ring]
    simpa only [abs_neg] using abs_add_le (-(2*θ-r:ℝ)) (2*θ-s)
  have hb := hgap.trans (hg.trans (add_le_add hr.2 hs.2))
  have he : (1/((r.den:ℝ)*s.den))*((r.den:ℝ)*s.den*Q x0)=Q x0 := by field_simp [hrp.ne',hsp.ne']
  have he' : (1/((r.den:ℝ)*Q x0)+1/((s.den:ℝ)*Q x0))*((r.den:ℝ)*s.den*Q x0)=(r.den:ℝ)+s.den := by
    field_simp [hrp.ne',hsp.ne',hQr.ne'] <;> ring
  have hfinal := mul_le_mul_of_nonneg_right hb (show 0≤(r.den:ℝ)*s.den*Q x0 by positivity)
  rw [he,he'] at hfinal
  have h1 : (r.den:ℝ)≤150000 := by exact_mod_cast hr.1
  have h2 : (s.den:ℝ)≤150000 := by exact_mod_cast hs.1
  linarith

theorem exists_close (θ : ℝ) {x : ℝ} (hx : x0≤x) : ∃ r : ℚ, close θ x r := by
  have hQ : 1≤Q x := by linarith [Q_lower hx]
  set n := ⌊Q x⌋₊
  have hn : 0<n := Nat.floor_pos.2 hQ
  obtain ⟨r,hr,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le (2*θ) hn
  refine ⟨r,?_,hr.trans ?_⟩
  · exact (by exact_mod_cast hd : (r.den:ℝ)≤n).trans (Nat.floor_le (by linarith))
  · apply one_div_le_one_div_of_le (by positivity)
    rw [mul_comm (r.den:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (Q x)).le (by exact_mod_cast r.den_pos.le)

lemma close_small_near {θ x : ℝ} {r : ℚ} (hx : x0≤x) (hr : close θ x r) (hsmall : r.den≤150000) :
    nearSmall θ r := by
  refine ⟨hsmall,hr.2.trans ?_⟩
  have hQ0 : 0<Q x0 := by linarith [Q_x0_lower]
  have hp : 0<(r.den:ℝ) := by exact_mod_cast r.den_pos
  apply one_div_le_one_div_of_le (mul_pos hp hQ0)
  exact mul_le_mul_of_nonneg_left (Q_mono (by norm_num [x0]) hx) (by positivity)

lemma outside_C {θ X : ℝ} (hX : 0<X) (hout : outsideTool1 θ X) {r : ℚ} (hr : r.den≤150000) :
    300000<C θ X r := by
  have h := hout r hr
  have hp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hh := (div_lt_iff₀ (mul_pos hp hX)).mp h
  unfold C
  nlinarith only [hh]

lemma C0_candidate_close {θ X v : ℝ} (hX : 0<X) (hv : 0<v) (hv10 : v≤10)
    (hx : x0≤X*v) {r : ℚ} (hr : nearSmall θ r) (hc : C θ X r≤C0 X) : close θ (X*v) r := by
  have hQ := Q_lower hx
  have hq : (r.den:ℝ)≤150000 := by exact_mod_cast hr.1
  refine ⟨by linarith,?_⟩
  have hp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hm : Q (X*v)≤Q (10*X) := Q_mono (by positivity) (by nlinarith)
  have hQpos : 0<Q (X*v) := by linarith
  have hQ10 : 0<Q (10*X) := hQpos.trans_le hm
  unfold C C0 at hc
  have hc' := (le_div_iff₀ (show 0<4*Q (10*X) by positivity)).mp hc
  have he : |2*θ-r| * (r.den:ℝ)*Q (10*X)≤1 := by
    apply le_of_mul_le_mul_left _ hX
    nlinarith only [hc']
  have hh : |2*θ-r| * ((r.den:ℝ)*Q (10*X))≤1 := by linarith
  apply (le_div_iff₀ (mul_pos hp hQpos)).mpr
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hp.le) (abs_nonneg _)).trans hh

lemma t_lower_C {θ X v : ℝ} (hv : 0≤v) (r : ℚ) :
    v*C θ X r≤t θ (X*v) r := by
  unfold C t
  exact (show v*(X*r.den*|2*θ-r|/4)=X*v*r.den*|2*θ-r|/4 by ring).le.trans (le_max_right _ _)

theorem finite_choice_none {θ X v : ℝ} (hx : x0≤X*v)
    (hn : ¬∃ r : ℚ,nearSmall θ r) :
    ∃ r : ℚ,close θ (X*v) r ∧ 300000≤t θ (X*v) r := by
  obtain ⟨r,hr⟩ := exists_close θ hx
  have hd : 150000<r.den := by
    by_contra! hh
    exact hn ⟨r,close_small_near hx hr hh⟩
  have hd' : (150000:ℝ)<r.den := by exact_mod_cast hd
  exact ⟨r,hr,(show 300000≤2*(r.den:ℝ) by linarith).trans (le_max_left _ _)⟩

theorem finite_choice_low {θ X v : ℝ} (hX : 0<X) (hv : 0<v) (hv10 : v≤10)
    (hx : x0≤X*v) (hout : outsideTool1 θ X) {r : ℚ}
    (hr : nearSmall θ r) (hc : C θ X r≤C0 X) :
    ∃ s : ℚ,close θ (X*v) s ∧ 300000*v≤t θ (X*v) s := by
  refine ⟨r,C0_candidate_close hX hv hv10 hx hr hc,?_⟩
  rw [mul_comm (300000:ℝ)]
  exact (mul_le_mul_of_nonneg_left (outside_C hX hout hr.1).le hv.le).trans (t_lower_C hv.le r)

theorem finite_choice_high {θ X v : ℝ} (hv : 0<v) (hx : x0≤X*v)
    {r : ℚ} (hr : nearSmall θ r) (hc : C0 X<C θ X r) :
    ∃ s : ℚ,close θ (X*v) s ∧ min 300000 (C0 X*v)≤t θ (X*v) s := by
  obtain ⟨s,hs⟩:=exists_close θ hx
  refine ⟨s,hs,?_⟩
  by_cases hsmall : s.den≤150000
  · have he := nearSmall_unique hr (close_small_near hx hs hsmall)
    subst s
    exact (min_le_right _ _).trans ((show C0 X*v≤v*C θ X r by
      nlinarith [mul_le_mul_of_nonneg_left hc.le hv.le]).trans (t_lower_C hv.le r))
  · have hh : (150000:ℝ)<s.den := by exact_mod_cast lt_of_not_ge hsmall
    exact (min_le_left _ _).trans ((show 300000≤2*(s.den:ℝ) by linarith).trans (le_max_left _ _))

#print axioms nearSmall_unique
#print axioms finite_choice_none
#print axioms finite_choice_low
#print axioms finite_choice_high
end Kourovka.Analytic.Tool2
