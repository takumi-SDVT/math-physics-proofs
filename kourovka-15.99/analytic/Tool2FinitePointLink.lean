import Tool2Pointwise
import G31.Spec

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real
set_option maxHeartbeats 600000

/-- Exact G31 clamp is inactive at actual x and admissible small denominator t. -/
lemma finite_point_den_eq {x t : ℝ} (hx : 0<x) (ht : 0<t)
    (htmax : t≤x^(1/3:ℝ)/3) :
    max G31.DFLOOR (G31.CLOG+log x/3-log t)=log (9*x^(1/3:ℝ)/(2.004*t)) := by
  have hxp : 0<x^(1/3:ℝ) := rpow_pos_of_pos hx _
  have hden : 0<2.004*t := by positivity
  have hlog : log (9*x^(1/3:ℝ)/(2.004*t))=G31.CLOG+log x/3-log t := by
    rw [log_div (by positivity) hden.ne',log_mul (by norm_num) hxp.ne',
      log_mul (by norm_num) ht.ne',log_rpow hx]
    unfold G31.CLOG
    rw [log_div (by norm_num) (by norm_num)]
    norm_num
    ring
  have hfloor : G31.DFLOOR≤log (9*x^(1/3:ℝ)/(2.004*t)) := by
    unfold G31.DFLOOR
    apply log_le_log (by norm_num)
    apply (le_div_iff₀ hden).mpr
    linarith
  rw [←hlog,max_eq_right hfloor]

lemma finite_point_eq {x t : ℝ} (hx : 0<x) (ht : 0<t)
    (htmax : t≤x^(1/3:ℝ)/3) :
    pointLow x t (G31.z t)=G31.pointBound (log x) t+G31.smallQ x := by
  unfold pointLow R Lz G31.pointBound G31.smallQ
  dsimp only
  rw [finite_point_den_eq hx ht htmax,log_mul (by norm_num : (4:ℝ)≠0) ht.ne']
  unfold G31.LO4
  norm_num

#print axioms finite_point_den_eq
#print axioms finite_point_eq
end Kourovka.Analytic.Tool2
