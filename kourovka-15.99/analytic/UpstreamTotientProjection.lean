import InfinitePointwise

noncomputable section
namespace Kourovka.Analytic.Tool2
open Real

/-- Transfer the sharper Rosser–Schoenfeld constant from the pinned
upstream theorem to the exact analytic envelope, with all signs checked. -/
theorem totient_of_rosser_schoenfeld
    (hRS : ∀ {q : ℕ}, 1 ≤ q → ∀ {r : ℝ}, 3 ≤ r → (q:ℝ)≤r →
      (q:ℝ)/Nat.totient q < exp eulerMascheroniConstant*log (log r)+2.50637/log (log r))
    (hGamma : exp eulerMascheroniConstant≤1.7811) : TotientInput := by
  intro q t hq ht hqt
  have h := hRS (q:=q) hq (r:=t/2) (by linarith) (by linarith)
  have hlog : 0<log (log (t/2)) := log_pos (by
    apply (lt_log_iff_exp_lt (by linarith : 0<t/2)).2
    linarith [exp_one_lt_d9])
  have hγ : exp eulerMascheroniConstant≤1.782 := hGamma.trans (by norm_num)
  unfold zRat MinorEnvelope.Z
  exact h.le.trans (add_le_add (mul_le_mul_of_nonneg_right hγ hlog.le)
    (div_le_div_of_nonneg_right (by norm_num) hlog.le))

#print axioms totient_of_rosser_schoenfeld
end Kourovka.Analytic.Tool2
