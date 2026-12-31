import MinorEnvelopeCalculus

noncomputable section
namespace MinorEnvelope
open Real Set

lemma decay_of_antitone {f : ℝ→ℝ} {a b : ℝ} (hab : 0≤b-a)
    (h : AntitoneOn (fun t => f t/t^a) (Ici 300)) {s t : ℝ}
    (hs : 300≤s) (hst : s≤t) :
    f t/t^b ≤ (f s/s^b)*(s/t)^(b-a) := by
  have hp : 0<s := by linarith
  have ht : 0<t := hp.trans_le hst
  have hta : 0<t^a := rpow_pos_of_pos ht _
  have hsa : 0<s^a := rpow_pos_of_pos hp _
  have htd : 0<t^(b-a) := rpow_pos_of_pos ht _
  have hsd : 0<s^(b-a) := rpow_pos_of_pos hp _
  have hanti := h (show s∈Ici 300 from hs) (show t∈Ici 300 from hs.trans hst) hst
  have h1 : t^b=t^a*t^(b-a) := by rw [← rpow_add ht]; congr 1; ring
  have h2 : s^b=s^a*s^(b-a) := by rw [← rpow_add hp]; congr 1; ring
  rw [h1,h2,div_rpow hp.le ht.le,← div_div]
  calc
    _ ≤ (f s/s^a)/t^(b-a) := div_le_div_of_nonneg_right hanti htd.le
    _ = _ := by field_simp

theorem uncapped_A_sqrt_decay {s t : ℝ} (hs : 300≤s) (hst : s≤t) :
    A t/√t ≤ (A s/√s)*(s/t)^(0.2:ℝ) := by
  have h := decay_of_antitone (f:=A) (a:=0.3) (b:=0.5) (by norm_num)
    minorEnvelopeCalculus.2.2.2.2.2.1 hs hst
  simpa only [← sqrt_eq_rpow, show (1/2:ℝ)-0.3=0.2 by norm_num, show (0.5:ℝ)=1/2 by norm_num] using h

theorem uncapped_B_linear_decay {s t : ℝ} (hs : 300≤s) (hst : s≤t) :
    B t/t ≤ (B s/s)*(s/t)^(0.2:ℝ) := by
  have h := decay_of_antitone (f:=B) (a:=0.8) (b:=1) (by norm_num)
    minorEnvelopeCalculus.2.2.2.2.2.2 hs hst
  simpa only [rpow_one, show (1:ℝ)-0.8=0.2 by norm_num] using h

#print axioms uncapped_A_sqrt_decay
#print axioms uncapped_B_linear_decay
end MinorEnvelope
