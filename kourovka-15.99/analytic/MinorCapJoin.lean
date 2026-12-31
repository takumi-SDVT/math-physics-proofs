import MinorNUniformity
import MinorCapCalculus

noncomputable section
namespace MinorEnvelope
open Real Set

def R1L (L : ℝ) : ℝ := L^(3.5:ℝ)
def baseC (L : ℝ) : ℝ := L/3+nC

lemma R1L_large {L : ℝ} (hL : 83≤L) : 300000≤R1L L := by
  have h : (83:ℝ)^3≤L^3 := pow_le_pow_left₀ (by norm_num) hL 3
  unfold R1L
  rw [←rpow_natCast] at h
  exact (by norm_num : (300000:ℝ)≤83^3).trans (by
    rw [←rpow_natCast] at *
    exact h.trans (rpow_le_rpow_of_exponent_le (by linarith : 1≤L) (by norm_num)))

lemma actual_cap_denominator {L : ℝ} (hL : 83≤L) :
    baseC L-log (R1L L) = nD L := by
  unfold baseC R1L nD
  rw [log_rpow (by linarith : 0<L)]
  ring

lemma actual_capCore_eq {L : ℝ} (hL : 83≤L) :
    capCore (baseC L) (R1L L) = 0.27125*log (1+nRatio L)+0.41515 := by
  unfold capCore nRatio
  rw [actual_cap_denominator hL,log_mul (by norm_num) (by unfold R1L; exact (rpow_pos_of_pos (by linarith : 0<L) _).ne')]
  unfold R1L nU
  rw [log_rpow (by linarith : 0<L)]

theorem actual_cap_along_L_antitone :
    AntitoneOn (fun L => capCore (baseC L) (R1L L)) (Ici 83) := by
  intro s hs t ht hst
  have hs' : 83≤s := hs
  have ht' : 83≤t := ht
  have hh := nRatio_antitone hs ht hst
  have hp : 0<nRatio t := by
    unfold nRatio
    exact div_pos (by linarith [nU_lower ht']) (by linarith [nD_lower ht'])
  have h := log_le_log (by linarith : 0<1+nRatio t) (by linarith : 1+nRatio t≤1+nRatio s)
  change capCore (baseC t) (R1L t) ≤ capCore (baseC s) (R1L s)
  rw [actual_capCore_eq ht',actual_capCore_eq hs']
  linarith

theorem actual_capMin_decay {L s t : ℝ} (hL : 83≤L) (hs : 300000≤s) (hst : s≤t) :
    capMinA (baseC L) (R1L L) t/√t ≤
    (capMinA (baseC L) (R1L L) s/√s)*(s/t)^(0.2:ℝ) := by
  apply capMinA_sqrt_decay (R1L_large hL) _ hs hst
  rw [actual_cap_denominator hL]
  exact nD_lower hL

/-- The actual logarithmic denominator before simplification,
with X=(.12/969)*N and v=.01, t=10 R1. -/
theorem actual_nD_log {N : ℝ} (hN : 0<N) (hL : 83≤log N) :
    log (9*(0.01*(0.12*N/969))^(1/3:ℝ)/(2.004*10*R1L (log N))) =
      nD (log N) := by
  have hX : 0<0.01*(0.12*N/969) := by positivity
  have hR : 0<R1L (log N) := rpow_pos_of_pos (by linarith) _
  rw [show 9*(0.01*(0.12*N/969))^(1/3:ℝ)/(2.004*10*R1L (log N)) =
    (9/20.04)*((0.01*0.12/969)*N)^(1/3:ℝ)/R1L (log N) by ring_nf]
  rw [log_div (by positivity) hR.ne',log_mul (by norm_num) (by positivity),
    log_rpow (by positivity),log_mul (by norm_num) hN.ne']
  unfold R1L nD nC
  rw [log_rpow (by linarith : 0<log N)]
  ring

#print axioms actual_cap_along_L_antitone
#print axioms actual_capMin_decay
#print axioms actual_nD_log
end MinorEnvelope
