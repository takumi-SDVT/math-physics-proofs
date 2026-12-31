import R12Tool2UpstreamJoin
import UpstreamSieveProjection
import UpstreamTotientProjection
import TernaryGoldbach.Prelim.MertensProduct

-- Candidate adapter V2: the two purely local transfers now have exact
-- independent kernel-checked lemmas. Only reference to actual upstream
-- declarations and definitional equality remain to check jointly.
open Real Set MeasureTheory Kourovka.Analytic Kourovka.Analytic.Tool2
open TernaryGoldbach.MinorArcs
open TernaryGoldbach.Helfgott (majorArcs)

theorem r12_expTsum_eq (a : ℕ→ℂ) (α : ℝ) :
    A17Local.expTsum a α=TernaryGoldbach.expTsum a α := by
  unfold A17Local.expTsum TernaryGoldbach.expTsum
  simp_rw [r12_e_eq]

theorem r12_projected_subset {X Q : ℝ} (hX : 0<X) (hQ : 0<Q) :
    projectedArcs X Q⊆majorArcs 30 Q X := by
  intro α hα
  apply mem_majorArcs_iff.mpr
  simpa only [projectedQt,TernaryGoldbach.MinorArcs.qt,wrad] using
    projectedArcs_explicit hX hQ hα

theorem r12_sieve_local : SieveInput := by
  apply sieve_of_projected_subset (fun X Q=>majorArcs 30 Q X)
  · intro X Q hX hQ
    exact r12_projected_subset hX hQ
  · intro X Q a hprime hsum hQ hx hρ
    have hh := TernaryGoldbach.MinorArcs.r12Sieve (a:=a) (x:=X) (δ₀:=30) (Q₀:=Q)
      ⟨hprime,hsum⟩ hQ (by norm_num) (by norm_num at hx ⊢; exact hx)
      (by norm_num at hρ ⊢; exact hρ)
    simp_rw [←r12_expTsum_eq] at hh
    rw [show (2:ℝ)*30=60 by norm_num] at hh
    simpa [sieveQuot,TernaryGoldbach.MinorArcs.cE] using hh

theorem r12_totient_local : TotientInput := by
  letI : Fact TernaryGoldbach.PlattGRH := ⟨TernaryGoldbach.r12Platt⟩
  exact totient_of_rosser_schoenfeld
    (fun {_} hq {_} hr hqr=>TernaryGoldbach.Prelim.div_totient_lt hq hr hqr)
    TernaryGoldbach.Prelim.MertProd.exp_gamma_le

#print axioms r12_sieve_local
#print axioms r12_totient_local
