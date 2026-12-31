import G31.Cert.I00
import G31.Cert.I01
import G31.Cert.I02
import G31.Cert.I03
import G31.Cert.I04
import G31.Cert.I05
import G31.Cert.I06
import G31.Cert.I07
import G31.Cert.I08
import G31.Cert.I09
import G31.Cert.I10
import G31.Cert.I11
import G31.Cert.I12
import G31.Cert.I13
import G31.Cert.I14
import G31.Cert.I15
import G31.Cert.I16
import G31.Cert.I17

/-!
# G31 Finite-Minor-Envelope Master Theorem

Combines all 18 independently kernel-checked interval certificates
`G31.Cert.I00` .. `G31.Cert.I17` to establish the strict numerical envelope bound
`intervalRatio idx < 962411 / 1000000` for every `idx : Fin 18`.
-/

namespace G31

/-- Main G31 numerical certificate theorem: all 18 consecutive `k`-intervals
have exact real scalar envelope ratio strictly below `0.962411`. -/
theorem g31_finite_minor_envelope :
    ∀ idx : Fin 18, intervalRatio idx < 962411 / 1000000 := by
  intro idx
  fin_cases idx
  · exact G31.Cert.I00.ratio_lt
  · exact G31.Cert.I01.ratio_lt
  · exact G31.Cert.I02.ratio_lt
  · exact G31.Cert.I03.ratio_lt
  · exact G31.Cert.I04.ratio_lt
  · exact G31.Cert.I05.ratio_lt
  · exact G31.Cert.I06.ratio_lt
  · exact G31.Cert.I07.ratio_lt
  · exact G31.Cert.I08.ratio_lt
  · exact G31.Cert.I09.ratio_lt
  · exact G31.Cert.I10.ratio_lt
  · exact G31.Cert.I11.ratio_lt
  · exact G31.Cert.I12.ratio_lt
  · exact G31.Cert.I13.ratio_lt
  · exact G31.Cert.I14.ratio_lt
  · exact G31.Cert.I15.ratio_lt
  · exact G31.Cert.I16.ratio_lt
  · exact G31.Cert.I17.ratio_lt

/-- Corollary: all 18 intervals also satisfy `< 0.963` (giving `0.963 + 0.012 < 1`). -/
theorem g31_finite_minor_envelope_0963 :
    ∀ idx : Fin 18, intervalRatio idx < 963 / 1000 := fun idx =>
  lt_trans (g31_finite_minor_envelope idx) (by norm_num)

end G31
