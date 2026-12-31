import G31.BlockCert

namespace G31.Cert.I10

open G31

private def sp0 : ScaleParams :=
  { xlNum := 14399999999999999999999998662948, xlDen := 96900,
    xhNum := 143999999999999999999999998662948, xhDen := 96900,
    logXLLo := 602633461981, logXLHi := 602633461989,
    xlNegSixthHi := 434504,
    c0Lo := 380386402154143952, c0Hi := 380386402162339130,
    sqrtC0Lo := 61675473419678, logC0Hi := 174541130490,
    xhThirdHi := 11411592064838756304 }

private def cuts0 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 86 652688670356 652688670382 5296791830189976594 5296791830189976595 25 125433534849
    (by unfold NOf NOfNat kEndpoints xScales sp0; norm_num)
    (by unfold NOf NOfNat kEndpoints xScales sp0; norm_num)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem env0_le : calcEnv
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 0) ≤ (419000408 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 419000408 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 8399999999999999999999999220053, xlDen := 15200,
    xhNum := 83999999999999999999999999220053, xhDen := 15200,
    logXLLo := 615767337884, logXLHi := 615767337893,
    xlNegSixthHi := 349082,
    c0Lo := 589328319756193674, c0Hi := 589328319768890368,
    sqrtC0Lo := 76767722367945, logC0Hi := 178919089124,
    xhThirdHi := 17679849593018036131 }

private def cuts1 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 88 579781899551 579781899571 8206259245090594992 8206259245090594993 25 563229398295
    (by unfold NOf NOfNat kEndpoints xScales sp1; norm_num)
    (by unfold NOf NOfNat kEndpoints xScales sp1; norm_num)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem env1_le : calcEnv
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 1) ≤ (415628627 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 415628627 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 8399999999999999999999999220053, xlDen := 20400,
    xhNum := 83999999999999999999999999220053, xhDen := 20400,
    logXLLo := 612824943154, logXLHi := 612824943162,
    xlNegSixthHi := 366628,
    c0Lo := 534271225511851234, c0Hi := 534271225523361760,
    sqrtC0Lo := 73093859216205, logC0Hi := 177938290881,
    xhThirdHi := 16028136765656725250 }

private def cuts2 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 88 285542426560 285542426566 7439602063509069772 7439602063509069773 25 465149573960
    (by unfold NOf NOfNat kEndpoints xScales sp2; norm_num)
    (by unfold NOf NOfNat kEndpoints xScales sp2; norm_num)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem env2_le : calcEnv
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 2) ≤ (416357994 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 416357994 (by decide)

theorem ratio_lt : intervalRatio ⟨10, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨10, by decide⟩ 419000408 415628627 416357994 95 689596765583 665385789192 94 107675220119 652635101932 598994465969
    env0_le env1_le env2_le
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)

end G31.Cert.I10
