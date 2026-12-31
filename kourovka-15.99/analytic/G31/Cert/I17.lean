import G31.BlockCert

namespace G31.Cert.I17

open G31

private def sp0 : ScaleParams :=
  { xlNum := 28799999999999999999999999999998662948, xlDen := 96900,
    xhNum := 43199999999999999999999999999998662948, xhDen := 96900,
    logXLLo := 747720039366, logXLHi := 747720039375,
    xlNegSixthHi := 38710,
    c0Lo := 47925683516778249245, c0Hi := 47925683517810776797,
    sqrtC0Lo := 692283782251023, logC0Hi := 222903322952,
    xhThirdHi := 763929574109928497023 }

private def cuts0 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨18, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 107 605255617123 605255617146 667353952376754204884 667353952376754204885 32 109622517104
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
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨18, by decide⟩) * xScales 0) ≤ (392979814 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 392979814 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 16799999999999999999999999999999220053, xlDen := 15200,
    xhNum := 25199999999999999999999999999999220053, xhDen := 15200,
    logXLLo := 760853915269, logXLHi := 760853915279,
    xlNegSixthHi := 31100,
    c0Lo := 74250715536000505669, c0Hi := 74250715537600188843,
    sqrtC0Lo := 861688548931692, logC0Hi := 227281281586,
    xhThirdHi := 1183547387006310811803 }

private def cuts1 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨18, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 109 532348846318 532348846335 1033923876378405172418 1033923876378405172419 32 547418380550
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
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨18, by decide⟩) * xScales 1) ≤ (391432005 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 391432005 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 16799999999999999999999999999999220053, xlDen := 20400,
    xhNum := 25199999999999999999999999999999220053, xhDen := 20400,
    logXLLo := 757911520539, logXLHi := 757911520549,
    xlNegSixthHi := 32663,
    c0Lo := 67313956337551215181, c0Hi := 67313956339001450408,
    sqrtC0Lo := 820450829346592, logC0Hi := 226300483343,
    xhThirdHi := 1072976287935406460552 }

private def cuts2 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨18, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 109 238109373326 238109373331 937331124265641205158 937331124265641205159 32 449338556214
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
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨18, by decide⟩) * xScales 2) ≤ (391771303 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 391771303 (by decide)

theorem ratio_lt : intervalRatio ⟨17, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨17, by decide⟩ 392979814 391432005 391771303 114 131338088569 791501166729 112 242563723680 778750479469 725112622765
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

end G31.Cert.I17
