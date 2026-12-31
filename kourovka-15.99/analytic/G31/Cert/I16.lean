import G31.BlockCert

namespace G31.Cert.I16

open G31

private def sp0 : ScaleParams :=
  { xlNum := 14399999999999999999999999999998662948, xlDen := 96900,
    xhNum := 28799999999999999999999999999998662948, xhDen := 96900,
    logXLLo := 740788567560, logXLHi := 740788567570,
    xlNegSixthHi := 43451,
    c0Lo := 38038640215414395296, c0Hi := 38038640216233912958,
    sqrtC0Lo := 616754734196782, logC0Hi := 220592832350,
    xhThirdHi := 667353952376754204885 }

private def cuts0 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 106 605255617123 605255617146 529679183018997659483 529679183018997659484 31 571720637487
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
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 0) ≤ (393832681 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 393832681 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 8399999999999999999999999999999220053, xlDen := 15200,
    xhNum := 16799999999999999999999999999999220053, xhDen := 15200,
    logXLLo := 753922443463, logXLHi := 753922443473,
    xlNegSixthHi := 34909,
    c0Lo := 58932831975619367409, c0Hi := 58932831976889036786,
    sqrtC0Lo := 767677223679453, logC0Hi := 224970790985,
    xhThirdHi := 1033923876378405172419 }

private def cuts1 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 108 532348846318 532348846335 820625924509059499222 820625924509059499223 32 316369320357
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
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 1) ≤ (392238079 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 392238079 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 8399999999999999999999999999999220053, xlDen := 20400,
    xhNum := 16799999999999999999999999999999220053, xhDen := 20400,
    logXLLo := 750980048733, logXLHi := 750980048743,
    xlNegSixthHi := 36663,
    c0Lo := 53427122551185123457, c0Hi := 53427122552336175920,
    sqrtC0Lo := 730938592162057, logC0Hi := 223989992741,
    xhThirdHi := 937331124265641205159 }

private def cuts2 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 108 238109373326 238109373331 743960206350906977220 743960206350906977221 32 218289496023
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
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨17, by decide⟩) * xScales 2) ≤ (392587491 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 392587491 (by decide)

theorem ratio_lt : intervalRatio ⟨16, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨16, by decide⟩ 393832681 392238079 392587491 113 419020161025 787446515648 111 530245796138 774695828388 721057897456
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

end G31.Cert.I16
