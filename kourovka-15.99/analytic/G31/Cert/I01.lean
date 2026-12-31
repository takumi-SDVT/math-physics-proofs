import G31.BlockCert

namespace G31.Cert.I01

open G31

private def sp0 : ScaleParams :=
  { xlNum := 359999999999999999998662948, xlDen := 96900,
    xhNum := 431999999999999999998662948, xhDen := 96900,
    logXLLo := 496667114651, logXLHi := 496667114658,
    xlNegSixthHi := 2540994,
    c0Lo := 11122565872736896, c0Hi := 11122565872976526,
    sqrtC0Lo := 10546357604754, logC0Hi := 139219014713,
    xhThirdHi := 164583637520371275 }

private def cuts0 : List ℕ := [0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 27, 52, 77, 102, 127, 152, 177, 202, 227, 252, 277, 302, 327, 352, 377, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨1, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 71 453261645666 453261645679 154879132670964827 154879132670964828 20 58957859950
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
    (NOf (kEndpoints ⟨1, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 0) ≤ (462508756 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 462508756 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 209999999999999999999220053, xlDen := 15200,
    xhNum := 251999999999999999999220053, xhDen := 15200,
    logXLLo := 509800990554, logXLHi := 509800990561,
    xlNegSixthHi := 2041444,
    c0Lo := 17232064605982941, c0Hi := 17232064606354195,
    sqrtC0Lo := 13127095873034, logC0Hi := 143596973347,
    xhThirdHi := 254987554786298716 }

private def cuts1 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 43, 68, 93, 118, 143, 168, 193, 218, 243, 268, 293, 318, 343, 368, 393, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨1, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 73 380354874859 380354874869 239952475970182232 239952475970182233 20 496753723394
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
    (NOf (kEndpoints ⟨1, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 1) ≤ (452434989 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 452434989 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 209999999999999999999220053, xlDen := 20400,
    xhNum := 251999999999999999999220053, xhDen := 20400,
    logXLLo := 506858595824, logXLHi := 506858595831,
    xlNegSixthHi := 2144052,
    c0Lo := 15622185404133793, c0Hi := 15622185404470364,
    sqrtC0Lo := 12498874110948, logC0Hi := 142616175104,
    xhThirdHi := 231165733630967864 }

private def cuts2 : List ℕ := [0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 20, 45, 70, 95, 120, 145, 170, 195, 220, 245, 270, 295, 320, 345, 370, 395, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨1, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 73 86115401866 86115401867 217535283989455613 217535283989455614 20 398673899059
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
    (NOf (kEndpoints ⟨1, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 2) ≤ (454340178 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 454340178 (by decide)

theorem ratio_lt : intervalRatio ⟨1, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨1, by decide⟩ 462508756 452434989 454340178 77 449347746358 538216806498 75 560573381471 525466119238 471821176348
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

end G31.Cert.I01
