import G31.BlockCert

namespace G31.Cert.I12

open G31

private def sp0 : ScaleParams :=
  { xlNum := 1439999999999999999999999998662948, xlDen := 96900,
    xhNum := 14399999999999999999999999998662948, xhDen := 96900,
    logXLLo := 648685163841, logXLHi := 648685163849,
    xlNegSixthHi := 201679,
    c0Lo := 1765597276696814474, c0Hi := 1765597276734853116,
    sqrtC0Lo := 132875779459494, logC0Hi := 189891697777,
    xhThirdHi := 52967918301899765949 }

private def cuts0 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 93 405828592432 405828592443 24585529812981189862 24585529812981189863 27 274195902394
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
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 0) ≤ (408344607 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 408344607 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 839999999999999999999999999220053, xlDen := 15200,
    xhNum := 8399999999999999999999999999220053, xhDen := 15200,
    logXLLo := 661819039744, logXLHi := 661819039753,
    xlNegSixthHi := 162030,
    c0Lo := 2735419748312129795, c0Hi := 2735419748371062628,
    sqrtC0Lo := 165391044144238, logC0Hi := 194269656411,
    xhThirdHi := 82062592450905949923 }

private def cuts1 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 95 332921821626 332921821633 38090081277744138240 38090081277744138241 28 18844585269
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
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 1) ≤ (405820392 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 405820392 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 839999999999999999999999999220053, xlDen := 20400,
    xhNum := 8399999999999999999999999999220053, xhDen := 20400,
    logXLLo := 658876645014, logXLHi := 658876645023,
    xlNegSixthHi := 170174,
    c0Lo := 2479867354456423529, c0Hi := 2479867354509850652,
    sqrtC0Lo := 157475945923700, logC0Hi := 193288858168,
    xhThirdHi := 74396020635090697723 }

private def cuts2 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 95 38682348631 38682348632 34531573864506286161 34531573864506286162 27 613911941507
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
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 2) ≤ (406369456 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 406369456 (by decide)

theorem ratio_lt : intervalRatio ⟨12, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨12, by decide⟩ 408344607 405820392 406369456 102 442736687643 711437491052 100 553962322756 698686803792 645047308657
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

end G31.Cert.I12
