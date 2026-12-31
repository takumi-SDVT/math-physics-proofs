import G31.BlockCert

namespace G31.Cert.I14

open G31

private def sp0 : ScaleParams :=
  { xlNum := 143999999999999999999999999998662948, xlDen := 96900,
    xhNum := 1439999999999999999999999999998662948, xhDen := 96900,
    logXLLo := 694736865701, logXLHi := 694736865710,
    xlNegSixthHi := 93611,
    c0Lo := 8195176604173065937, c0Hi := 8195176604349625666,
    sqrtC0Lo := 286272188732560, logC0Hi := 205242265063,
    xhThirdHi := 245855298129811898622 }

private def cuts0 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 100 158968514505 158968514507 114115920648387563031 114115920648387563032 29 422958269939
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
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 0) ≤ (400242705 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 400242705 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 83999999999999999999999999999220053, xlDen := 15200,
    xhNum := 839999999999999999999999999999220053, xhDen := 15200,
    logXLLo := 707870741604, logXLHi := 707870741613,
    xlNegSixthHi := 75208,
    c0Lo := 12696693759009459739, c0Hi := 12696693759283001715,
    sqrtC0Lo := 356324202924941, logC0Hi := 209620223698,
    xhThirdHi := 380900812777441382403 }

private def cuts1 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 102 86061743697 86061743699 176798495930180361304 176798495930180361305 30 167606952812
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
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 1) ≤ (398269079 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 398269079 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 83999999999999999999999999999220053, xlDen := 20400,
    xhNum := 839999999999999999999999999999220053, xhDen := 20400,
    logXLLo := 704928346874, logXLHi := 704928346883,
    xlNegSixthHi := 78988,
    c0Lo := 11510524621285798609, c0Hi := 11510524621533785346,
    sqrtC0Lo := 339271640743605, logC0Hi := 208639425454,
    xhThirdHi := 345315738645062861614 }

private def cuts2 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 101 484969451253 484969451267 160281367656567252490 160281367656567252491 30 69527128479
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
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 2) ≤ (398700183 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 398700183 (by decide)

theorem ratio_lt : intervalRatio ⟨14, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨14, by decide⟩ 400242705 398269079 398700183 109 195876609707 757489192912 107 307102244819 744738505652 691099999304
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

end G31.Cert.I14
