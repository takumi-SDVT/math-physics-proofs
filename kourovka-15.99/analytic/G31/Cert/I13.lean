import G31.BlockCert

namespace G31.Cert.I13

open G31

private def sp0 : ScaleParams :=
  { xlNum := 14399999999999999999999999998662948, xlDen := 96900,
    xhNum := 143999999999999999999999999998662948, xhDen := 96900,
    logXLLo := 671711014771, logXLHi := 671711014780,
    xlNegSixthHi := 137403,
    c0Lo := 3803864021541439529, c0Hi := 3803864021623391296,
    sqrtC0Lo := 195034971775357, logC0Hi := 197566981420,
    xhThirdHi := 114115920648387563032 }

private def cuts0 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 96 628972143740 628972143764 52967918301899765948 52967918301899765949 28 348577086166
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
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 0) ≤ (404039384 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 404039384 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 8399999999999999999999999999220053, xlDen := 15200,
    xhNum := 83999999999999999999999999999220053, xhDen := 15200,
    logXLLo := 684844890674, logXLHi := 684844890683,
    xlNegSixthHi := 110390,
    c0Lo := 5893283197561936740, c0Hi := 5893283197688903679,
    sqrtC0Lo := 242760853466161, logC0Hi := 201944940054,
    xhThirdHi := 176798495930180361305 }

private def cuts1 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 98 556065372934 556065372953 82062592450905949922 82062592450905949923 29 93225769040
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
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 1) ≤ (401817841 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 401817841 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 8399999999999999999999999999220053, xlDen := 20400,
    xhNum := 83999999999999999999999999999220053, xhDen := 20400,
    logXLLo := 681902495944, logXLHi := 681902495953,
    xlNegSixthHi := 115938,
    c0Lo := 5342712255118512345, c0Hi := 5342712255233617592,
    sqrtC0Lo := 231143078094900, logC0Hi := 200964141811,
    xhThirdHi := 160281367656567252491 }

private def cuts2 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 98 261825899943 261825899948 74396020635090697722 74396020635090697723 28 688293125281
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
    (NOf (kEndpoints ⟨13, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨14, by decide⟩) * xScales 2) ≤ (402302152 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 402302152 (by decide)

theorem ratio_lt : intervalRatio ⟨13, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨13, by decide⟩ 404039384 401817841 402302152 105 665880238964 734463341982 104 83958693502 721712654722 668073671020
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

end G31.Cert.I13
