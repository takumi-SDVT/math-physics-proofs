import G31.BlockCert

namespace G31.Cert.I02

open G31

private def sp0 : ScaleParams :=
  { xlNum := 431999999999999999998662948, xlDen := 96900,
    xhNum := 719999999999999999998662948, xhDen := 96900,
    logXLLo := 498490330219, logXLHi := 498490330226,
    xlNegSixthHi := 2464942,
    c0Lo := 11819489935961930, c0Hi := 11819489936216574,
    sqrtC0Lo := 10871747760117, logC0Hi := 139826753235,
    xhThirdHi := 195135479441609357 }

private def cuts0 : List ℕ := [0, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 71 635583202454 635583202479 164583637520371274 164583637520371275 20 119731712215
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
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 0) ≤ (460485280 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 460485280 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 251999999999999999999220053, xlDen := 15200,
    xhNum := 419999999999999999999220053, xhDen := 15200,
    logXLLo := 511624206122, logXLHi := 511624206129,
    xlNegSixthHi := 1980344,
    c0Lo := 18311801118256146, c0Hi := 18311801118650663,
    sqrtC0Lo := 13532110374311, logC0Hi := 144204711870,
    xhThirdHi := 302321175449226324 }

private def cuts1 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 17, 42, 67, 92, 117, 142, 167, 192, 217, 242, 267, 292, 317, 342, 367, 392, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 73 562676431648 562676431668 254987554786298715 254987554786298716 20 557527575661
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
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 1) ≤ (451402215 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 451402215 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 251999999999999999999220053, xlDen := 20400,
    xhNum := 419999999999999999999220053, xhDen := 20400,
    logXLLo := 508681811392, logXLHi := 508681811399,
    xlNegSixthHi := 2079880,
    c0Lo := 16601049189062287, c0Hi := 16601049189419947,
    sqrtC0Lo := 12884505884612, logC0Hi := 143223913627,
    xhThirdHi := 274077283393174310 }

private def cuts2 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 19, 44, 69, 94, 119, 144, 169, 194, 219, 244, 269, 294, 319, 344, 369, 394, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 73 268436958658 268436958663 231165733630967863 231165733630967864 20 459447751325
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
    (NOf (kEndpoints ⟨2, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 2) ≤ (453075999 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 453075999 (by decide)

theorem ratio_lt : intervalRatio ⟨2, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨2, by decide⟩ 460485280 451402215 453075999 78 267026189560 543325062736 76 378251824672 530574375476 476929649869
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

end G31.Cert.I02
