import G31.BlockCert

namespace G31.Cert.I06

open G31

private def sp0 : ScaleParams :=
  { xlNum := 4319999999999999999998662948, xlDen := 96900,
    xhNum := 14399999999999999999998662948, xhDen := 96900,
    logXLLo := 521516181149, logXLHi := 521516181156,
    xlNegSixthHi := 1679346,
    c0Lo := 25464319136519110, c0Hi := 25464319137067724,
    sqrtC0Lo := 15957543400072, logC0Hi := 147502036879,
    xhThirdHi := 529679183018997660 }

private def cuts0 : List ℕ := [0, 1, 3, 5, 7, 9, 11, 12, 37, 62, 87, 112, 137, 162, 187, 212, 237, 262, 287, 312, 337, 362, 387, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 75 165579573219 165579573222 354584698085520994 354584698085520995 21 194112895987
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
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 0) ≤ (446081201 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 446081201 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 2519999999999999999999220053, xlDen := 15200,
    xhNum := 8399999999999999999999220053, xhDen := 15200,
    logXLLo := 534650057052, logXLHi := 534650057059,
    xlNegSixthHi := 1349193,
    c0Lo := 39451579566135683, c0Hi := 39451579566985643,
    sqrtC0Lo := 19862421696796, logC0Hi := 151879995513,
    xhThirdHi := 820625924509059500 }

private def cuts1 : List ℕ := [0, 1, 3, 5, 7, 8, 33, 58, 83, 108, 133, 158, 183, 208, 233, 258, 283, 308, 333, 358, 383, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 77 92672802412 92672802413 549354033558007442 549354033558007443 21 631908759435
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
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 1) ≤ (439902045 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 439902045 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 2519999999999999999999220053, xlDen := 20400,
    xhNum := 8399999999999999999999220053, xhDen := 20400,
    logXLLo := 531707662322, logXLHi := 531707662329,
    xlNegSixthHi := 1417006,
    c0Lo := 35765876263841464, c0Hi := 35765876264612017,
    sqrtC0Lo := 18911868301106, logC0Hi := 150899197270,
    xhThirdHi := 743960206350906978 }

private def cuts2 : List ℕ := [0, 1, 3, 5, 7, 9, 34, 59, 84, 109, 134, 159, 184, 209, 234, 259, 284, 309, 334, 359, 384, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 76 491580509967 491580509982 498031475681227247 498031475681227248 21 533828935099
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
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 2) ≤ (441219911 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 441219911 (by decide)

theorem ratio_lt : intervalRatio ⟨6, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨6, by decide⟩ 446081201 439902045 441219911 82 490169740879 573282385472 80 601395375993 560531698212 506888158707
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

end G31.Cert.I06
