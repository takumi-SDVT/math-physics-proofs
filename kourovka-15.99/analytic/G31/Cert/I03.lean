import G31.BlockCert

namespace G31.Cert.I03

open G31

private def sp0 : ScaleParams :=
  { xlNum := 719999999999999999998662948, xlDen := 96900,
    xhNum := 1007999999999999999998662948, xhDen := 96900,
    logXLLo := 503598586456, logXLHi := 503598586463,
    xlNegSixthHi := 2263768,
    c0Lo := 14013554871903557, c0Hi := 14013554872205471,
    sqrtC0Lo := 11837886159236, logC0Hi := 141529505315,
    xhThirdHi := 218295903059080121 }

private def cuts0 : List ℕ := [0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 22, 47, 72, 97, 122, 147, 172, 197, 222, 247, 272, 297, 322, 347, 372, 397, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 72 453261645666 453261645679 195135479441609356 195135479441609357 20 290006920139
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
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 0) ≤ (456310886 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 456310886 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 419999999999999999999220053, xlDen := 15200,
    xhNum := 587999999999999999999220053, xhDen := 15200,
    logXLLo := 516732462360, logXLHi := 516732462367,
    xlNegSixthHi := 1818720,
    c0Lo := 21711040930226311, c0Hi := 21711040930694062,
    sqrtC0Lo := 14734666921999, logC0Hi := 145907463949,
    xhThirdHi := 338203355932099340 }

private def cuts1 : List ℕ := [0, 1, 3, 5, 7, 9, 11, 13, 14, 39, 64, 89, 114, 139, 164, 189, 214, 239, 264, 289, 314, 339, 364, 389, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 74 380354874859 380354874869 302321175449226323 302321175449226324 21 34655603014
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
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 1) ≤ (448543627 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 448543627 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 419999999999999999999220053, xlDen := 20400,
    xhNum := 587999999999999999999220053, xhDen := 20400,
    logXLLo := 513790067630, logXLHi := 513790067637,
    xlNegSixthHi := 1910133,
    c0Lo := 19682720236028612, c0Hi := 19682720236452664,
    sqrtC0Lo := 14029511836136, logC0Hi := 144926665706,
    xhThirdHi := 306607226207653346 }

private def cuts2 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 41, 66, 91, 116, 141, 166, 191, 216, 241, 266, 291, 316, 341, 366, 391, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 74 86115401866 86115401867 274077283393174309 274077283393174310 20 629722959253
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
    (NOf (kEndpoints ⟨3, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 2) ≤ (450208212 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 450208212 (by decide)

theorem ratio_lt : intervalRatio ⟨3, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨3, by decide⟩ 456310886 448543627 450208212 78 603498426190 546689785102 77 21576880729 533939097842 480294512831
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

end G31.Cert.I03
