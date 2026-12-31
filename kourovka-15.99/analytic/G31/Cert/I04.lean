import G31.BlockCert

namespace G31.Cert.I04

open G31

private def sp0 : ScaleParams :=
  { xlNum := 1007999999999999999998662948, xlDen := 96900,
    xhNum := 1439999999999999999998662948, xhDen := 96900,
    logXLLo := 506963308823, logXLHi := 506963308830,
    xlNegSixthHi := 2140313,
    c0Lo := 15676808874449394, c0Hi := 15676808874787141,
    sqrtC0Lo := 12520706399580, logC0Hi := 142651079437,
    xhThirdHi := 245855298129811899 }

private def cuts0 : List ℕ := [0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 20, 45, 70, 95, 120, 145, 170, 195, 220, 245, 270, 295, 320, 345, 370, 395, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 73 96586701733 96586701734 218295903059080120 218295903059080121 20 402164332348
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
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 0) ≤ (454278118 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 454278118 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 587999999999999999999220053, xlDen := 15200,
    xhNum := 839999999999999999999220053, xhDen := 15200,
    logXLLo := 520097184726, logXLHi := 520097184733,
    xlNegSixthHi := 1719536,
    c0Lo := 24287901409720776, c0Hi := 24287901410244044,
    sqrtC0Lo := 15584576160332, logC0Hi := 147029038071,
    xhThirdHi := 380900812777441383 }

private def cuts1 : List ℕ := [0, 1, 3, 5, 7, 9, 11, 13, 38, 63, 88, 113, 138, 163, 188, 213, 238, 263, 288, 313, 338, 363, 388, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 75 23679930925 23679930926 338203355932099339 338203355932099340 21 146813015221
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
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 1) ≤ (446800189 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 446800189 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 587999999999999999999220053, xlDen := 20400,
    xhNum := 839999999999999999999220053, xhDen := 20400,
    logXLLo := 517154789996, logXLHi := 517154790003,
    xlNegSixthHi := 1805963,
    c0Lo := 22018841478126948, c0Hi := 22018841478601331,
    sqrtC0Lo := 14838747075857, logC0Hi := 146048239828,
    xhThirdHi := 345315738645062862 }

private def cuts2 : List ℕ := [0, 1, 3, 5, 7, 9, 11, 13, 14, 39, 64, 89, 114, 139, 164, 189, 214, 239, 264, 289, 314, 339, 364, 389, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 74 422587638482 422587638493 306607226207653345 306607226207653346 21 48733190888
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
    (NOf (kEndpoints ⟨4, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 2) ≤ (448321106 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 448321106 (by decide)

theorem ratio_lt : intervalRatio ⟨4, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨4, by decide⟩ 454278118 446800189 448321106 79 267026189560 550256534542 77 378251824672 537505847281 483861409173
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

end G31.Cert.I04
