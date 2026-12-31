import G31.BlockCert

namespace G31.Cert.I11

open G31

private def sp0 : ScaleParams :=
  { xlNum := 143999999999999999999999998662948, xlDen := 96900,
    xhNum := 1439999999999999999999999998662948, xhDen := 96900,
    logXLLo := 625659312911, logXLHi := 625659312919,
    xlNegSixthHi := 296024,
    c0Lo := 819517660417306593, c0Hi := 819517660434962567,
    sqrtC0Lo := 90527214715648, logC0Hi := 182216414133,
    xhThirdHi := 24585529812981189863 }

private def cuts0 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 90 182685041122 182685041125 11411592064838756303 11411592064838756304 26 199814718621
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
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 0) ≤ (413278144 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 413278144 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 83999999999999999999999999220053, xlDen := 15200,
    xhNum := 839999999999999999999999999220053, xhDen := 15200,
    logXLLo := 638793188814, logXLHi := 638793188823,
    xlNegSixthHi := 237827,
    c0Lo := 1269669375900945973, c0Hi := 1269669375928300172,
    sqrtC0Lo := 112679606668684, logC0Hi := 186594372768,
    xhThirdHi := 38090081277744138241 }

private def cuts1 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 92 109778270314 109778270316 17679849593018036130 17679849593018036131 26 637610582069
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
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 1) ≤ (410378814 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 410378814 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 83999999999999999999999999220053, xlDen := 20400,
    xhNum := 839999999999999999999999999220053, xhDen := 20400,
    logXLLo := 635850794084, logXLHi := 635850794093,
    xlNegSixthHi := 249781,
    c0Lo := 1151052462128579860, c0Hi := 1151052462153378535,
    sqrtC0Lo := 107287113025217, logC0Hi := 185613574524,
    xhThirdHi := 34531573864506286162 }

private def cuts2 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 91 508685977869 508685977885 16028136765656725249 16028136765656725250 26 539530757733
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
    (NOf (kEndpoints ⟨11, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨12, by decide⟩) * xScales 2) ≤ (411007845 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 411007845 (by decide)

theorem ratio_lt : intervalRatio ⟨11, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨11, by decide⟩ 413278144 410378814 411007845 99 219593136324 688411640122 97 330818771436 675660952862 622020908429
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

end G31.Cert.I11
