import G31.BlockCert

namespace G31.Cert.I08

open G31

private def sp0 : ScaleParams :=
  { xlNum := 143999999999999999999998662948, xlDen := 96900,
    xhNum := 1439999999999999999999998662948, xhDen := 96900,
    logXLLo := 556581760122, logXLHi := 556581760129,
    xlNegSixthHi := 936110,
    c0Lo := 81951766041730659, c0Hi := 81951766043496257,
    sqrtC0Lo := 28627218873256, logC0Hi := 159190563203,
    xhThirdHi := 2458552981298118987 }

private def cuts0 : List ℕ := [0, 1, 3, 4, 29, 54, 79, 104, 129, 154, 179, 204, 229, 254, 279, 304, 329, 354, 379, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 80 206401567739 206401567743 1141159206483875630 1141159206483875631 22 669818347879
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
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 0) ≤ (431114993 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 431114993 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 83999999999999999999999220053, xlDen := 15200,
    xhNum := 839999999999999999999999220053, xhDen := 15200,
    logXLLo := 569715636025, logXLHi := 569715636032,
    xlNegSixthHi := 752075,
    c0Lo := 126966937590094597, c0Hi := 126966937592830018,
    sqrtC0Lo := 35632420292494, logC0Hi := 163568521838,
    xhThirdHi := 3809008127774413825 }

private def cuts1 : List ℕ := [0, 1, 3, 28, 53, 78, 103, 128, 153, 178, 203, 228, 253, 278, 303, 328, 353, 378, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 82 133494796932 133494796934 1767984959301803613 1767984959301803614 23 414467030748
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
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 1) ≤ (426583244 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 426583244 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 83999999999999999999999220053, xlDen := 20400,
    xhNum := 839999999999999999999999220053, xhDen := 20400,
    logXLLo := 566773241295, logXLHi := 566773241302,
    xlNegSixthHi := 789876,
    c0Lo := 115105246212857986, c0Hi := 115105246215337854,
    sqrtC0Lo := 33927164074360, logC0Hi := 162587723594,
    xhThirdHi := 3453157386450628617 }

private def cuts2 : List ℕ := [0, 1, 3, 28, 53, 78, 103, 128, 153, 178, 203, 228, 253, 278, 303, 328, 353, 378, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 81 532402504486 532402504503 1602813676565672524 1602813676565672525 23 316387206413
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
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 2) ≤ (427558187 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 427558187 (by decide)

theorem ratio_lt : intervalRatio ⟨8, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨8, by decide⟩ 431114993 426583244 427558187 89 243309662942 619334087332 87 354535298054 606583400072 552941433251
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

end G31.Cert.I08
