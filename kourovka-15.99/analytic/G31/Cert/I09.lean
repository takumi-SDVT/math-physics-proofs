import G31.BlockCert

namespace G31.Cert.I09

open G31

private def sp0 : ScaleParams :=
  { xlNum := 1439999999999999999999998662948, xlDen := 96900,
    xhNum := 14399999999999999999999998662948, xhDen := 96900,
    logXLLo := 579607611051, logXLHi := 579607611059,
    xlNegSixthHi := 637765,
    c0Lo := 176559727669681447, c0Hi := 176559727673485312,
    sqrtC0Lo := 42019010896221, logC0Hi := 166865846847,
    xhThirdHi := 5296791830189976595 }

private def cuts0 : List ℕ := [0, 1, 2, 27, 52, 77, 102, 127, 152, 177, 202, 227, 252, 277, 302, 327, 352, 377, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 83 429545119049 429545119061 2458552981298118986 2458552981298118987 24 51052351077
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
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 0) ≤ (423469306 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 423469306 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 839999999999999999999999220053, xlDen := 15200,
    xhNum := 8399999999999999999999999220053, xhDen := 15200,
    logXLLo := 592741486955, logXLHi := 592741486962,
    xlNegSixthHi := 512383,
    c0Lo := 273541974831212979, c0Hi := 273541974837106263,
    sqrtC0Lo := 52301240408924, logC0Hi := 171243805481,
    xhThirdHi := 8206259245090594993 }

private def cuts1 : List ℕ := [0, 1, 2, 27, 52, 77, 102, 127, 152, 177, 202, 227, 252, 277, 302, 327, 352, 377, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 85 356638348243 356638348251 3809008127774413824 3809008127774413825 24 488848214521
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
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 1) ≤ (419672397 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 419672397 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 839999999999999999999999220053, xlDen := 20400,
    xhNum := 8399999999999999999999999220053, xhDen := 20400,
    logXLLo := 589799092225, logXLHi := 589799092232,
    xlNegSixthHi := 538136,
    c0Lo := 247986735445642352, c0Hi := 247986735450985066,
    sqrtC0Lo := 49798266580840, logC0Hi := 170263007238,
    xhThirdHi := 7439602063509069773 }

private def cuts2 : List ℕ := [0, 1, 2, 27, 52, 77, 102, 127, 152, 177, 202, 227, 252, 277, 302, 327, 352, 377, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 85 62398875248 62398875250 3453157386450628616 3453157386450628617 24 390768390186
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
    (NOf (kEndpoints ⟨9, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨10, by decide⟩) * xScales 2) ≤ (420491541 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 420491541 (by decide)

theorem ratio_lt : intervalRatio ⟨9, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨9, by decide⟩ 423469306 419672397 420491541 92 466453214261 642359938262 90 577678849375 629609251002 575967976212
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

end G31.Cert.I09
