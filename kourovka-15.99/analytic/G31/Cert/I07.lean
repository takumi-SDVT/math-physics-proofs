import G31.BlockCert

namespace G31.Cert.I07

open G31

private def sp0 : ScaleParams :=
  { xlNum := 14399999999999999999998662948, xlDen := 96900,
    xhNum := 143999999999999999999998662948, xhDen := 96900,
    logXLLo := 533555909192, logXLHi := 533555909199,
    xlNegSixthHi := 1374022,
    c0Lo := 38038640215414395, c0Hi := 38038640216233913,
    sqrtC0Lo := 19503497177535, logC0Hi := 151515279560,
    xhThirdHi := 1141159206483875631 }

private def cuts0 : List ℕ := [0, 1, 3, 5, 7, 8, 33, 58, 83, 108, 133, 158, 183, 208, 233, 258, 283, 308, 333, 358, 383, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 76 676405196973 676405197000 529679183018997659 529679183018997660 21 595437164105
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
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 0) ≤ (440387793 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 440387793 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 8399999999999999999999220053, xlDen := 15200,
    xhNum := 83999999999999999999999220053, xhDen := 15200,
    logXLLo := 546689785095, logXLHi := 546689785102,
    xlNegSixthHi := 1103895,
    c0Lo := 58932831975619367, c0Hi := 58932831976889037,
    sqrtC0Lo := 24276085346616, logC0Hi := 155893238194,
    xhThirdHi := 1767984959301803614 }

private def cuts1 : List ℕ := [0, 1, 3, 5, 6, 31, 56, 81, 106, 131, 156, 181, 206, 231, 256, 281, 306, 331, 356, 381, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 78 603498426167 603498426190 820625924509059499 820625924509059500 22 340085846975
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
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 1) ≤ (434868185 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 434868185 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 8399999999999999999999220053, xlDen := 20400,
    xhNum := 83999999999999999999999220053, xhDen := 20400,
    logXLLo := 543747390365, logXLHi := 543747390372,
    xlNegSixthHi := 1159379,
    c0Lo := 53427122551185123, c0Hi := 53427122552336176,
    sqrtC0Lo := 23114307809490, logC0Hi := 154912439951,
    xhThirdHi := 1602813676565672525 }

private def cuts2 : List ℕ := [0, 1, 3, 5, 6, 31, 56, 81, 106, 131, 156, 181, 206, 231, 256, 281, 306, 331, 356, 381, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 78 309258953177 309258953184 743960206350906977 743960206350906978 22 242006022641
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
    (NOf (kEndpoints ⟨7, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨8, by decide⟩) * xScales 2) ≤ (436049629 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 436049629 (by decide)

theorem ratio_lt : intervalRatio ⟨7, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨7, by decide⟩ 440387793 434868185 436049629 86 20166111626 596308236402 84 131391746737 583557549142 529914830148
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

end G31.Cert.I07
