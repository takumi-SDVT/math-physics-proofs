import G31.BlockCert

namespace G31.Cert.I15

open G31

private def sp0 : ScaleParams :=
  { xlNum := 1439999999999999999999999999998662948, xlDen := 96900,
    xhNum := 14399999999999999999999999999998662948, xhDen := 96900,
    logXLLo := 717762716630, logXLHi := 717762716640,
    xlNegSixthHi := 63777,
    c0Lo := 17655972766968144749, c0Hi := 17655972767348531152,
    sqrtC0Lo := 420190108962218, logC0Hi := 212917548707,
    xhThirdHi := 529679183018997659484 }

private def cuts0 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 103 382112065816 382112065825 245855298129811898621 245855298129811898622 30 497339453713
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
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 0) ≤ (396863776 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 396863776 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 839999999999999999999999999999220053, xlDen := 15200,
    xhNum := 8399999999999999999999999999999220053, xhDen := 15200,
    logXLLo := 730896592533, logXLHi := 730896592543,
    xlNegSixthHi := 51239,
    c0Lo := 27354197483121297952, c0Hi := 27354197483710626273,
    sqrtC0Lo := 523012404089246, logC0Hi := 217295507341,
    xhThirdHi := 820625924509059499223 }

private def cuts1 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 105 309205295009 309205295016 380900812777441382402 380900812777441382403 31 241988136585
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
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 1) ≤ (395096030 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 395096030 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 839999999999999999999999999999220053, xlDen := 20400,
    xhNum := 8399999999999999999999999999999220053, xhDen := 20400,
    logXLLo := 727954197803, logXLHi := 727954197813,
    xlNegSixthHi := 53814,
    c0Lo := 24798673544564235293, c0Hi := 24798673545098506520,
    sqrtC0Lo := 497982665808401, logC0Hi := 216314709098,
    xhThirdHi := 743960206350906977221 }

private def cuts2 : List ℕ := [0, 1, 26, 51, 76, 101, 126, 151, 176, 201, 226, 251, 276, 301, 326, 351, 376, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 105 14965822014 14965822015 345315738645062861613 345315738645062861614 31 143908312251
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
    (NOf (kEndpoints ⟨15, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨16, by decide⟩) * xScales 2) ≤ (395482814 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 395482814 (by decide)

theorem ratio_lt : intervalRatio ⟨15, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨15, by decide⟩ 396863776 395096030 395482814 112 419020161025 780515043842 110 530245796138 767764356582 714126296805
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

end G31.Cert.I15
