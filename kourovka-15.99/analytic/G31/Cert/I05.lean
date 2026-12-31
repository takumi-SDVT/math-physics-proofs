import G31.BlockCert

namespace G31.Cert.I05

open G31

private def sp0 : ScaleParams :=
  { xlNum := 1439999999999999999998662948, xlDen := 96900,
    xhNum := 4319999999999999999998662948, xhDen := 96900,
    logXLLo := 510530058262, logXLHi := 510530058269,
    xlNegSixthHi := 2016788,
    c0Lo := 17655972766968144, c0Hi := 17655972767348532,
    sqrtC0Lo := 13287577945949, logC0Hi := 143839995917,
    xhThirdHi := 354584698085520995 }

private def cuts0 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 17, 42, 67, 92, 117, 142, 167, 192, 217, 242, 267, 292, 317, 342, 367, 392, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp0_valid : ScaleValid sp0
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 0) :=
  mkScaleValid sp0 _ _ 73 453261645666 453261645679 245855298129811898 245855298129811899 20 521055980331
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
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 0)
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 0) ≤ (452017838 : ℝ) / S :=
  checkScale_sound sp0_valid cuts0 452017838 (by decide)

private def sp1 : ScaleParams :=
  { xlNum := 839999999999999999999220053, xlDen := 15200,
    xhNum := 2519999999999999999999220053, xhDen := 15200,
    logXLLo := 523663934165, logXLHi := 523663934172,
    xlNegSixthHi := 1620295,
    c0Lo := 27354197483121297, c0Hi := 27354197483710627,
    sqrtC0Lo := 16539104414423, logC0Hi := 148217954551,
    xhThirdHi := 549354033558007443 }

private def cuts1 : List ℕ := [0, 1, 3, 5, 7, 9, 11, 36, 61, 86, 111, 136, 161, 186, 211, 236, 261, 286, 311, 336, 361, 386, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp1_valid : ScaleValid sp1
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 1) :=
  mkScaleValid sp1 _ _ 75 380354874859 380354874869 380900812777441382 380900812777441383 21 265704663202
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
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 1)
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 1) ≤ (445016604 : ℝ) / S :=
  checkScale_sound sp1_valid cuts1 445016604 (by decide)

private def sp2 : ScaleParams :=
  { xlNum := 839999999999999999999220053, xlDen := 20400,
    xhNum := 2519999999999999999999220053, xhDen := 20400,
    logXLLo := 520721539435, logXLHi := 520721539442,
    xlNegSixthHi := 1701735,
    c0Lo := 24798673544564235, c0Hi := 24798673545098507,
    sqrtC0Lo := 15747594592370, logC0Hi := 147237156308,
    xhThirdHi := 498031475681227248 }

private def cuts2 : List ℕ := [0, 1, 3, 5, 7, 9, 11, 13, 38, 63, 88, 113, 138, 163, 188, 213, 238, 263, 288, 313, 338, 363, 388, 400, 450, 500, 550, 600, 650, 1000]

private theorem sp2_valid : ScaleValid sp2
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 2) :=
  mkScaleValid sp2 _ _ 75 86115401866 86115401867 345315738645062861 345315738645062862 21 167624838868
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
    (NOf (kEndpoints ⟨5, by decide⟩) * xScales 2)
    (NOf (kEndpoints ⟨6, by decide⟩) * xScales 2) ≤ (446482796 : ℝ) / S :=
  checkScale_sound sp2_valid cuts2 446482796 (by decide)

theorem ratio_lt : intervalRatio ⟨5, by decide⟩ < 962411 / 1000000 :=
  intervalRatio_lt_of_bounds ⟨5, by decide⟩ 452017838 445016604 446482796 80 672491297679 561242657428 79 90569752216 548491970168 494847971234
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

end G31.Cert.I05
