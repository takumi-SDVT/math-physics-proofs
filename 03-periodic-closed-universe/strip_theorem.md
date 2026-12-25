# Functions that follow the formal series have no bounded extension to a logarithmically wide strip

Takumi Ishii, 24 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed. An AI system of another developer (Gemini, Google) rederived every step and found no error; its corrections of the wording, and its proof that the width in Theorem A is the best possible (Section 3), are included. The algebra is checked by `checks/check_strip.py`.

Notation and results of `formal_series_theorem.md` and `divergence_theorem.md` are used. τ = ωt, y = cos²x, C = cos τ. b ~ Σ_{n≥1} εⁿb_n is the formal series and [b_n] is the coefficient of Cⁿyⁿ in b_n. Two facts are needed: b_n has degree ≤ n in C and in y, and the series Σ[b_n]wⁿ has radius of convergence 0.

## 1. What is shown

If true periodic solutions close to the formal series exist for a sequence of amplitudes ε → 0, then their analytic continuation to complex x cannot stay bounded in a strip of width ½ log(1/ε) − const. The argument does not use that they solve the equations. Without using the equations nothing better is possible.

## 2. The theorem

**Theorem A.** Let C_0 and M be real constants. There is no sequence ε_j → 0, ε_j > 0, of functions b^{(j)}(τ,x), 2π-periodic in τ and in x and measurable in τ, with the following two properties.
 1. (Asymptotic to the series, for real arguments.) For every N: sup_{τ,x real} |b^{(j)} − Σ_{n≤N} ε_jⁿ b_n| = o(ε_j^N) as j → ∞.
 2. (Analytic in a strip.) For all large j and every real τ the function x ↦ b^{(j)}(τ,x) extends analytically to |Im x| < L_j, L_j = ½ log(1/ε_j) − C_0, with |b^{(j)}| ≤ M there.

The same holds with the roles exchanged: x real and analytic in τ for |Im τ| < 2L_j.

Consequence: if functions b^{(j)} with property 1 are given, then for every M the width L of the strip in x on which |b^{(j)}| ≤ M satisfies ½ log(1/ε_j) − L → ∞.

*Proof.* For fixed n ≥ 1 let β_n^{(j)} be the coefficient of e^{inτ}e^{2inx} in the Fourier series of b^{(j)}.

*From property 1.* b_m has degree ≤ m in C = (e^{iτ} + e^{−iτ})/2 and in y = (2 + e^{2ix} + e^{−2ix})/4. So for m < n it contains no e^{inτ}e^{2inx}, and for m = n the coefficient is 2^{−n}4^{−n}[b_n]. With N = n,

 β_n^{(j)} = 8^{−n}[b_n] ε_jⁿ + o(ε_jⁿ), j → ∞.

*From property 2.* By the identity theorem the extension is 2π-periodic in x on the strip. For 0 < η < L_j the x-integral can be moved from Im x = 0 to Im x = −η, where |e^{−2inx}| = e^{−2nη}. So for each real τ the x-integral is at most M e^{−2nη}, and averaging over τ gives |β_n^{(j)}| ≤ M e^{−2nη}. Let η → L_j: |β_n^{(j)}| ≤ M e^{2nC_0} ε_jⁿ.

Divide by ε_jⁿ and let j → ∞ with n fixed: 8^{−n}|[b_n]| ≤ M e^{2nC_0} for every n. So Σ[b_n]wⁿ has a positive radius of convergence. This is false. ∎

For the second version move τ to Im τ = −2η; e^{−inτ} gives the same factor e^{−2nη}. For the consequence, if it failed there would be a constant C_0 and a subsequence with L ≥ ½ log(1/ε_j) − C_0.

*Weaker assumptions.* For given C_0 and M it is enough to have property 1 for one N, namely one with 8^{−N}|[b_N]| > M e^{2NC_0}. The supremum in property 1 may be replaced by the mean over a period, and the strip by −L_j < Im x ≤ 0.

## 3. The width cannot be improved without using the equations

**Proposition.** Let ε_j → 0.
 (a) For every sequence ω_j → ∞ and every M > 0 there are trigonometric polynomials b^{(j)} with property 1 and |b^{(j)}| ≤ M for τ real, |Im x| < ½ log(1/ε_j) − ω_j.
 (b) For every C_0 and every sequence M_j → ∞ there are trigonometric polynomials b^{(j)} with property 1 and |b^{(j)}| ≤ M_j for τ real, |Im x| < ½ log(1/ε_j) − C_0.

*Proof.* Let B_m be the sum of the absolute values of the coefficients of b_m as a polynomial in C and y. For τ real and |Im x| < L, L ≥ 0, we have |C| ≤ 1 and |y| ≤ e^{2L}, so |ε^mb_m| ≤ B_m(εe^{2L})^m. Put b^{(j)} = Σ_{m≤N_j} ε_j^mb_m with N_j → ∞ so slowly that B_mε_j^{1/2} ≤ 1 for m ≤ N_j. Then for real arguments |b^{(j)} − Σ_{m≤N}ε_j^mb_m| ≤ Σ_{m>N} ε_j^{m−1/2} = o(ε_j^N), which is property 1.
 (a) Here ε_je^{2L_j} = e^{−2ω_j} → 0. If N_j grows so slowly that also B_m(2e^{−2ω_j})^m ≤ M for m ≤ N_j, then |b^{(j)}| ≤ Σ M2^{−m} ≤ M.
 (b) Here ε_je^{2L_j} = e^{−2C_0}. Let N_j grow so slowly that also Σ_{m≤N_j}B_me^{−2mC_0} ≤ M_j. ∎

So Theorem A excludes neither smooth periodic solutions nor real-analytic ones, for instance with a strip of fixed width or of width ¼ log(1/ε). To exclude them one has to use the equations, for example by showing that a smooth solution close to the series must extend to a strip as in Theorem A, with bounds. The equations are quasilinear, and we do not know how to do this. (Added 25 December 2026: under additional hypotheses this is done in `nonexistence_theorem.md`.)

*Heuristic remark.* When x and τ are both complex, with |Im τ| + 2|Im x| close to log(1/ε) and both parts large, the terms εⁿ[b_n]Cⁿyⁿ dominate the series, and formally they are governed by the ordinary differential equation (4) of `divergence_theorem.md`. This is where the width comes from. In a strip where only one variable is complex, other terms of b_n are of the same size. The proof above does not use this picture.

## 4. A linear illustration

The following linear equation shows how a series that exists to all orders can go together with non-existence for every ε. This is a standard kind of example in asymptotics beyond all orders (see the references below); it is not claimed as a result. The form is chosen so that the coefficient vanishes at two points ξ = ±π/4 (mod π), like the displacement of the two locked light rays:

 (M) 2ε cos(2ξ) Y′(ξ) − iY(ξ) = cos 2ξ, ε > 0.

**Proposition B.** (M) has a unique formal solution Y = Σ_{n≥0} εⁿY_n, and every Y_n is a trigonometric polynomial. For no ε > 0 does (M) have a solution that is continuous on [−π/4, π/4] and differentiable inside. In particular it has no continuous π-periodic solution.

*Proof.* Formally Y = i cos(2ξ)(1 − 2εY′), which determines Y_0 = i cos 2ξ, Y_n = −2i cos(2ξ)Y′_{n−1}. Now let Y be such a solution. On (−π/4, π/4) put s = ½ log tan(ξ+π/4). Then s runs through ℝ, dξ = cos(2ξ) ds, cos 2ξ = sech 2s, and (M) becomes 2ε Y_s − iY = sech 2s. So

 (e^{−is/(2ε)}Y)_s = (1/(2ε)) e^{−is/(2ε)} sech 2s.

The right side is integrable, so e^{−is/(2ε)}Y has limits c_± for s → ±∞. Since Y is continuous at ξ = ±π/4, Y itself has limits there too. If c_+ ≠ 0, then Y ~ c_+e^{is/(2ε)} would oscillate without a limit. So c_+ = 0, and likewise c_− = 0. Hence

 0 = c_+ − c_− = (1/(2ε)) ∫_ℝ e^{−is/(2ε)} sech 2s ds = (π/(4ε)) sech(π/(8ε)) > 0,

a contradiction. ∎

The obstruction has the size (π/(2ε))e^{−π/(8ε)}. The exponent agrees with the one suggested by the growth of the full series (remarks 3 and 4 in `divergence_theorem.md`). (M) is not derived here from Einstein's equations.

## 5. Earlier work

Searches made with two AI systems found no statement like Theorem A for a periodic problem, and no proof that small smooth periodic solutions are absent in a quasilinear problem of this type. MathSciNet and Google Scholar were not searched. The step from a bounded extension to a strip to exponential decay of Fourier coefficients is classical.

Close in spirit, as reported by these systems and not read by us: O. Gomide, M. Guardia, T. Seara, C. Zeng, arXiv:2107.14566 (small breathers of nonlinear Klein–Gordon equations and exponentially small splitting); K. U. Kristiansen, arXiv:2603.12103 (exponentially small splitting for ordinary differential equations). For linear examples like (M): J. P. Boyd, *The Devil's Invention: Asymptotic, Superasymptotic and Hyperasymptotic Series*, Acta Appl. Math. 56 (1999) 1–98; E. Lombardi, *Oscillatory Integrals and Phenomena Beyond All Algebraic Orders*, Lecture Notes in Mathematics 1741 (2000). H. Segur, M. D. Kruskal, Phys. Rev. Lett. 58 (1987) 747, is the classical paper on obstructions of this size.
