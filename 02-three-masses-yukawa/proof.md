# At most four equilibria for three masses with a Yukawa correction

Takumi Ishii, 24 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed. An AI system of another developer (Gemini, Google) rederived every step, found no error, and asked for four small additions, which are made here. Not checked in Lean.

Theorem B uses numbers in one place: that the hypotheses (H2), (H3) and a Laplacian condition hold in the stated range of α. Two separately written interval-arithmetic programs check this (`checks/certify_alpha.py`, `checks/h2h3_interval.py`). All other programs in `checks/` are tests and are not part of the proof.

The method extends S. Moran, F. Cordella, arXiv:2612.22234 (14 December 2026), who treat single powers. We found no earlier statement of Theorems A or B in what we searched; MathSciNet and Google Scholar were not searched. See "Relation to known work".

## Setting

Let N ≥ 2, let a_1,…,a_N ∈ R^n be affinely independent, Π their affine span, and R_i(p) = |p−a_i|². Let

V(p) = Σ_i φ_i(R_i(p)),

where each φ_i ∈ C⁴(0,∞) satisfies

- (H1) φ_i → ∞ at 0, φ_i → 0 at ∞, φ_i′ < 0 < φ_i″;
- (H2) −φ_i′ is log-convex;
- (H3) (φ_i″)^(−2/3) is convex, i.e. 5 (φ_i‴)² ≥ 3 φ_i″ φ_i⁗.

Masses are absorbed in φ_i. All three hypotheses are unchanged when φ_i is multiplied by a positive constant or R is rescaled.

**Theorem A.** V restricted to Π has at most one critical point with positive semidefinite Hessian. In particular it has at most one local minimum.

**Theorem B.** Let N = 3, φ_i(R) = m_i R^(−1/2) (1 + α_i e^(−μ_i √R)), with m_i > 0, μ_i > 0 and −0.906 ≤ α_i ≤ 3175. Then for three distinct points the total field has at most four zeros in space, and exactly two if the points are collinear. No nondegeneracy is assumed.

(The strengths and ranges may differ from source to source. The usual case is α_i = α, μ_i = μ.)

For comparison: for α = 10⁶ there is a configuration with six zeros (interval proof, `checks/check_six_interval.py`); numerically six first appear at α ≈ 5.18·10⁵ (`six_points_and_threshold.md`). So the largest α₀ for which "at most four for all α ≤ α₀" holds lies in [3175, 10⁶].

## Notation

g_i(w) = inf_R (φ_i(R) + wR), w ∈ (0,∞). By (H1) the infimum is attained at the unique R with −φ_i′(R) = w, and g_i′ = R, g_i″ = −1/φ_i″(R) < 0, and φ_i(R) = sup_w (g_i(w) − wR). Put a_i(w) = −g_i″(w) = 1/φ_i″(R) (no confusion with the points below), and

- e_i = −w a_i′/a_i = φ_i′ φ_i‴/(φ_i″)², ε_i = w de_i/dw.

Then w² a_i″/a_i = e_i² + e_i − ε_i.

**Lemma 1.** 1 ≤ e_i < 3 and ε_i ≤ e_i − e_i²/3.

Proof. (H2) says φ′φ‴ ≥ (φ″)², so e ≥ 1. (a^(−1/3))″ = (1/9) a^(−7/3) (4a′² − 3a a″) has the sign of 4e² − 3(e²+e−ε), so the second claim says that a^(−1/3) = (φ″)^(1/3) is concave in w. Its w-derivative is (1/3)(φ″)^(−2/3) φ‴ · (−1/φ″) = (1/2) d/dR (φ″)^(−2/3), which is nondecreasing in R by (H3), hence nonincreasing in w. For e < 3 put ψ = (φ″)^(−2/3), so e = (3/2) ψ′(R) ψ(R)^(1/2) ∫_R^∞ ψ^(−3/2) (φ′ → 0 at ∞ since φ is convex and tends to 0). As e ≥ 1, ψ′(R) > 0, and convexity gives ψ(t) ≥ ψ(R) + ψ′(R)(t−R), so the integral is at most 2/(ψ′ψ^(1/2)) and e ≤ 3. Equality forces ψ linear on [R,∞), i.e. −φ′ = const·(t+c)^(−1/2), which is not integrable at ∞, against φ → 0. ∎

## Step 1. Duality

Let Φ(p,w) = Σ_i (g_i(w_i) − w_i R_i(p)) for p ∈ Π, w ∈ (0,∞)^N. Then V(p) = max_w Φ. For fixed w, with W = Σ w_i and λ = w/W, Σ w_i R_i(p) = W (J(λ) + |p − Σλ_i a_i|²), J(λ) = Σ_{i<j} |a_i−a_j|² λ_iλ_j; so max_p Φ = G(w) − W J(λ), G(w) = Σ g_i(w_i). On the open simplex Δ put

F(λ) = max_{s>0} [G(sλ) − s J(λ)].

(G(sλ) is strictly concave in s with slope Σλ_iR_i going from ∞ to 0, so the maximum is attained once, and there ∂²/∂s² [G(sλ) − sJ(λ)] < 0.)

Critical points p of V|Π correspond one to one to critical points λ of F (w_i = −φ_i′(R_i(p)); criticality says Σ w_i (p−a_i) = 0, i.e. p = Σλ_i a_i, so λ is the vector of barycentric coordinates of p). Φ_pp = −2W·Id on the (N−1)-dimensional space of Π and Φ_ww = diag(g_i″) are negative definite. Writing the inertia of the full Hessian of Φ in two ways (Schur complements), pos and null of Hess V|Π equal those of Hess(max_p Φ), and N + neg(V) = (N−1) + neg(max_p Φ). Maximising further over s removes one negative direction. Hence Hess V|Π at p and Hess F at λ have the same inertia.

## Step 2. A level function on a chord

Suppose λ⁰ ≠ λ¹ are critical points of F with positive semidefinite Hessians. Put δ = λ¹−λ⁰, λ(t) = λ⁰+tδ, j(t) = J(λ(t)), M(t) = F(λ(t)). Then j is quadratic, j″ = −2D with D = |Σδ_i a_i|² > 0. For v > 0 let

h_v(t) = max_{s>0} (G(sλ(t)) − v)/s.

The s-derivative vanishes when G − s∂_sG = v; the left side equals Σ φ_i(R_i) with R_i = g_i′(sλ_i), and increases from 0 to ∞ in s. So there is one maximiser s = s(t,v), increasing in v. Clearly

(2.1) M(t) ≥ v ⟺ h_v(t) ≥ j(t), and equality holds on both sides together.

Direct differentiation (s chosen by f_s = 0) gives, with a_i = a_i(sλ_i),

(2.2) h_v″ = −κ_v, κ_v = s · min_c Σ_i a_i (δ_i − cλ_i)², the minimum at c = Σa_iλ_iδ_i/Σa_iλ_i².

κ_v > 0, because δ is not a multiple of λ. Let t_0 be a critical point of M and v = M(t_0). By (2.1) h_v = j at t_0, with the same maximiser s_0. Let s_M(t) be the maximiser in M. As M′ = s_M(Σ g_i′(s_Mλ_i)δ_i − j′), at t_0 we have Σ g_i′δ_i = j′, which says h_v′ = j′. Differentiate the equation Σ g_i′(s_Mλ_i)λ_i = j that defines s_M: the terms Σ g_i′δ_i and j′ cancel at t_0 and Σ a_i(s_M′λ_i + s_0δ_i)λ_i = 0 remains, so s_M′ = −cs_0. This is also the derivative of s(t,v), see step 3. Hence M″(t_0) = s_0(Σ g_i″(s_0λ_i)(s_M′λ_i + s_0δ_i)δ_i − j″) = s_0(2D − κ_v). So

(2.3) κ_{M(0)}(0) ≤ 2D and κ_{M(1)}(1) ≤ 2D.

**Lemma 2.** κ_v(t) is nonincreasing in v. Proof. For fixed c each term s a_i(sλ_i) has logarithmic derivative 1 − e_i ≤ 0 in log s, and s increases with v. A minimum of nonincreasing functions is nonincreasing. ∎

**Lemma 3.** For fixed v, κ_v″ > 0.

## Step 3. Proof of Lemma 3

Let z_i = δ_i/λ_i − c, let P = Σ a_iλ_i², p_i = a_iλ_i²/P, and write E for the mean with weights p_i. Then E z = 0, Z := E z² > 0, κ = sPZ. From (2.2) and f_s = 0: s′ = −cs, so w_i = sλ_i satisfies w_i′ = w_i z_i. Hence a_i′ = −e_i z_i a_i, e_i′ = ε_i z_i. With E_1 = E[e z²], T = E[e z³]/Z one finds

c′ = −c² + Z − E_1, z_i′ = −z_i² − 2cz_i − Z + E_1, κ′/κ = −3c − T,

κ″/κ = 12c² + 8cT + E[(e²+e−ε)z⁴]/Z + 6E_1 − 3Z − 3E_1²/Z.

Minimising over c gives −(4/3)T² for the first two terms. Let π_i = p_i z_i²/Z, a probability, and B = E_π[e]. Then T = E_π[ez], E_1 = ZB, and

κ″/κ ≥ E_π[(e − e²/3 − ε) z²] + (4/3) Var_π(ez) − 3Z (B−1)².

The first term is ≥ 0 by Lemma 1. On the support of π, E_π[1/z] = E[z]/Z = 0 and E_π[1/z²] ≤ 1/Z, so by Cauchy–Schwarz B² = Cov_π(ez, 1/z)² ≤ Var_π(ez)/Z. Therefore

κ″/κ ≥ Z[(4/3)B² − 3(B−1)²] = (Z/3)(3−B)(5B−3) > 0,

since 1 ≤ B < 3 by Lemma 1. ∎

## Step 4. End of the proof of Theorem A

Exchange the ends if necessary so that M(0) ≤ M(1) =: v (v = V at a critical point, so v > 0). By (2.3) and Lemma 2, κ_v(0) ≤ κ_{M(0)}(0) ≤ 2D and κ_v(1) ≤ 2D. By Lemma 3, κ_v < 2D on (0,1). So g = h_v − j has g″ = 2D − κ_v > 0 on (0,1), and g(1) = g′(1) = 0. Hence g(0) > 0. But M(0) ≤ v gives g(0) ≤ 0 by (2.1). Contradiction. ∎

## Step 5. Theorem B

**Hypotheses.** The interval checks named below are `checks/certify_alpha.py` and `checks/h2h3_interval.py`; the second covers (H2) and (H3) only, the Laplacian condition is also derived by hand below. Scale μ = 1, u = √R, y = αe^(−u). Then φ^{(k)} = c_k u^(−2k−1) (1 + y P_k(u)) with c_k alternating in sign and P_1 = 1+u, P_2 = 1+u+u²/3, P_3 = 1+u+2u²/5+u³/15, P_4 = 1+u+3u²/7+2u³/21+u⁴/105. Each P_k ≤ e^u, so 1 + yP_k > 0 for α > −1, which gives (H1).
(H2) for α ≥ 0: φ is a sum of products of completely monotone functions of R (R^(−1/2) and e^(−√R)), so −φ′ is completely monotone, hence log-convex. For −0.906 ≤ α ≤ 0: interval check.
(H3) is A y² + B y + 4 ≥ 0 with
A = (2u⁶+21u⁵+96u⁴+240u³+360u²+360u+180)/45, B = −(3u⁴−20u³−60u²−120u−120)/15.
It holds for all u ≥ 0 when −0.906 ≤ α ≤ 3175 (interval check for u ≤ 40; for u ≥ 40, |By| < 10⁻⁷). The limit is α = 3175.3676…, reached at u = 14.425… (`checks/limit_of_H3.py`, floating point).
Planar Laplacian: Δ(φ(r²)) = r^(−3)(1 + αe^(−u)(u²+u+1)) > 0, since max (u²+u+1)e^(−u) = 3/e, i.e. for α > −e/3 = −0.90609….

**Noncollinear points.** All zeros of the field lie in the plane, in the open triangle, since the field is −2Σ|φ_i′|(p−a_i) up to sign. They stay in a compact subset: a limit on the closed triangle away from the vertices would be a zero, and near a vertex the field is unbounded. The planar Hessian at a zero has positive trace, so a zero is either a nondegenerate saddle or has positive semidefinite Hessian; by Theorem A there is at most one of the second kind. 
*Generic masses.* Let φ̃_i be φ_i for unit mass, m in the open simplex Σm_i = 1, and Ψ the map from the open triangle to that simplex with Ψ_i(p) ∝ λ_i(p)/|φ̃_i′(R_i(p))|. Then p is a zero for m exactly if Ψ(p) = m. Let f(p,m) = ∇V. Differentiating f(p,Ψ(p)) = 0 gives Hess V = −D_mf∘DΨ. Here D_mf is an isomorphism from {v : Σv_i = 0} onto the plane: if Σ v_i|φ̃_i′|(p−a_i) = 0, then v_i|φ̃_i′| = cλ_i by affine independence, so v = c′m and Σv_i = 0 gives v = 0. So a zero is nondegenerate exactly if DΨ is invertible there. By Sard's theorem almost every m is a regular value of Ψ; then all zeros are nondegenerate, hence isolated, and by compactness finite in number.
*Index sum.* Take a large disc and remove small discs around a_1, a_2, a_3. The field −∇V = 2Σ|φ_i′|(p−a_i) points outward on the large circle, and near a_i it points away from a_i. So its winding number is +1 on each of the four circles, all taken counterclockwise; the inner ones count with the opposite sign in the boundary. The sum of the indices is 1 − 3 = −2, and −∇V and ∇V have the same indices in the plane. So (minima) − (saddles) = −2, and with at most one minimum there are at most three saddles.
*All masses.* Nondegenerate saddles persist under small changes of the masses, so every mass vector has at most three. Total: at most four.

**Collinear points.** Zeros lie on the line; along it V″ = 4Rφ″+2φ′ summed, which exceeds the planar Laplacian (4Rφ″+4φ′) summed, so V is strictly convex in each of the two gaps and has one zero in each. ∎

**Corollary (screened Coulomb).** Theorem B also holds for φ_i(R) = m_i e^(−μ_i√R)/√R: (H2) by complete monotonicity, (H3) because the y²-coefficient A above is positive, and the planar Laplacian is r^(−3)e^(−u)(u²+u+1) > 0. So both limits, Newton alone and Yukawa alone, have at most four zeros. More than four need the two terms together, with α large.

## Relation to known work

Opened and read at the places used:
- S. Moran, F. Cordella, *A sharp four-equilibrium bound for three positive Riesz charges and uniqueness of the minimum on a simplex*, arXiv:2612.22234. Theorem 1.1 is Theorem A for φ_i = q_iR^(−α), Theorem 1.3 is Theorem B for a single power. The duality, the chord and the count of saddles are theirs. Different here: the level function h_v, which replaces their quotient Q (that needs homogeneity), and conditions (H2), (H3) in place of the power law. For φ = R^(−α), (H3) reads α ≥ −1/2.
- I. Besevic, *A Machine-Checked Proof of Maxwell's Conjecture for Three Positive Point Charges via Circumcircle Blow-Up and Deltoid Caustics*, hexagon:2612.01132 (December 2026): the Coulomb case by another method, the caustic of the map from positions to mass ratios.
- A. Gabrielov, D. Novikov, B. Shapiro, *Mystery of point charges*, arXiv:math-ph/0409009, §3 Remark 5: many statements remain valid for "more or less any concave function ψ(r)" in place of r^(−α); "To what extent the above results and conjecture can be generalized for ψ(r)-potentials?" Theorem A is a partial answer for three sources.
- D. Rojas, P. J. Torres, arXiv:2005.10521, Theorem 2.3: 5(V‴)² − 3V″V⁗ > 0 makes the period of the oscillator u″ + V′(u) = 0 increase with energy. This extends a criterion of R. Schaaf, *A class of Hamiltonian systems with increasing periods*, J. Reine Angew. Math. 363 (1985) 96–109 (as cited there; not opened). So the inequality in (H3) is known, in a different use. We do not know whether there is a direct link between the two.

Known to us only from literature checks made with an AI system with web search, not read by us: S. Kintali, *A Sharp Maxwell Bound for Three Point Charges* (preprint, August 2026), the Coulomb case; A. Gabrielov, D. Novikov, T. Novikov, B. Shapiro, *From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem*, arXiv:2607.28785 (abstract read): at most six nondegenerate equilibria for every power; notes in the GitHub repository Foundation-0/math0 (December 2026): caustics for all Riesz powers, and a shorter form of a lemma of Moran–Cordella; R. Okahara, K. Kobayashi, arXiv:2610.15369: three Gaussian components with common covariance have at most four modes, by a dual function on the simplex; the remark that (φ″)^(−2/3) convex means that the graph of φ has equiaffine curvature ≤ 0.

Searched: the web, arXiv abstracts, OpenAlex, some of Zenodo and GitHub, and zbMATH, with words for Maxwell's conjecture, Yukawa or screened Coulomb equilibria, and sums of kernels on a simplex. None of the items found treats three fixed sources with a Yukawa term. Not searched: MathSciNet, Google Scholar.

## What this does not show

- Nothing is claimed for 3175 < α < 10⁶ except the numerical evidence in `six_points_and_threshold.md`. (H3) is sufficient, not necessary: for two sources there is one minimum on the segment for every α, while the proof stops at the same α = 3175. For this method, which uses only the kernels, the limit is real: at α = 3300 there are two sources and a chord on which κ_v has a strict local maximum (κ′ = 0, κ″ < 0), with μr_1 = 14.425 and r_2 more than about 1000 times larger (`checks/h3_sharp_for_method.py`, numerical). So Lemma 3 cannot be saved by a weaker condition on the kernel alone, and "κ_v ≤ 2D at both ends implies the same in between" would need the geometry of the triangle as an input.
- Theorem A needs affinely independent sources; it says nothing about four or more masses in a plane.
