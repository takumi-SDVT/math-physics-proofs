# Vacuum universes with Λ > 0 that return

Takumi Ishii, 25 December 2026. Written with AI systems; the README of this repository says who did what. Status: Theorem R3 is a paper proof; Theorem R4 is computer-assisted (interval arithmetic). An AI system of another developer (Antigravity, Google) rederived all statements and proved Theorem R4 again with its own program `verify_r4.py`, which is the one used below; we read that program, ran it again and compared its numbers with ours. No human expert has read this.

**Setting.** S³ = SU(2) with left invariant forms σ_i, dσ_1 = −σ_2∧σ_3 (cyclic), x_i ∈ C²(ℝ) and
 (0) ds² = −dτ² + ¼Σ e^{2x_i(τ)}σ_i², a_i = e^{x_i}, v_i = x_i′, S = Σv_i, e_i = a_i², Ric_1 = 2(e_1² − (e_2−e_3)²)/(e_1e_2e_3) (cyclic).
Then R_00 = −Σ(x_i″+v_i²), R_ii = x_i″ + Sv_i + Ric_i in the orthonormal frame, and R_ab = 2g_ab is equivalent to
 (1) x_i″ = 2 − Sv_i − Ric_i, (2) C := ½(ΣRic_i + S² − Σv_i²) − 2 = 0.
(1) gives C′ = −2SC, so (2) has to be asked at one time only. The metric is determined by x, and there is no matter. So if x is periodic, the whole spacetime repeats and nothing grows in time.

## Theorem R3 (two equal axes: no return)
Let a_1 = a_2 =: a, a_3 =: c for all τ ∈ ℝ, and R_ab = λg_ab with any real λ. Then the metric is not periodic in τ, not even up to diffeomorphisms of S³.

*Proof.* Suppose the metrics at τ and τ+T are isometric for all τ, T > 0. The eigenvalues of the spatial Ricci tensor are Ric_1 = Ric_2 = 2(2a²−c²)/a⁴ (double) and Ric_3 = 2c²/a⁴. They determine a and c, because Ric_1 + Ric_3 = 4/a². So a and c have the period T.
 The null combination R_00 + R_33 does not contain λ. With α = ln a, γ = ln c it is −2(α″ + α′² − α′γ′) + 2c²/a⁴ = 0. Put t(τ) = ∫_0^τ c. As c is positive and periodic, t is a diffeomorphism of ℝ, and a is a function of t with the period ∫_0^T c > 0. But
 d²a/dt² = (a/c²)(α″ + α′² − α′γ′) = 1/a³ > 0,
and a strictly convex function on ℝ is not periodic. ∎

With a homogeneous scalar field φ(τ), R_ab = 2g_ab + 2φ_aφ_b, one has R_00 + R_33 = 2φ′² and d²a/dt² = 1/a³ − aφ′²/c². So for two equal axes a universe that returns needs matter (family L of `returning_small.md`). For three different axes it does not:

## Theorem R4 (three different axes: return)
There are two solutions of (1), (2) on ℝ, real analytic and periodic:
 (P) x_1(0) − x_2(0) = d, v(0) = 0, and x_1(τ+T/2) = x_2(τ), x_3(τ+T/2) = x_3(τ);
 (R) x_1(0) − x_2(0) = x_1(0) − x_3(0) = 3d/2, and x(τ+T/3) is x(τ) with the axes permuted cyclically.
Rounded values:
 P: d = 0.7712689584, T = 1.8595045927, a(0) = (1.2644606574, 0.5847193532, 0.8894536051), v(0) = 0;
 R: d = 0.3214712030, T = 1.5758538928, a(0) = (1.2181911965, 0.7521348331, 0.7521348331), v(0) = (0, 0.6585461319, −0.6585461319).
All a_i(τ) lie in [0.584, 1.265] (P) and [0.705, 1.219] (R); no singularity is reached. The two spacetimes are not isometric. Neither has a timelike Killing field on any open set, so they are not even locally static or stationary.

*Proof.* (1) is invariant under τ → −τ and under permutations of the axes. For both types ask at τ = h
 (3) x_1 = x_2, v_1 + v_2 = 0, v_3 = 0,
and start with P: x = (s_1+d/2, s_1−d/2, s_2), v = 0; R: x = (s+d, s−d/2, s−d/2), v = (0,w,−w). By uniqueness for (1) the solution coincides with its image under the time reflection at 0 (combined with 2↔3 for R) and with its image under the time reflection at h combined with 1↔2. So a solution on [0,h], h > 0, extends to an analytic solution on ℝ, and the composition of the two reflections is the shift by 2h combined with 1↔2 (P) or with a cyclic permutation (R). So x has the period 4h (P), 6h (R).
 (3) and C(0) = 0 are four equations F(u) = 0 for the four unknowns u = (s_1,s_2,h,d) (P), u = (s,w,h,d) (R). `verify_r4.py` proves with interval arithmetic in exact integers (128 bit, outward rounding; Taylor method of order 20 in time with the Lagrange remainder on a Picard enclosure, and the same for the variational equations) on one box U of radius 2^{−20} that the Krawczyk operator maps U into its interior, with contraction factor ≤ 0.043 (P), 0.0055 (R). So F has exactly one zero in U; h > 0 and all solutions starting in U exist on [0,h]. C(0) = 0 gives C = 0 for all τ.
 The program also encloses the a_i on [0,h] and the Kretschmann invariant k(τ) = R_abcdR^abcd:
 P: k(0) = 1121.36…, k(h) = 343.78…; R: k(0) = 758.49…, k(h) = −589.03…, k ≤ 817.8 everywhere.
So sup k is different for P and R, and they are not isometric. k is analytic and depends only on τ. A Killing field K satisfies K(k) = 0, so where k′ ≠ 0, which is a dense open set, K is tangent to the spacelike hypersurface τ = const. So K is not timelike on any open set. ∎

Programs are in `checks/returning/`. *A second proof* with another program (`vacuum_proof.py`; ball arithmetic, three equations with d as a parameter, C(0) changes its sign along the family) gives the same solutions. The method is that of `returning_large.md`.

*Instability (numerical only).* The eigenvalues of the monodromy matrix, in floating point, are 24.08, 23.51, 1, 1 and the inverses (P), 14.63, −13.75, 1, 1 and the inverses (R). So both seem to be unstable in two directions.

## Corollary (closed Lorentzian Einstein manifolds)
For every λ > 0 there are smooth, time orientable Lorentzian metrics on S³×S¹ with R_ab = λg_ab that are not of constant curvature, indeed not locally homogeneous.

*Proof.* The maps (τ,p) ↦ (τ+nT,p) are isometries of (0) and act freely and properly discontinuously. The quotient is S³×S¹ with a smooth metric, R_ab = 2g_ab, and ∂_τ gives a time orientation. (2/λ)g has R_ab = λ·(2/λ)g_ab. The Kretschmann invariant is not constant. ∎
 For constant curvature λ > 0 there is no closed example: closed implies complete (Klingler 1996), and complete ones are not closed (Calabi–Markus 1962). These two papers we have not read. The quotients contain closed timelike curves.

## What was known
Searched on 25 December 2026 with an AI system (17 web searches; MathSciNet and Google Scholar not searched): no proof of periodic vacuum solutions of Bianchi type IX with Λ > 0, no computed orbit, and neither an example nor a nonexistence theorem for closed Lorentzian Einstein 4-manifolds with λ > 0 and nonconstant curvature. This is a statement about what was searched. Close:
 - de Oliveira, Ozorio de Almeida, Damião Soares, Tonini, arXiv:gr-qc/0202047 (read by us): dust and Λ; a three-sphere of unstable bounded orbits near the static universe, argued from the linear approximation; one sentence says that the case without dust has the same structure of chaos. So the existence of such orbits has been suggested. We found no proof and no vacuum orbit there.
 - J. M. Heinzle, N. Röhr, C. Uggla, arXiv:gr-qc/0406072 (read by us): two equal axes, fluid and Λ. The objection of Heinzle et al., arXiv:gr-qc/0607139 (abstract only) concerns chaos that needs a continuation through singularities; the orbits here do not reach a singularity.
 - S. F. Bramberger, J.-L. Lehners, arXiv:1901.10198 (not read by us; reported by the AI system): vacuum Bianchi IX with Λ > 0, several bounces, numerical; for two equal axes a volume-like quantity is a polynomial of degree six in time, which already suggests Theorem R3.
