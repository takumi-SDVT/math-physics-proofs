# A periodic power series for a closed universe with Λ > 0 and a massless scalar

Takumi Ishii, 24 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed; the first nine orders are computed exactly by `checks/formal_series.py`. An AI system of another developer (Gemini, Google) rederived the proof and found the theorem correct; it named four small gaps, which are closed here. With a separate program that starts from the four-dimensional Ricci tensor it also reproduced orders 2 to 5.

This is a statement about formal power series. It does **not** give a solution of Einstein's equations. In fact the series diverges for every ε ≠ 0: `divergence_theorem.md`. Whether true periodic solutions exist is open.

## Set-up
Λ = 2, κφ_t² normalised so that the static universe has radius 1 and lapse 1. Use t = φ as time and choose x so that π_φ = √h ∂_nφ = q sin²x sinθ, with q constant (the conserved charge divided by its static value):

 ds² = −N²dt² + A²dx² + R²dΩ², N = AR²/(q sin²x), A = e^a, R = sin x·e^b.

With M = R(1 + R_t²/N² − R_x²/A² − ⅔R²) the equations are

 E1: R_tx = R_tN_x/N + R_xA_t/A;
 E3: (R_t/N)_t/N = R_xN_x/(A²N) − M/(2R²) − R/(2N²) + ⅔R;
 E2: H := M_x − R²R_x/N² = 0.

E1 is the momentum constraint, E2 the Hamiltonian constraint.

**E1–E3 are all of Einstein's equations.** Let S_ab = G_ab + 2g_ab − 2T_ab with φ = t, κ = 2. Then (`checks/check_components.py`, symbolic)
 S_tx = −(2/R)·E1, S_xx = −(2A²/R)·E3, R²R_x S_tt/N² = E2 − (2RR_t/N²)·E1, S_φφ = sin²θ S_θθ,
where Ei stands for left side minus right side, and the other components vanish. The scalar equation holds by the choice of x: √(−g) g^{tt}∂_tφ = −(AR²/N) sinθ = −q sin²x sinθ does not depend on t, so □φ = 0. Hence ∇^aS_ab = 0. If E1–E3 hold, then S_tx = S_xx = 0 and R_xS_tt = 0, and with S_tt = 0 the identity ∇^aS_ax = 0 becomes R_xS_θθ = 0. Here R_x = cos x·e^b(1 − 2(1−y)b_y) vanishes at the equator x = π/2. In the series ring this does no harm: cos x is not a zero divisor and the other factor is 1 + O(ε), a unit. So S_tt = S_θθ = 0 everywhere.

**Theorem.** There are unique formal series a = Σ_{n≥1} εⁿa_n, b = Σ_{n≥1} εⁿb_n, ω = 2 + Σ_{n≥1} ω_nεⁿ, q = 1 + Σ_{n≥1} q_nεⁿ which solve E1–E3, where a_n, b_n are polynomials with rational coefficients in cos ωt and y = cos²x, of degree ≤ n in cos ωt, with b_1 = (1+4y)cos ωt, a_1 = (12y−7)cos ωt, a = b at the poles y = 1, and the y¹-coefficient of the first harmonic of b_n equal to 0 for n ≥ 2. Moreover ω and q are even in ε, and a_n, b_n have the parity of n in cos ωt. The first terms are

 ω = 2 − (1991/25)ε² − (411829191/25000)ε⁴ − …, q = 1 − 10ε² − (62729/50)ε⁴ − ….

b_1 is the N = 3 mode of the static universe, in these coordinates.

## Proof
Write τ = ωt, s = sin x, c = cos x, z = s² = 1 − y. For f a function of y, f_x = −2cs f_y.

**Step 0. Two identities.** Assume E1. From N = AR²/(q s²), N_t/N = A_t/A + 2R_t/R. With K := M_t + R²R_t/N² one computes H_t = K_x: the difference is (R²R_x/N²)_t + (R²R_t/N²)_x, and by E1 it equals 2R²R_xN^{−2}(A_t/A − N_t/N + 2R_t/R) = 0. If also E3 holds, then K = 0: by E1, (R_x/A)_t = R_tN_x/(NA), so M_t = R_t[M/R + 2R((R_t/N)_t/N − R_xN_x/(A²N)) − (4/3)R²] = −R²R_t/N². So **E1 and E3 imply that H does not depend on t**, and E2 only has to be imposed for the time average.

**Step 1. The sources stay in the polynomial ring.** Suppose orders < n are done. Write k = 1 − 2z b_y and m = M/R = 1 + R_t²/N² − y e^{2(b−a)}k² − ⅔z e^{2b}. Since R_x = c e^b k and N_x/N = −2cs(a_y+2b_y),
 - E1 divided by c e^b reads k(b_t − a_t) = 2z b_ty − 2z b_t(a_y+2b_y);
 - E2 divided by c e^b reads k m − 2z m_y − k R²/N² = 0;
 - E3 divided by s contains m/z, and every other term is regular.
All coefficients are in ℚ[y]; nothing is divided by y, so the equator x = π/2 makes no trouble. The only possible pole is that of m/z at y = 1, where m = 1 − e^{2(b−a)}. As a_k = b_k at y = 1 for k < n, the lower orders contribute nothing to the order-n part of m at y = 1; it equals 2(a_n − b_n)(1). So the source has no pole, and the linear part has none once a_n(1) = b_n(1) is known. For the harmonics j ≥ 1 this follows from E1, which at z = 0 is b_t = a_t without further terms (every nonlinear term in E1 has a factor z or b_t − a_t). For j = 0 it is proved in step 3. So the order-n equations are linear equations for (a_n, b_n) with source polynomials in cos τ (times sin τ for E1) and y, of degree ≤ n in cos τ.

The two numbers that enter for the first time at order n ≥ 2 are q_n and W_{n−1}, the coefficient of ε^{n−1} in ω² (so W_0 = 4, and W_{n−1} = 4ω_{n−1} + products of lower ones). q_n multiplies a function independent of τ and W_{n−1} multiplies (b_1)_ττ, so they appear only in the harmonics j = 0 and j = 1. No parity is assumed in steps 2 and 3. (At n = 1 the average gives q_1 = 0 by step 3 with σ = 0.)

**Step 2. Harmonics cos jτ, j ≥ 1.** The linear part of E1 gives
 a_t = b_t + (s/c)b_tx + source, so a = b + (s/c)b_x + source = b − 2z b_y + source.
Insert into the linear part of E3. All terms (R_x − cA)/s cancel and what remains is
 b_tt = ℒb + source, ℒb = b_xx + (2+2c²)/(sc)·b_x + 4b = 4y(1−y)b_yy − (2+8y)b_y + 4b.
On ℚ[y], ℒyᵐ = −((2m+1)² − 5)yᵐ + (4m² − 6m)y^{m−1}. So ℒ is triangular with the distinct eigenvalues −(N²−5), N = 2m+1. On the j-th harmonic, at leading frequency ω = 2, we need −4j² − ℒ to be invertible. It fails only if 4j² = N² − 5, that is (N−2j)(N+2j) = 5, N = 3, j = 1. In that one case the unknown W_{n−1} enters with the source −W_{n−1}(b_1)_{ττ} = W_{n−1}b_1, which spans the kernel and is therefore not in the image, because the eigenvalue 0 of the triangular operator is simple. So W_{n−1}, and with it ω_{n−1}, is determined, and b_n is unique up to a multiple of b_1, fixed by the normalisation. Then a_n's harmonics follow from E1.

**Step 3. The time average, j = 0.** Now E1 is empty and E2, E3 are used. Put u = (R_x − cA)-part, u = c(b−a) + s b_x. The linear part of E2, divided by −2c, is
 (s u)_x = −s²q_n + σ, σ ∈ ℚ[y], σ(1) = 0.
(σ(1) = 0 because at y = 1 the divided equation E2 is m = 1 − e^{2(b−a)} = 0, to which lower orders contribute nothing.) A solution with u regular at both poles exists iff ∫_0^π(−s²q_n + σ)dx = 0, which fixes q_n. Then the right side is a trigonometric polynomial in cos 2kx, k ≥ 1, and s u = s c·P(y) with P ∈ ℚ[y]; P(1) = 0 because the right side vanishes at x = 0, so a = b at the poles. Insert a = b − 2z b_y − P into E3. The terms with P are [(2y−1)P − 2y(y−1)P_y]/(y−1) (up to sign), and P(1) = 0 is needed here a second time: P is divisible by y − 1, so they are polynomials. Then E3 becomes ℒb = source, and ℒ has no zero eigenvalue (N² ≠ 5). So b_n and a_n are determined.

**Step 4.** By steps 2 and 3, E1 and E3 hold to order n and the average of E2 holds to order n. By step 0, E2 holds to order n. (H = c e^b·(divided E2), and c does not depend on τ, so at order n the average of H vanishes when that of the divided equation does.) This proves existence and uniqueness, with no assumption on parity. The substitution ε → −ε, τ → τ + π leaves the equations, b_1, a_1 and the normalisations unchanged. By uniqueness it leaves the series unchanged, so ω and q are even in ε and a_n, b_n have the parity of n in cos τ. ∎

## Remarks
1. *The conserved charge does the work that was claimed to be impossible.* The only equation that could obstruct the series at second order is the average of the Hamiltonian constraint, and it fixes q_2 = −10. This is the point of the disagreement about the static universe (Losic–Unruh; Noh–Hwang–Barrow); see `constraint_and_numerics.md`.
2. *N = 3 is special.* For N = 5, ω² = 20 and 20j² = N'² − 5 has infinitely many solutions (N' = 5, j = 1; N' = 85, j = 19; …), so infinitely many conditions appear.
3. *Checks.* Orders 1–9 were computed in exact rational arithmetic; at every order the solution was unique and E1, E2, E3 vanished completely, not only on average. The separate collocation program (`checks/periodic_scalar_check.py`) gives the same ω at the same amplitude: 1.999681533694 at its ε = 0.002, both ways (its ε is normalised differently; the program converts). The program of the outside AI system, which we ran again, gives the same q_2, ω_2, q_4, ω_4 from the four-dimensional Ricci tensor, with all four equations zero through order 5; it is not included. (Up to order 8 the coefficients grow like about 15.5ⁿ and look as if the series had a radius of convergence near 0.06. This is misleading: it has none.)
4. *What is missing for a true solution.* 4j²ω²/4 − (N²−5) becomes small for large N and j once ω ≠ 2, and the equations are quasilinear. As the series diverges, a true solution cannot come from summing it. The locked light rays described in `constraint_and_numerics.md` stand in the way of the usual Nash–Moser scheme.
