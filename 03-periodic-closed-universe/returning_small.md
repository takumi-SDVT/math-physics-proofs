# Closed universes that return: small amplitude

Takumi Ishii, 25 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed by a human expert. An AI system of another developer (Gemini, Google) refereed the first version and found no fatal error; its corrections are included. Companion of `nonexistence_theorem.md` ("NT"). NT: near the static universe, spherically symmetric periodic solutions do not grow out of the N = 3 mode with bounded derivatives. Here: if the universe may expand differently in different directions, periodic solutions do exist.

## Setting
R_ab = 2g_ab + 2φ_aφ_b, □φ = 0 on ℝ×S³, S³ = SU(2) with left invariant forms σ_i, dσ_1 = −σ_2∧σ_3 (cyclic), and
 ds² = −dτ² + ¼Σ e^{2x_i(τ)}σ_i², φ = φ(τ).
Put v_i = x_i′, S = Σv_i, V = e^{x_1+x_2+x_3}, e_i = e^{2x_i}, Ric_1 = 2(e_1² − (e_2−e_3)²)/(e_1e_2e_3) (cyclic). The equations are
 (1) x_i″ = 2 − Sv_i − Ric_i, (2) φ′² = C := ½(ΣRic_i + S² − Σv_i²) − 2, (3) φ′V = const.
From (1) alone C′ = −2SC. So (V²C)′ = 0, and (1) with C > 0 at one time gives C > 0, and (2), (3) with the choice φ′ = +√C, as long as the solution exists. The static universe is x = 0, C = 1, φ = τ.
We say that a universe *returns* if the metric is periodic in τ and not static. **The field φ does not return:** φ′ = q/V > 0, so φ grows by a fixed amount in each period; φ′ is periodic.

**Theorem R1.** There are d_0 > 0 and three families of solutions of (1)–(3), analytic in d ∈ (0,d_0), that return:
 (L) x_1 = x_2 for all τ (axisymmetric), x_1(0) − x_3(0) = d;
 (P) x_1(0) − x_2(0) = d, and half a period later the axes 1 and 2 are exchanged;
 (R) x_1(0) − x_2(0) = x_1(0) − x_3(0) = 3d/2, and after a third of a period the three axes are permuted cyclically.
For d → 0 they converge to the static universe, and the periods converge to 2π/√8. For small d all of them are unstable: the monodromy matrix (derivative of the flow over one period) has a simple eigenvalue close to e^{4π/√8} ≈ 85. None of them is isometric to the static universe.

*Proof.* (1) is invariant under τ → −τ and under permutations of the axes. Let ρ be the time reversal combined with a permutation π of order ≤ 2. If at some time τ_0 the data satisfy x_{π(i)} = x_i, v_{π(i)} = −v_i, then x_{π(i)}(2τ_0−τ) = x_i(τ) for all τ, by uniqueness. We ask for such a condition at τ = 0 and at τ = h. Then the solution on [0,h] extends to all τ by applying the two reflections alternately. (For small data it exists on [0,h], because x = 0 is an equilibrium.)
 L: v = 0 at both times (π = id); period 2h. The set x_1 = x_2, v_1 = v_2 is invariant under (1), so x_1 = x_2 for all τ and two equations at h are enough.
 P: v = 0 at τ = 0 (π = id); x_1 = x_2, v_1+v_2 = 0, v_3 = 0 at τ = h (π = (12)). The composition is x_{π(i)}(τ+2h) = x_i(τ); period 4h.
 R: x_2 = x_3, v_1 = 0, v_2+v_3 = 0 at τ = 0 (π = (23)); the conditions of P at τ = h (π = (12)). The composition is a shift by 2h combined with a cyclic permutation; period 6h.
Initial data (d, s, … real):
 L: x = ((s+d)/3, (s+d)/3, (s−2d)/3), v = 0. Unknown s, h; two equations v_1 = v_3 = 0 at h.
 P: x = (s_1+d/2, s_1−d/2, s_2), v = 0. Unknown s_1, s_2, h; three equations.
 R: x = (s+d, s−d/2, s−d/2), v = (0,w,−w). Unknown s, w, h; three equations.
Put (s, s_1, s_2, w) = d·(ŝ, ŝ_1, ŝ_2, ŵ). The initial data are d times bounded data and x = 0 is an equilibrium, so the solution is an analytic function of (τ,ŝ,…,d) that vanishes for d = 0, hence d·X(τ; ŝ,…,d) with X analytic, also at d = 0. There X solves the linearised equation
 X_i″ = −8X_i + 4ΣX_j:
the sum Σ = ΣX_j satisfies Σ″ = 4Σ, the part b = X − Σ/3 satisfies b″ = −8b. Divide the equations at τ = h by d. At d = 0, with ω = √8, θ = ωh:
 L: b_1 = b_2 = ⅓cos ωτ, b_3 = −⅔cos ωτ. The equations say sin θ = 0 and Σ′(h) = 2ŝ sinh 2h = 0. Solution θ = π, ŝ = 0. The Jacobian determinant is −(16/3)sinh 2h ≠ 0.
 P: with c = ŝ_2 − ŝ_1, σ = 2ŝ_1 + ŝ_2: b = (½−c/3, −½−c/3, 2c/3)cos ωτ. The equations say cos θ = 0, c sin θ = 0, σ sinh 2h = 0. Solution θ = π/2, c = σ = 0; each equation has a nonzero derivative in its own variable.
 R: put W = ŵ/ω: b = (1,−½,−½)cos ωτ + W(0,1,−1)sin ωτ. The equations are (3/2)cos θ − W sin θ = 0, ½sin θ − W cos θ = 0, ŝ sinh 2h = 0. Solution θ = π/3, W = √3/2, ŝ = 0. The determinant of the first two in (θ,W) is up to sign (3/2 sin θ + W cos θ)cos θ + (½cos θ + W sin θ)sin θ = √3 ≠ 0.
By the implicit function theorem there are analytic solutions (ŝ,…,h)(d) for small d. As C is close to 1, φ′ > 0.
 *Not the static universe in other coordinates.* An isometry preserves R_ab − 2g_ab = 2φ_aφ_b, hence dφ up to sign and the level sets of φ. In the static universe these are round spheres; here they are the sets τ = const, and at τ = 0 the metric ¼Σe^{2x_i}σ_i² is not round, since the x_i(0) are not all equal.
 *Unstable.* The monodromy matrix M(d) = DΦ_{T(d)} at the initial point is continuous in d down to d = 0, where it is the time-2π/ω map of the linear equation with the simple eigenvalues e^{±4π/ω}, e^{4π/ω} = 85.02…, and the fourfold eigenvalue 1. ∎

`checks/returning/check_small_families.py` checks C′ = −2SC, the linear part and the three Jacobians.

## Numerical continuation (not a proof)
`bianchi9_map.py`, `bianchi9_vacuum.py`: L continues to all d tried (period → ∞). P and R reach φ′ = 0 at a finite amplitude; there the periodic universe contains no matter at all. See `returning_large.md` and `returning_vacuum.md`.

## What was known
1. The linear part (eigenvalues ±2, ±i√8 twice for p = ρ): Barrow–Yamamoto, arXiv:1108.3962, eq. (25) with γ = 2 (read by us).
2. Axisymmetric periodic orbits near the static universe: J. M. Heinzle, N. Röhr, C. Uggla, arXiv:gr-qc/0406072, Section 4 (read by us). By centre manifold reduction and a conserved energy they show that the centre manifold of the static solution is filled with periodic orbits, for perfect fluids with a barotropic equation of state and a cosmological constant (written for −1/3 < w < 1; p = ρ is the limiting case). So family L for small d is **not new in kind**.
3. Three different axes: de Oliveira, Ozorio de Almeida, Damião Soares, Tonini, arXiv:gr-qc/0202047 (read by us), dust and a cosmological constant. They describe a three-sphere of bounded orbits near the static solution, from the linear approximation and "by continuity"; dust equal to zero is mentioned as a limiting case. No proof of closed orbits and no closed orbit of the vacuum case is given there.
 So we do not claim Theorem R1 as new. Its use here is the contrast with NT and the starting point of the continuation.
4. Because the two imaginary pairs are equal, the usual Lyapunov centre theorem does not apply to P and R directly; the symmetric shooting above avoids it.
