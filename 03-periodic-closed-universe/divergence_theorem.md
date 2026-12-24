# The power series of the periodic closed universe does not converge

Takumi Ishii, 24 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed. An AI system of another developer (Gemini, Google) rederived every step and found the theorem correct. It asked for corrections in the wording of step 2 and for more precise statements; they are made here. Its own program, written from E1–E3, gives the same highest coefficients for n = 1 to 7. Lemma 0 was missing in the first public version, where the bound was used without proof; the same system has checked it too, also by solving the first orders without assuming the bound. Computer algebra: `checks/check_divergence.py`.

Notation and results of `formal_series_theorem.md` are used: Λ = 2, y = cos²x, z = 1 − y, C = cos ωt; a = Σεⁿa_n, b = Σεⁿb_n, ω² = 4 + O(ε²), q = 1 + O(ε²); a_n, b_n are polynomials in C and y of degree ≤ n in C and ≤ n in y; b_1 = (1+4y)C, a_1 = (12y−7)C. The series solves E1, E2, E3. The bound on the degree in C is part of the formal theorem. The bound on the degree in y is Lemma 0 below.

**Theorem.** For every r > 0 the numbers rⁿ·sup|b_n| (supremum over all t and x) are unbounded. So for every ε ≠ 0 the terms εⁿb_n are unbounded in the norm sup|·| over t and x, and the series for b does not converge uniformly.

**Consequence.** There is no family of periodic solutions with this expansion that depends analytically on ε near ε = 0, as a map into the bounded functions of (ωt, x). This does **not** exclude true solutions: a divergent series can still be asymptotic to solutions, or to approximate solutions.

## Proof

**0. The degree in y.** *Lemma 0.* a_n and b_n have degree ≤ n in y.

*Proof.* The formal theorem says that a_n and b_n are polynomials in C and y. Induction on n; n = 1 is clear. Let n ≥ 2. Write k = 1 − 2z b_y and m = M/R. By the induction hypothesis the orders below n contribute terms of degree ≤ n in y to the order-n part of E1 divided by c e^b, and terms of degree ≤ n+1 to E2 divided by c e^b and to E3 multiplied by 2R. (z∂_y does not raise the degree. The explicit factors y and z occur at most once more.) The new constants q_n and W_{n−1} multiply polynomials of degree ≤ 2 ≤ n+1.

*Harmonics cos jτ, j ≥ 1 (τ = ωt).* E1 gives a_n = b_n − 2z ∂_yb_n + g with g a polynomial of degree ≤ n. Inserted into the linear part of E3 this gives

 2z(∂_t²b_n − ℒb_n) + 4yz g_y + 2yg − 2zg + (degree ≤ n+1) = 0.

So the polynomial ∂_t²b_n − ℒb_n has degree ≤ n in y. On the harmonic j it is T_jb_n with T_j = −4j² − ℒ, and T_jy^d = ((2d+1)² − 5 − 4j²)y^d + lower terms. The bracket vanishes only for j = 1, d = 1. So if b_n had degree d > n ≥ 2 in this harmonic, T_jb_n would have degree d > n. Hence b_n has degree ≤ n, and then so has a_n.

*Time average.* Here a_n = b_n − 2z ∂_yb_n − P, where by E2 the polynomial (2y−1)P − 2yzP′ has degree ≤ n+1. It sends y^d to 2(d+1)y^{d+1} + lower terms, so deg P ≤ n. The rest is as before with g = −P and j = 0, where (2d+1)² − 5 never vanishes. ∎

**1. Highest coefficients.** Let 𝓡 be the ring of formal series f = Σ_{n≥0} εⁿf_n with f_n ∈ ℚ[C,y] of degree ≤ n in C and ≤ n in y. Let [f_n] be the coefficient of Cⁿyⁿ in f_n. Since degrees are bounded by n in each variable,

 π(f) = Σ (−1)ⁿ[f_n] wⁿ ∈ ℚ[[w]]

is a ring homomorphism, and it commutes with exponentials of series without constant term. Put θ = w d/dw. Then π(C∂_C f) = π(y∂_y f) = θπ(f), π(ω²) = 4, π(q) = 1. Put

 u = −π(b) = 4w + …, v = −π(a) = 12w + …, p = θu, r = θv, T = e^{4u}.

**2. The equations for u and v.** Write k = 1 − 2z b_y, m = M/R. Some terms have one power of y too many for 𝓡. So let 𝓡_1 be the set of formal series with f_n of degree ≤ n in C and ≤ n+1 in y, and π_1(f) = Σ(−1)ⁿ[Cⁿyⁿ⁺¹]f_n wⁿ. For f ∈ 𝓡_1 and g ∈ 𝓡:
 - π_1(g) = 0, π_1(yg) = π(g), π_1(zg) = −π(g), π_1(fg) = π_1(f)π(g);
 - π_1(z∂_y f) = −(θ+1)π_1(f), because y∂_y multiplies Cⁿyⁿ⁺¹ by n+1, not by n.

In 𝓡 itself: π(z b_y) = p, π(z a_y) = r, π(k) = 1 − 2p, π(ω²(1−C²)f_Cg_C) = −4θπ(f)θπ(g), π(ω²f_ττ) = −4θ²π(f). (Terms with fewer powers of C or y drop out.)

*E1*, divided by c e^b and by the common factor −ω sin τ, has degree ≤ n−1 in C. Multiplied by C it lies in 𝓡, and π gives (1−2p)(r−p) − 2θp − 2p(r+2p) = 0, which is (1).

*E2*, divided by c e^b, is k m − 2z m_y − z q²e^{−2a−2b}k = 0 with m ∈ 𝓡_1. With V = e^{2v},
 π_1(m) = e^{−2u}G, G = 4VTp² − V(1−2p)² + 2/3,
and π_1 of the equation is (1−2p)e^{−2u}G + 2(θ+1)(e^{−2u}G) + V e^{2u}(1−2p) = 0. Insert (1) for θp. A factor 1−2p splits off; it is a unit in ℚ[[w]], and what remains is (2).

*E3*, multiplied by 2R so that no 1/z is left, has all terms in 𝓡_1, and π_1 with (1) gives (3):

 (1) r(1−4p) = p + 2θp + 2p²,
 (2) V(4Tp² + 8Tpr + T − 20p² − 8pr + 8p − 3) + 2 = 0,
 (3) V(4Tp² + 8Tpr + 4Tp − 4Tr − T − 20p² − 8pr + 12p + 4r − 1) + 2 = 0.

**3. One scalar equation.** (3) − (2) is 2V(2p(1+T) + 2r(1−T) + 1 − T) = 0, and 2V is a unit. With δ = T − 1 this is

 δ r = p(2+δ) − δ/2.

Multiply (1) by δ and insert this:

 δ θp = p(1−4p) − (δ/4)(1 − 4p + 12p²).

With P = 4p this and the definition of T read

 (4) θδ = P(1+δ), δ θP = (P−δ)(1−P) − ¾δP².

**4. P as a series in δ.** δ = 16w + … has a nonzero linear term, so P = Σ_{k≥1} c_kδᵏ with uniquely determined c_k, and c_1 = 1 because P = 16w + …. By the first equation of (4), θP = P(1+δ)P′ with P′ = dP/dδ. So the second one becomes

 (5) P = δ + δ(1+δ)PP′ + ¾δP² + P(P−δ).

P(P−δ) has the coefficients of Σ c_ic_j δ^{i+j} with i ≥ 1, j ≥ 2. So (5) expresses c_{k+1} by c_1,…,c_k with nonnegative coefficients. (In P(P−δ) the largest index at order k+1 is k.) By induction all c_k ≥ 0. Keep only the term δPP′ = ½δ(P²)′: its coefficient of δ^{k+1} is ½(k+1) times the coefficient of δ^{k+1} in P², which is at least 2c_1c_k for k ≥ 2. Hence

 c_{k+1} ≥ (k+1)c_k for k ≥ 2, c_2 = 1, and so **c_k ≥ k!/2**.

So P has radius of convergence 0 as a series in δ.

**5. u diverges.** Suppose u = Σu_nwⁿ had positive radius of convergence. Then δ = e^{4u} − 1 and P = 4θu are analytic at w = 0, and δ′(0) = 16 ≠ 0. So w is an analytic function of δ, and P is an analytic function of δ. This contradicts step 4.

**6. Back to b_n.** u_n = ±[b_n]. Let S_n = sup|b_n| over C ∈ [−1,1], y ∈ [0,1]. For fixed y the coefficient of Cⁿ in a polynomial of degree ≤ n is at most 2^{n−1} times its supremum on [−1,1], and the coefficient of yⁿ of a polynomial of degree ≤ n is at most 2^{2n−1} times its supremum on [0,1] (Chebyshev). So |u_n| ≤ 2^{3n}S_n. If rⁿS_n were bounded for some r > 0, then |u_n| ≤ const·(8/r)ⁿ and u would converge, against step 5. ∎

## Remarks
1. *Checks.* `checks/check_divergence.py`: the passage from E1–E3 to (1)–(3) and to (4) symbolically; the numbers u_1,…,u_9 = 4, 96, 17536/3, 530432, 305731584/5, … computed from (4) agree with the highest coefficients of the nine orders computed by `formal_series.py`; c_k ≥ k!/2 for k ≤ 40.
2. *Where the divergence comes from.* A radial light ray crosses the sphere in the period of the mode and meets it always in the same phase. In (4) this is the degenerate linear part at δ = P = 0 (a saddle-node). This is an explanation, not a step of the proof.
3. *How fast the full series grows (numerical, not proved).* The numbers u_n grow roughly like n!·16ⁿ, up to a power of n. The sizes sup|b_n| are a different quantity. Orders up to 42, computed in high precision by a separate program that is not included here, grow like n!·(8/π)ⁿ up to a power of n. The number 8/π was expected beforehand from a heuristic computation with the two locked light rays (multipliers 1 ∓ 4πε, see `constraint_and_numerics.md`).
4. *Not shown.* Whether a smooth periodic solution exists for some small ε ≠ 0. The size e^{−π/(8|ε|)} suggested by remark 3 is what a generic obstruction would have; it is invisible at every order in ε.
5. *Earlier work.* That a formal series at a saddle-node of an ordinary differential equation diverges factorially is classical. For Λ < 0, periodic Einstein–scalar series are studied in M. Maliborski, A. Rostworowski, arXiv:1303.3186. Series in the amplitude that miss exponentially small obstructions are known for small breathers (H. Segur, M. D. Kruskal, Phys. Rev. Lett. 58 (1987) 747; not opened by us). A search made with an AI system found no earlier proof of divergence for a periodic solution of Einstein's equations by highest coefficients. MathSciNet and Google Scholar were not searched.
