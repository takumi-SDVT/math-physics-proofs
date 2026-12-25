# Short waves next to the first oscillation

Takumi Ishii, 25 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed by a human expert. One AI system (Claude, Anthropic) checked the first version step by step: no fatal error and no circular argument; four gaps and five remarks on the wording. They are repaired, and the repaired text was not read again. No second AI system of another developer has read it. This is an addition to `nonexistence_theorem.md` ("NT"), `nonexistence_without_derivative_bound.md` ("S1") and `nonexistence_without_mirror_symmetry.md` ("S2"; used: Sections 1–3, equation (11) with its multiplier in Section 4(a), the function ψ of Section 5, Theorem 2). It uses Lemma D of `circle_map_lemma.md`. Notation of S2.

**Theorem 3.** For every δ > 0 there is ε_0 > 0 such that every solution as in Section 0 of NT (smooth, spherically symmetric on ℝ×S³, 2π/ω-periodic in t = φ; no mirror symmetry) with
 (H1′) |ω−2| + |q−1| + sup|b| ≤ ε_0,
 (H4) |b̂_1| ≥ δ sup|b|, b̂_1 = (ω/2π)∮b(t,x_*)e^{−iωt}dt, for x_* = 0 or x_* = π
is the static universe.

No condition on short waves or on derivatives is made. In other words: near the static universe and with ω near 2, a returning universe, if there is one, contains the first oscillation (N = 3, frequency 2) only with a share of the amplitude that tends to 0. The other low harmonics have this property too (Step 1). What is left are oscillations made of short waves alone.
 Theorem 3 contains Theorem 2 of S2: under (H3″) the limits in Step 1 are uniform, so they are not 0, and (H4) holds with an absolute δ. The proof uses Theorem 2 at its end.

*Idea.* A wave that has frequency μ and size ε at the centre changes the slope f_i′ of the map of the rays only by O(ε/μ), and f_i by O(ε/μ²). So the first oscillation alone decides the map of the rays, h = u + 4πε(cos θ + o(1)), and this map has an attracting and a repelling fixed point. Lemma D then shows that the short waves have size o(ε). The equations for the averages gain because all errors are primitives of short waves.

## Step 1. Weak limits
Suppose the Theorem is false for δ. Then there is a sequence of nonstatic solutions with (H1′), ε_0 = 1/j, and (H4). Take A, B, ι, c, B̂, H, f̄_i, g_A, U, V from S2, Section 1; σ_0 = max(sup|A|,sup|B|) → 0, σ_0 ≠ 0; sup|b|+|q−1| ≤ Cσ_0. T = T_N → π, c → 1. After passing to a subsequence A/σ_0 → A_∞, B̂/σ_0 → B_∞ weakly* in L^∞ (as functions of θ).
 All linear parts of far fields are integrals of the data with bounded kernels that depend continuously on the end points, so divided by σ_0 they converge uniformly to those of the limits. In (N) the term f_1′²B(f_1(u)) = f_1′²B̂(f̄_1(u)) converges weakly to B_∞(u+π) = B_∞(u): for smooth ψ substitute w = f̄_1(u), and f̄_1 → u+π in C¹. The nonlinear parts are O(σ_0²). So (A_∞,B_∞) satisfies the static linear equations with period π in the sense of distributions, and Section 2 of S2, which looks at each harmonic separately, gives A_∞ = B_∞ with the harmonics ±1 only. For the mean of A_∞−B_∞, which (N)−(S) does not see because m_0(0) = 0, divide (ρ) by σ_0 as well: r̄ is stationary at v = u+π, so the limit is r_1[A_∞−B_∞] = 0, and the mean has the factor −0.162… ≠ 0.
 *The charge:* q−1 = o(σ_0). Indeed qπ/2 is the sum of the charges on the two sides of a point of 𝒞. Its linear part is a weakly continuous linear functional of (A,B̂) that commutes with translations, and it does not depend on u. The limits have only the harmonics ±1, so after division by σ_0 it tends to 0.
 *The limits are not 0.* A = qe^{−3b} − 1 with b taken at x = 0 and t = φ. So σ_0 ≤ C(|q−1|+sup|b|) ≤ C sup|b| + o(σ_0), σ_0 ≤ C sup|b|. The first harmonics in t and in s·2π/(ωT) differ by O(σ_0²), since the two variables differ by O(σ_0). So by (H4) the first harmonic of A (or of B) is ≥ 3δ sup|b| − O(σ_0²) ≥ cδσ_0.
 Translate time and define ε > 0 such that, with θ = 2πu/T,
 (1) A = E_0+Δ_A, B̂ = E_0+Δ_B, E_0 = 15ε cos θ, and Δ_A+Δ_B has no harmonics ±1.
Then cδσ_0 ≤ ε ≤ Cσ_0. From now on constants may depend on δ. |Δ_A|, |Δ_B| ≤ Cε, and Δ_A/ε, Δ_B/ε → 0 weakly. So integrals of Δ_A, Δ_B over intervals of bounded length are o(ε), uniformly, and by (10) of S2 ‖Δ_A‖_s, ‖Δ_B‖_s = o(ε) for each s < 1. In particular H̄ = o(ε), c−1 = o(ε), and p_N − p_S∘ι, a primitive of H−(c−1)(1+B̂) with mean 0, is o(ε).

*The rays.* By (7′) of NT and Lemma E of S2, g_A and f_i′ are, up to O(ε²), their linear parts, and the linear parts of Δ_A, Δ_B are O(‖Δ_A‖_s+‖Δ_B‖_s) = o(ε). They contain no pointwise values of Δ. For f_i itself we need ū (S2, Section 5: ι(ū(u)) is the U of the point of 𝒞 on the ray u; f̄_1 = ĝ_B∘ū). No bound for A′, B′ is known here, so we do not use the formula given there. Equality of φ on 𝒞 says, with Φ[F](u) = (φ−p(u))(u,g_F(u)),
 p_S∘ι(ū) − p_S∘ι(u) = (p_N−p_S∘ι)(u) + Φ[A](u) − Φ[B](ι(ū)).
The left side is (1+O(ε))(ū−u). Φ[E_0] has the Lipschitz constant O(ε), and Φ[A]−Φ[E_0] and Φ[B]∘ι−Φ[E_0] are o(ε) by Lemma E and c−1 = o(ε). So ū−u = o(ε)+O(ε|ū−u|), that is ū−u = o(ε). With g_A′ = −J_u/J_v = 1+O(ε)
 (2) f̄_i = u + π + 2πε cos θ + o(ε), f̄_i′ = 1 − (4π²ε/T) sin θ + o(ε), f̄_i″ = O(ε), g_A = u+π+O(ε), ι^{−1}(U) = u+O(ε), the last two also in C¹.

*The period:* T − π = o(ε). Add (N) at u and (S) at ι(u), multiply by ψ = e^{−iθ} and integrate over a period. (i) ∮ψf_1′²B̂(f̄_1)du = c²∮B̂(w)(ψf̄_1′)(f̄_1^{−1}(w))dw. By (2) (ψf̄_1′)∘f̄_1^{−1} = ψ(w−π) + ε·(fixed trigonometric polynomial) + o(ε). So the integral is ∮B̂(w)ψ(w−π)dw + (bilinear in E_0) + o(ε²); here ∮Δ_B·ε·(trigonometric polynomial) = o(ε²) by weak convergence. (ii) The linear parts Y_1^u, Y_1^v at the true end points instead of (u,u+π): for E_0 this gives a term bilinear in E_0 and o(ε²). For Δ the end point v = u+π+O(ε) enters through ∫_{u+π}^{v}k(…)Δ, and in the kernels. The mean Δ̄ = o(ε) contributes only Δ̄·O(ε) = o(ε²). With the periodic primitive 𝒟 = o(ε) of Δ−Δ̄, ∮ψ(u)[𝒟(v(u))−𝒟(u+π)]du = ∮𝒟·(O(ε)) = o(ε²) after substitution, because v(u) = u+π+O(ε) in C¹; the change of the kernels gives O(ε)·o(ε). (iii) Y_2[A] − Y_2[E_0] = O(ε‖Δ_A‖_s) = o(ε²) at fixed end points, and Y_2 ∈ C^{1/2} with norm O(ε²), so a change of the end points by O(ε) costs O(ε^{5/2}). Y_2[E_0] is quadratic in E_0 up to O(ε³). (iv) (f_1′²−1)Y_1^v[B] is a product of two terms O(ε) that are equal to their parts with E_0 up to o(ε). Together
 2e^{iμπ/2}cos(½π√(μ²+5))·15ε + 𝓑(E_0,E_0)_1 = o(ε²), μ = 2π/T,
where 𝓑 is translation invariant and bilinear, so 𝓑(E_0,E_0) has only the harmonics 0, ±2. As the derivative of the cosine at μ = 2 is not 0, T−π = o(ε). ∎ So (2) holds with T in place of π, and P = f_2∘f_1 satisfies
 (3) h := P − 2T_N = u + 4πε(cos θ+o(1)) in C¹, |h″| ≤ Cε.

## Step 2. Primitives
For periodic G let Ḡ be its mean; the primitives below are periodic with mean 0. Let E′ = Δ_A+Δ_B, 𝓔 the primitive of E′−Ē′, 𝓗, 𝓗_2 the first and second primitive of H−H̄ (H = Δ_A−Δ_B).
 (4) Ē′, 𝓔, H̄, 𝓗_2 = O(ε²).
*Proof.* Let ψ be T-periodic and of bounded variation, |ψ|_* = sup|ψ|+Var ψ. As in (i) (with c−1 = O(|H̄|) = O(ε)), and since ∮|ψ(f̄_1^{−1}(w))−ψ(w−T)|dw ≤ Cε Var ψ,
 ∮ψf_1′²B̂(f̄_1)du = ∮ψB̂ du + O(ε²)|ψ|_*, similarly for A(f̄_2).
The linear parts Y_1 are smooth integrals of A or B over [u,g_A(u)], [U,V]; replacing the end points by u, u+T (and B by B̂) costs O(ε)·O(ε). So
 ∮ψ𝓛_T(A+B̂) = O(ε²)|ψ|_*, ∮ψM_TH = O(ε²)|ψ|_*, with M_T as in (11) of S2; in the difference (N)−(S) the terms A+B̂−B̂−A cancel.
𝓛_TE_0 = O(|T−π|ε) = o(ε²). So ∮ψ𝓛_TE′ = O(ε²)|ψ|_*. 1/(2+k̂(μ_n)) = ½+O(1/n) for n ≠ ±1. Let ψ have the Fourier coefficients of a sawtooth (∼1/n), n ≠ 0, ±1, translated and divided by the multiplier of 𝓛_T: ψ is ½ of a sawtooth plus a function in W^{1,2}, so |ψ|_* ≤ C, and the left side is 𝓔(u_0) (E′ has no harmonics ±1). ψ = 1 gives Ē′, as 2+k̂(0) ≠ 0. For 𝓗_2 use the function ψ of S2, Section 5, Second. For H̄: (ρ) says that the linear parts of r for A and B̂ at (u,u+T) differ by O(ε²) (r̄ is stationary at v = u+π, and the rest is quadratic or a change of end points of an integral); its mean is −0.162…·H̄. ∎
 Let 𝒜 = ½(𝓔+𝓗) be the primitive of Δ_A−Δ̄_A; Δ̄_A = O(ε²). As P(u) = u+2T+O(ε) and |Δ_A| ≤ Cε, 𝒜(P(u))−𝒜(u) = O(ε²).

## Step 3. The equation for Δ_A
Fix s ∈ (½,1). Put a = Δ_A(u), Δ_B^S = Δ_B∘ι^{−1}, z = f_1′²Δ_B^S(f_1(u)). Then (N) reads a + z = λ + n, where −λ−n is the sum of
 – [∫_u^{g_A}k^u(g_A−u,s−u)Δ_A ds + ∫_U^Vk^v(V−U,s−U)Δ_B^S ds] =: −λ_1;
 – R_0 = E_0(u) + E_0^S(f_1(u)) + Y_1^u[E_0](u,g_A) + Y_1^v[E_0^S](U,V). It vanishes at the static end points for T = π, c = 1, so by (2) R_0, R_0′ = O(ε²);
 – (f_1′²−1)(E_0^S(f_1)+Y_1^v[B](U,V)) = O(ε²). Its derivative is O(ε²), because f_1″ = O(ε) and (Y_1^v[B](U,V))′ contains only values and integrals of B;
 – Y_2^u[A](u,g_A) + f_1′²Y_2^v[B](U,V). With the mean A_ε of S2, Section 3: ‖A−A_ε‖_s ≤ Cε^{1−s}(ε²)^s = Cε^{1+s}, so Y_2[A]−Y_2[A_ε] = O(ε·ε^{1+s}); this is put into n. |A_ε′| ≤ C, with the primitive A_ε = O(ε), so ‖A_ε′‖_s ≤ Cε^s, and the derivative of Y_2^u[A_ε](u,g_A(u)), dY_{2,A_ε}[A_ε′] + (g_A′−1)∂_vY_2, is O(ε·ε^s)+O(ε³). The same for B.
 So |n| ≤ Cε^{2+s}, and λ ∈ C¹, λ = O(ε), λ′ = λ_1′ + O(ε^{1+s}). As k^u(π,π) = k^v(π,0) = 0, k^u(π,0) = k^v(π,π) = k_0,
 λ_1′ = k_0(Δ_A(u) − Δ_B^S(f_1(u))) + J + O(ε²), J = ∫_0^π[k_2^u(π,s)Δ_A(u+s) + k_2^v(π,s)Δ_B(u+s)]ds,
 k_2 = derivative in the second variable (changes of the end points and of the factors f_1′, g_A′, U′ cost O(ε)·sup|Δ|). J = ½∫(k_2^u+k_2^v)E′ + ½∫κ′H, κ = (k^u−k^v)(π,·). By parts and (4) the first integral is O(ε²), and the second one is ½[κ′(π)−κ′(0)]𝓗(u) + O(ε²): the integral ∫κ″𝓗 is again integrated by parts, and 𝓗(u+π) = 𝓗(u)+O(|T−π|ε) = 𝓗(u)+o(ε²). By time reflection κ(π−s) = −κ(s), so κ′(π) = κ′(0). Hence J = O(ε²). With Δ_B^S(f_1) = z + O(ε²) and z = λ+n−a:
 (5) a + z = λ + n, λ′ = 2k_0a − k_0λ + q, |q| ≤ Cε^{1+s}, |n| ≤ Cε^{2+s}.
In the same way (S) gives for b = Δ_B^S: b + f_2′²a∘f_2 = λ_S+n_S, λ_S′ = 2k_0b − k_0λ_S + q_S. Compose with f_1 and multiply by f_1′²; λ̃ = f_1′²λ_S∘f_1:
 z + P′²a∘P = λ̃ + ñ, λ̃′ = 2k_0z − k_0λ̃ + O(ε^{1+s})
(the term 2f_1′f_1″λ_S∘f_1 is O(ε²), as λ_S = O(ε)).
Subtract; Λ = λ−λ̃, n′ = n−ñ:
 a − P′²a∘P = Λ + n′, Λ′ = 4k_0a − 2k_0λ − k_0Λ + O(ε^{1+s}).
W = Λ−2λ satisfies W′ = −k_0Λ + O(ε^{1+s}). By the first equation ∫_{u_0}^uΛ = ∫_{u_0}^ua − ∫_{P(u_0)}^{P(u)}P′(P^{−1}(w))a(w)dw + O(ε^{2+s}). As (P′−1)a = O(ε²) and ā = O(ε²), this is [𝒜−𝒜∘P]_{u_0}^u + O(ε²) = O(ε²). The means of λ = a+z−n and Λ are O(ε²), since ā, b̄ = O(ε²) and ∮f_1′²b(f_1)du = ∮b dσ+O(ε²). So W = O(ε^{1+s}), λ = ½(Λ−W), and
 (6) a − P′²a∘P = Λ + n′, Λ′ = 4k_0a − 2k_0Λ + q′, |q′| ≤ Cε^{1+s}, |n′| ≤ Cε^{2+s}.
Lemma D with p = 2, k = 2k_0, c_1 = −2k_0, γ = 4π and h from (3) gives
 sup|Δ_A| ≤ Cε^{−1/2}(ε^{1+s}+ε^{1+s}) ≤ Cε^{s+1/2},
which is o(ε). (Lemma D is about a family in ε: pass to a subsequence with decreasing ε_j; the o(1) in (3) then has a common bound η(ε_j) → 0.) The same holds for Δ_B, with the roles of N and S exchanged and the map f̄_1∘f̄_2−2T, which also has the form (3).

## Step 4. End
So A/ε − 15cos θ and B̂/ε − 15cos θ tend to 0 uniformly. As b = ⅓log q − ⅓log(1+A) at x = 0 (with B at x = π), b(t,x_*) = −5ε cos θ + o(ε) uniformly, x_* = 0, π, and sup|b| ≥ cε. So the functions b(·,x_*)/sup|b| differ by o(1), uniformly, from functions with a common Lipschitz constant, and each of them is uniformly continuous. As in the proof of the Corollary in S1 the supremum of their moduli over j is a modulus ϖ_0, and (H3″) holds for all j. Theorem 2 of S2 says that the solutions are static for large j. This is a contradiction. ∎

## Remarks
1. The gain over S2 is that smallness of Δ_A is never used before it is proved; only |Δ_A| ≤ Cε and the smallness of its primitives. Lemma D loses ε^{−1/2}; the right sides are smaller than ε by the factor ε^s, s > ½.
2. *What is left.* Sequences with b̂_1 = o(sup|b|). By Step 1 then every fixed harmonic of b(·,x_*)/sup|b| tends to 0: the motion at the centres consists of short waves. Candidates are the oscillations with large N, frequency √(N²−5): √(N²−5)/ω is an integer n for ω = 2−5/N²+… if N = 2n, and for ω ≈ 2±2/N if N = 2n±1. Their rays are not locked by the argument above. Whether they lead to returning universes is open.
3. For fixed N ≥ 4 the number √(N²−5) is irrational, and (H1′) with ω near 2 excludes these oscillations. They are the case "another frequency".
