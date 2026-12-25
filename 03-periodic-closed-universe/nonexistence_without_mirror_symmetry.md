# The mirror symmetry is not needed

Takumi Ishii, 25 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed by a human expert. Two AI systems read it step by step. In the first version Gemini (Google) found the statement and the structure right, but five gaps; they are repaired. Claude (Anthropic) found the second version correct; three short additions and some wording were changed after that. This is an addition to `nonexistence_theorem.md` ("NT" below; used: Sections 1, 2, Lemma 3) and `nonexistence_without_derivative_bound.md` ("S1"); it uses Lemma D of `circle_map_lemma.md`. Lemma 4 and Sections 4–7 of NT are used only through Theorem 1 of S1.

**Theorem 2.** For every modulus ϖ_0 there is ε_0 > 0 such that every solution as in Section 0 of NT (smooth, spherically symmetric on ℝ×S³, 2π/ω-periodic in t = φ), *not assumed to be symmetric under x → π−x*, with
 (H1′) |ω−2| + |q−1| + sup|b| ≤ ε_0,
 (H3″) |b(t,x_*) − b(t′,x_*)| ≤ ϖ_0(|t−t′|)·sup|b| for x_* = 0 and x_* = π
is the static universe.

By Theorem 1 of S1 it is enough to show that for small ε_0 the solution is symmetric. Suppose this fails for a sequence with ε_0 = 1/j. O(·), C: uniform in j.

## 1. Two centres
N: x = 0, S: x = π. s, σ: proper times there. A(s) = dφ/ds − 1 on N, B(σ) = dφ/dσ − 1 on S; periods T_N, T_S. A ray that leaves N at s arrives at S at f_1(s); a ray that leaves S at σ arrives at N at f_2(σ). Null coordinates of N: (u,v); of S: (U,V) (U = departure from S, V = arrival at S). The same point has V = f_1(u), v = f_2(U). As in Step 1 of S1 the fields near N (v−u ≤ 3.4) are the solution of the system (S) of NT for the data A, those near S for the data B; and sup|b| + |q−1| ≤ C max(sup|A|,sup|B|) =: Cσ_0, σ_0 → 0, σ_0 ≠ 0.
 Let 𝒞 be the curve J = r_uφ_v − r_vφ_u = 0. J only changes by a factor between the two systems, so 𝒞 is the same for both: v = g_A(u), V = g_B(U), where g_F(u) = u + π + … is determined by F as f was in NT. As there, J_v = ¼ + O(sup|F|) near g_F(u), so g_F(u), and r, φ−p(u), φ_u, φ_v at (u,g_F(u)), are Lipschitz functionals of F ∈ C⁰. (They are not C² functionals: J_v contains F(v).) At a point of 𝒞 r, φ agree, r_u = f_1′r_V, φ_u = f_1′φ_V, X_u = f_1′X_V and r_U = f_2′r_v, φ_U = f_2′φ_v, X_U = f_2′X_v. So, exactly as (8) in NT,
 (N) A(u) + f_1′(u)²B(f_1(u)) + Y^u[A](u,v) + f_1′²Y^v[B](U,V) = 0,
 (S) B(U) + f_2′(U)²A(f_2(U)) + Y^u[B](U,V) + f_2′²Y^v[A](u,v) = 0,
 (ρ) r[A](u,g_A(u)) = r[B](U,g_B(U)),
 (f) f_1′ = φ_u[A]/φ_V[B], f_2′ = φ_U[B]/φ_v[A], and as in S1, Step 2: f_1″ = f_1′(ϖ_u[A] − f_1′ϖ_V[B]), f_2″ likewise. The identity for f_1″ holds at every point (u,v) of the ray u where both systems are defined, not only on 𝒞, because the ray u = const is the ray V = const: φ_u = f_1′φ_V, and e^ϖdu dv is the same metric in both systems, so ϖ_u = f_1′ϖ_V + f_1″/f_1′. So f_i is in C², and f_i′ − 1 and f_i″ are O(σ_0): on 𝒞 the far fields differ from their static values by O(σ_0), and static ϖ_u, ϖ_V are 0.
 (f*) f_1‴ = O(X+σ_0), X := sup|A′|+sup|B′|, without A″, B″: differentiate the identity in u at fixed v, hence fixed U: f_1‴ = f_1″(ϖ_u − 2f_1′ϖ_V) + f_1′ϖ_uu[A] − f_1′³ϖ_VV[B], where ϖ_uu[A] = (D−∂_v)ϖ_u = dϖ_{u,A}[A′] − ϖ_uv[A] and ϖ_uv = 2H − 2φ_uφ_v = O(σ_0) (static value 0); so |f_1‴| ≤ C(X+σ_0). The same for f_2.

*Comparison of the times.* Let ι(u) = cu + c_0, c = T_S/T_N, B̂ = B∘ι, H = A − B̂, η = sup|H|. Let p_N, p_S be φ as function of s, σ. As ∮(1+A)ds = ∮(1+B)dσ, c = (1+mean A)/(1+mean B̂) = 1 + O(|H̄|), H̄ = mean of H. Choose c_0 such that p_N − p_S∘ι, which is T_N-periodic, has mean 0. Its derivative is H − (c−1)(1+B̂). The solution is symmetric if and only if H = 0: then c = 1, the data at both centres agree at equal values of φ, and Lemma 1 of NT applies. So η > 0.
 Put f̄_1 = ι^{−1}∘f_1, f̄_2 = f_2∘ι (maps N → N), T = T_N, θ = 2πu/T.

## 2. The limit
A/σ_0, B̂/σ_0 are equicontinuous by (H3″) (as in S1). Limits (A_∞,B_∞) ≠ 0 satisfy the linear static equations with period π. For E = A_∞+B_∞ we get 𝓛_πE = 0, so E has only the harmonics ±1. For O = A_∞−B_∞: the linear part of (N) − (S) is M_0O = 0 with
 (7) M_0 e^{iμu} = m_0(μ)e^{iμu}, m_0(μ) = 1 − e^{iμπ} + k̂^u(μ) − k̂^v(μ) = −2iμe^{iμπ/2}(sin(πν/2)/ν)(μ²+2)/(μ²+1), ν² = μ²+5
(from the formulas in the proof of Lemma 3 of NT). For μ = 2n ≠ 0 this is not 0, since ν = 2l would give (l−n)(l+n) = 5/4. For the mean use (ρ): the linear part of r at the zero of J̄ for data F = e^{iμs} is b(π/2) = e^{iμπ/2}sin(πν/2)/(ν(ν²−4)) (r̄ is stationary there), and for μ = 0 this is sin(√5π/2)/√5 = −0.1621 ≠ 0. So O = 0. After a translation of time
 (8) A = E_0 + Δ_A, B̂ = E_0 + Δ_B, E_0 = 15ε cos θ, Δ_A+Δ_B without harmonics ±1, Δ_{A,B} = o(ε), ε ~ σ_0; T − π = o(ε)
(the last as in S1, from the harmonic +1 of (N)+(S)), c − 1 = o(ε), and in C¹
 (9) f̄_i(u) = u + T + 2πε cos θ + o(ε), f̄_i″ = O(ε).

## 3. Variations of far fields
Let 0 < s < 1. For continuous G put ‖G‖_s = sup_{d(u,v)≤3.4}|v−u|^{s−1}|∫_u^vG|. If |G| ≤ m and G has a primitive bounded by p, then
 (10) ‖G‖_s ≤ 2m^{1−s}p^s.
**Lemma E.** Let Ξ[F](u,v) be a far field (Lemma 2 of NT) at *fixed* points u, v, |v−u| ≥ 1, or a function built holomorphically from far fields at the same fixed points, such as Y^u, Y^v, J. For small sup|F|
 |dΞ_F[G]| ≤ C_s‖G‖_s, |d²Ξ_F[G_1,G_2]| ≤ C‖G_1‖_{s_1}‖G_2‖_{s_2} if s_1+s_2 < 1 (C depends on s_1,s_2), ≤ C_s sup|G_1|·‖G_2‖_s, and ≤ C sup|G_1| sup|G_2|.
 *Moving end points.* If v = g_F(u), only the following is used: dg_F[G] = −dJ_F[G]/J_v at (u,g_F(u)), so |dg_F[G]| ≤ C_s‖G‖_s, and the same bound holds for the variation of Ξ[F](u,g_F(u)) if ∂_vΞ is bounded; this is so for Ξ = r, r_u, φ−p(u), φ_u, φ_v (φ_vv contains F(v)), and, if F′ is bounded, for all far fields. A second variation would contain F′(v) and G(v) and does not satisfy the bounds of Lemma E. If F is only continuous, then for f_i″ even the first one fails: the variation of the end point produces ϖ_vv, which for F = e^{iμs} grows like log μ. We use none of these; f_i‴ is estimated in (f*) by differentiation in u, not by a variation of F.
*Proof.* F enters (S) only through differences p(s)−p(s′), and δ(p(s)−p(s′)) = ∫G ≤ ‖G‖_s d^{1−s}. So the direct variations of φ_u, φ_v, (φ−p)/d are ≤ C‖G‖_sd^{−s}. The linearised Volterra system of Lemma 1 of NT is bounded in the norm sup d^s|·|: the average r^{−3}∫r²(·) maps d^{−s} to Cd^{−s}, and d^{−s} is integrable, also twice as in ϖ and once as in ϖ_u, Z_u, so a weight e^{−λd} gives a contraction. This is the proof of Lemma 2(iii) with s for ½. For the second variation the sources are products, ≤ Cd^{−s_1−s_2}, still integrable. The mixed bound is Cauchy's estimate in C⁰ for the holomorphic map F ↦ dΞ_F[G_2]. ∎
 Two rules of NT: D = ∂_u+∂_v acts as DΞ[F] = dΞ_F[F′], and the other derivative (∂_v on fields with index u, ∂_u on those with index v) is algebraic in far fields.
 G_ε = ∫ϱ(t)G(·+εt)dt with a fixed smooth ϱ ≥ 0 supported in [−1,1], ∫ϱ = 1. Then G−G_ε has a primitive ≤ ε sup|G|; G_ε′ has the primitive G_ε, |G_ε′| ≤ C min(ε^{−1}sup|G|, sup|G′|), |G_ε″| ≤ Cε^{−1}min(ε^{−1}sup|G|, sup|G′|).

## 4. A, B have derivatives O(ε)
**Proposition R.** sup|A′| + sup|B′| ≤ Cε, Δ_A + Δ_B = O(ε²), and H = O(ε^{7/4−τ}) for each τ > 0.
*Proof.* Let X = sup|A′|+sup|B′| (finite since the solution is smooth), M = sup|Δ_A′|+sup|Δ_B′|; X ≤ Cε + M.
 *(a) Order zero.* In (N), (S) replace B(f_1(u)) by B̂(u+T−…), that is B̂(f̄_1(u)) = B̂(u) + O(εX). All quadratic terms are O(ε²). The linear static operators act on E = Δ_A+Δ_B and H: 𝓛_TE = O(ε²+εM) (𝓛_TE_0 = O(|T−π|ε) = O(ε²) as well), so sup|Δ_A+Δ_B| ≤ C(ε²+εM). For H the operator is of order −1. Use the static kernels at v−u = T, so that e^{iμT} = 1 for all frequencies μ_n = 2πn/T:
 (11) M_TH(u) := ∫_0^Tκ(s)H(u+s)ds = O(ε²+εM), κ = (k^u−k^v)(T,·), κ(0) = k_0+o(1), κ(T) = −k_0+o(1), k_0 = −5π/4
(k^u(π,0) = k^v(π,π) = k_0, k^u(π,π) = k^v(π,0) = 0). Its multiplier is −2k_0(1+o(1))/(iμ_n) + O(n^{−2}), and for each fixed n ≠ 0 close to m_0(2n) ≠ 0. So it is ≥ c/|n|, and M_T^{−1}∘(primitive) is bounded in C⁰ on mean zero functions. From (ρ), whose static linear part has the mean −0.1621…·H̄, H̄ = O(ε²+εM). So the primitive 𝓗 of H − H̄ (mean 0) satisfies |𝓗| ≤ C(ε²+εM). Put σ_1 = ε²+εM.
 *(b) Order one.* Differentiate (N). With a = Δ_A′(u), z = f_1′³Δ_B^{S}′(f_1(u)) (Δ_B^S = Δ_B∘ι^{−1}, as function of σ):
 a + z = λ + n, λ′ = 2k_0a − k_0λ + q,
 |q| ≤ C(σ_1 + ε^{s}X + ε²), |n| ≤ C(ε^{1+s}X + ε³) for each s < 1.
 Here λ + n is what remains when a + z is subtracted from the differentiated equation (N), with the sign changed. It is the sum of the following parts, all in λ unless n is named.
 – *Static linear part* λ_1 = −(d/du)[∫_u^{g_A(u)}k^u(g_A−u,s−u)Δ_A ds + ∫_U^Vk^v(V−U,s−U)Δ_B^Sds]. By k^u(π,π) = k^v(π,0) = 0: λ_1 = k_0(Δ_A(u) − Δ_B^S(V)) + smooth integrals of Δ + O(ε sup|Δ|). All integrals of Δ_A, Δ_B with smooth kernels are, by parts, O(σ_1), because Δ_A = ½(E′+H), Δ_B = ½(E′−H) with E′ := Δ_A+Δ_B = O(σ_1), 𝓗 = O(σ_1), H̄ = O(σ_1). And Δ_B^S(V) = −Δ_A(u) + O(σ_1) by order zero. So λ_1 = 2k_0Δ_A(u) + O(σ_1). In λ_1′ there appear g_A″ and U″ (U as function of u, f_2(U) = g_A(u)). g_A′ = −J_u/J_v at (u,g_A(u)) contains far fields and the values A(u), A(g_A(u)). Its derivative in u is that of D plus (g_A′−1)∂_v. D gives variations of far fields in the direction A′ and the values A′(u), A′(g_A(u)), all O(X); ∂_v gives far fields and A′(g_A(u)), and has the factor g_A′−1 = O(ε). So g_A″ = O(X+ε), and U″ = O(X+ε) from f_2(U) = g_A(u), f_2″ = O(ε), without A″, B″, and they are multiplied by O(sup|Δ|) = o(ε). The pointwise values of Δ in λ_1′ are, at the static end points,
 [k_2^u(π,π) − k_2^u(π,0) − k_2^v(π,π) + k_2^v(π,0)]Δ_A(u) + O(σ_1) (k_2 = derivative in the second variable),
 and the bracket is 0: time reflection exchanges Y^u and Y^v, so k^v(d,d−τ) = k^u(d,τ). Hence λ_1′ = k_0(a−z) + O(σ_1).
 With z = λ + n − a this is λ_1′ = 2k_0a − k_0λ − k_0n + O(σ_1). The derivatives of the other parts of λ all belong to q.
 – *The part with E_0*: R(u) = E_0(u) + E_0^S(f_1(u)) + Y_1^u[E_0](u,g_A(u)) + Y_1^v[E_0^S](U,g_B(U)), E_0^S = E_0∘ι^{−1}, without the factor f_1′². It vanishes identically at the static end points with T = π, c = 1. So −R′ is O(ε²); it is a smooth function of u, f_1, g_A, U, f_1′, g_A′, U′, linear in E_0, and its derivative is O(ε²+εX), because f_1″ = O(ε), g_A″, U″ = O(X+ε). It goes to λ.
 – *The factor f_1′²*: −(d/du)[(f_1′²−1)(E_0^S(f_1) + Y_1^v[B](U,V))] − 2f_1′f_1″Δ_B^S(f_1). (The remaining part of (f_1′²B(f_1))′ is (E_0^S(f_1))′, contained in R′, and z.) It goes to λ as it is. Its derivative is O(ε²+εX), by (f*) and because (d/du)Y_1^v[B](U,V) contains only values B(U), B(V) and integrals of B.
 – *Nonlinear part* d/du Y_2^u[A](u,g_A) = dY_{2,A}[A′] + (g_A′−1)∂_vY_2; the last term is O(ε³), to n. dY_{2,A}[A′] = D(Y_2[A_ε]) + rest, all at the end points (u,g_A(u)); D(Y_2[A_ε]) goes to λ, the rest to n. As A_ε = O(ε), |A_ε′| ≤ C min(1,X), |A_ε″| ≤ Cε^{−1}min(1,X), (10) and dY_{2,F} = O(sup|F|) (Cauchy) give
 |D²Y_2[A_ε]| ≤ |d²Y[A_ε′,A_ε′]| + |dY_{2}[A_ε″]| ≤ C(ε^{s_1+s_2}min(1,X)^{2−s_1−s_2} + ε·ε^{s−1}min(1,X)) ≤ Cε^sX, s_1+s_2 = s;
 The derivative of D(Y_2[A_ε])(u,g_A(u)) is D²Y_2[A_ε] + (g_A′−1)D∂_vY_2[A_ε] = D²Y_2[A_ε] + O(ε² min(1,X)).
 rest = dY_{2,A}[(A−A_ε)′] + (dY_{2,A}−dY_{2,A_ε})[A_ε′] ≤ C(ε·ε^sX + ε min(1,X)·ε^s min(1,X)^{1−s}) ≤ Cε^{1+s}X.
 f_1′²Y_2^v[B](U,V) is treated in the same way with D = ∂_U+∂_V; the terms with f_1″ or U′−f_1′ are O(ε²)(1+min(1,X)) with derivative O(ε²+εX).
 In the same way for (S), with the same static kernels: b = Δ_B^S′: b + f_2′³a∘f_2 = λ_S + n_S, λ_S′ = 2k_0b − k_0λ_S + q_S. Compose with f_1: P = f_2∘f_1, λ̃ = f_1′³λ_S∘f_1:
 z + P′³a∘P = λ̃ + ñ, λ̃′ = 2k_0z − k_0λ̃ + O(|q_S|+ε(M+|n|)).
 Subtract, Λ = λ − λ̃, z = λ + n − a:
 a − P′³a∘P = Λ + n′, Λ′ = 4k_0a − 2k_0λ − k_0Λ + q′.
 Put W = Λ − 2λ. Then W′ = −k_0Λ + q″, q″ = q′ − 2q, |q″| ≤ C(σ_1+ε^sX+ε²). The mean of λ is O(εM+sup|n|), because ∫a = 0 and ∫f_1′³b(f_1)du = ∫bdσ + O(ε)M = O(ε)M; the mean of Λ is O(εM+sup|n′|); and |∫_{u_0}^{u}Λ| ≤ C(εM+sup|n′|) by the first equation (change of variables). So W = O(εM + sup|q″| + sup|n| + sup|n′|). As λ = ½(Λ−W),
 a − P′³a∘P = Λ + n′, Λ′ = 4k_0a − 2k_0Λ + q‴, |q‴| ≤ C(σ_1+ε^sX+ε²), |n′| ≤ C(ε^{1+s}X+ε³).
 By (9) h = P − 2T = u + 4πε(cos θ + o(1)) in C¹, h″ = O(ε). Lemma D with p = 3 (and the same for S) gives
 M ≤ Cε^{−1/2}(ε² + εM + ε^s(ε+M)).
 Take s > ½: M ≤ Cε^{s+1/2}. So X ≤ Cε, σ_1 ≤ Cε². Finally |H| ≤ |H̄| + C(sup|𝓗| sup|H′|)^{1/2} ≤ Cε^{1+s/2+1/4}, s → 1. ∎

## 5. The odd part
Now A′, B′ = O(ε) and η ≤ Cε^{8/5}, so η² ≤ Cε^{8/5}η. Subtract (S) at U = ι(u) from (N) at u. With h = f̄_1 − T, H(f̄_1) = H(h):
 (12) H − h′²H∘h = ℓ_c + n,
 ℓ_c(u) = −∫_u^{f̄_1(u)}(k^u−k^v)(f̄_1(u)−u, s−u)H(s)ds.
**Lemma F.** For each s < 1, n = n_1 + n_2 with |n_1| ≤ Cεη, |n_1′| ≤ Cε^sη, |n_2| ≤ C(ε^{1+s} + ε^{(3+s)/2} + ε^{8/5})η.
 *First, crude form: |n| ≤ Cεη.* n is made of: t_1 = (β²−α²)A(f̄_2), α = f_1′, β = f_2′∘ι; t_2 = α²(A(f̄_2)−A(f̄_1)); t_3: the difference of the nonlinear parts Y_2 for A and B; t_4: products of (α²−1) or (c−1) or a change of end points with Y or Y_1; terms O(η²) = O(ε^{8/5}η). As A′, B′ = O(ε), all functionals involved are Lipschitz in F ∈ C⁰ and in the end points, so α−β, f̄_1−f̄_2, the changes of end points and c−1 are O(η). As A, A′, B, B′, α−1 are O(ε), all is O(εη).
 *Second, H̄, 𝓗 and the second primitive.* (ρ) for A minus (ρ) for B: the nonlinear parts, and the changes of r between v = u+π and the true end points (r_v = O(ε) there), differ by O(εη); in the linear part B is replaced by B̂ at a cost O(εη), because B′ = O(ε) (Proposition R) and the times differ by O(η). So the static linear part of r, applied to H, is O(εη), and its mean gives H̄ = O(εη), hence c−1 = O(εη). Let 𝓗, 𝓗_2 be the periodic first and second primitives (mean 0) of H−H̄. By (12) M_TH = −ℓ_c + O(εη) = −(H−h′²H∘h) + O(εη). For ψ of bounded variation, ∫ψ(H−h′²H∘h)du = ∫H[ψ − h′(h^{−1})ψ∘h^{−1}]du = O(εη)(sup|ψ|+Var ψ). The function ψ with the Fourier coefficients (iμ_n)^{−2}/(multiplier of M_T) = −(2k_0iμ_n)^{−1}(1+o(1)) + O(n^{−2}) is of bounded variation, uniformly (a sawtooth plus a function in W^{1,2}). So 𝓗_2 = O(εη), and by interpolation 𝓗 = O(ε^{1/2}η).
 *Third.* As A′, B′ = O(ε), a shift of an argument by O(η) in A, B or in a far field on 𝒞 costs O(εη) (static far fields are constant along 𝒞). So
 α − β = (φ_uφ_v[A] − φ_uφ_v[B̂])/(φ_v[A]φ_v[B̂]) + O(εη), g_A − ĝ_B = ∫_0^1dg_{F_τ}[H]dτ + O(εη), F_τ = τA+(1−τ)B̂,
 and, with ū(u) defined by equality of φ on 𝒞 (ι(ū(u)) is the U of the point of 𝒞 on the ray u),
 ū(u) − u = (1+O(ε))[(p_N−p_S∘ι)(u) + ∫_0^1dΦ_{F_τ}[H]dτ] + O(εη), Φ[F](u) = (φ−p(u))(u,g_F(u)).
 – The term p_N−p_S∘ι = 𝓗 + O(εη) is O(ε^{1/2}η) with derivative O(η). Times a factor that is O(ε) with derivative O(ε) it is a term n_1.
 – In the integrals split H = H_ε + (H−H_ε). By Lemma E (first variation, moving end points allowed) and (10) the second part is O(ε^sη); times O(ε): n_2. The first part Z_1 is O(η). Its derivative: dg_{F_τ}[H_ε] = −dJ_{F_τ}[H_ε]/J_v. For the numerator, a variation of far fields at fixed (u,v), Lemma E gives |D dJ_{F_τ}[H_ε]| ≤ |dJ[H_ε′]| + |d²J[F_τ′,H_ε]| ≤ C(ε^{s−1}+ε)η, and |∂_vdJ_{F_τ}[H_ε]| ≤ Cη; the derivative of the denominator along (u,g_{F_τ}(u)) is O(ε), because F_τ′ = O(ε). The same for φ_uφ_v and Φ. So |Z_1′| ≤ C(ε^{s−1}+1)η.
 Multiplied by a factor that is O(ε) with derivative O(ε) (A(f̄_2), Y^v, ∂_vY, …), this gives t_1 and t_4 the stated form (the terms of t_4 with f̄_1−f̄_2 are treated as t_2). In t_3 = ∫(dY_{F_τ}−dY_0)[H]dτ the factor ε comes from Cauchy's estimate; the derivative of the part with H_ε is, as ‖H_ε′‖_s ≤ Cε^{s−1}η by (10) with m = Cε^{−1}η, p = η, (dY_{F_τ}−dY_0)[H_ε′] + d²Y[F_τ′,H_ε] + (g′−1)∂_v(…)[H_ε] + O(εη) = O(ε·ε^{s−1}η)+O(εη). The part (α²−1)Y_1^v[H] has the derivative O(εη).
 *t_2*: let g = f̄_1 − f̄_2. g′ = c^{−1}α − cβ = Γ_0[H] + O(ε‖H‖_s) + O(εη), Γ_0 the static linear functional, which commutes with translations. So g = Γ_0[𝓗] + O(εη) + const, and by Lemma E and (10) |Γ_0[𝓗]| ≤ C‖𝓗‖_s ≤ C(ε^{1/2}η)^{1−s}(εη)^s = Cε^{(1+s)/2}η. The constant is O(εη): f̄_1 = ĝ_B∘ū, f̄_2 = g_A∘ū^{−1}, where ĝ_B = ι^{−1}g_Bι. With δ = ū − u, δ′ = O(η), ū^{−1}(u) − u = −δ(u) + O(εη), we get g = ĝ_B − g_A + 2δ + O(εη). So g is, up to O(εη), a static linear functional of (H, p_N−p_S∘ι) that commutes with translations; p_N−p_S∘ι has mean 0 and H̄ = O(εη), so its mean is O(εη). Hence |t_2| ≤ C sup|A′||g| ≤ Cε^{(3+s)/2}η. ∎
 *The derivative of ℓ_c.* f̄_1−u = T+O(ε), f̄_1′ = 1+O(ε). By (11) and H(f̄_1) = H∘h = H − ℓ_c + O(εη)
 ℓ_c′ = κ(0)H(u) − κ(T)H(f̄_1(u)) + ∫_u^{f̄_1}κ_1(s−u)H ds + O(εη), κ_1 = κ′ + O(ε), κ(0) = −κ(T) = k_0(T) := k_0+O(|T−π|)
(time reflection: κ(T−τ) = −κ(τ), so also κ′(T) = κ′(0)).
By parts ∫κ_1H = (κ′(T)−κ′(0))𝓗(u) + O(sup|𝓗_2|+|H̄|+εη) = O(εη). So ℓ_c′ = 2k_0H − k_0ℓ_c + O(εη), as T−π = o(ε).
 *Conclusion.* ℓ = ℓ_c + n_1 satisfies H − h′²H∘h = ℓ + n_2, ℓ′ = 2k_0H − k_0ℓ + q, |q| ≤ C(ε+ε^s)η. Lemma D (p = 2, γ = 2π) gives
 η ≤ Cε^{−1/2}(ε^s + ε^{(1+s)/2} + ε^{3/5})η.
For s = ¾ (any s > ½ would do) the factor tends to 0. So η = 0 for large j, a contradiction. ∎

## Remarks
1. What is left as hypothesis: no arbitrarily short waves or steep fronts at the centres that carry a fixed part of the amplitude, frequency near 2, small amplitude, spherical symmetry. The first of these is weakened in `nonexistence_with_short_waves.md`: it is enough that the first oscillation carries a fixed part of the amplitude.
2. The weight d^s with s > ½ is what makes the loss ε^{−1/2} of Lemma D harmless.
3. Lemma D is used three times, always as an estimate for a function that is given: Δ_A′, Δ_B^S′ and H. No equation is solved, so it plays no role that (1) of Lemma D is not solvable for all right sides.
4. The hypothesis is made at both centres. Whether it is enough at one of them is not known.
5. `checks/mirror_multipliers.py` evaluates the multipliers of Section 2 numerically.
