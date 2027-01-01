# Universes whose metric returns: the oscillations N = 7, 9, 11, 13, 15, 17, 19

Takumi Ishii, 27 December 2026. Written with AI systems; the README of this repository says who did what. This is an addition to `returning_spherical.md` ("RS"), which treats N = 5; it lists every place where N enters and what replaces it. Status: proof on paper with exact rational arithmetic, not refereed by a human expert. Refereed twice by an AI system (GPT, OpenAI). The verdict on the first version was "proved after repair", on the second "proved", if RS, the table of Section 2 and the computed facts of Section 3 are taken as given. The first reading had the full text of RS and compared it section by section with the list in Section 1; the second had only the parts of RS that are used in Section 4, and neither ran the programs; the text below differs from the second version only by explanations of wording and by the remark in Section 5. The numbers of Section 3 and the first members of ℛ_N were computed twice, with separate programs by two AI systems (Claude, Anthropic; Gemini, Google).

## 0. Statement
Equations and conventions as in RS. For odd N ≥ 5 put W_0 = N²−5, ω_0 = √W_0, T_0 = 2π/ω_0, α_0 = πω_0, and let p_N(c) be the polynomial ψ+cot x ψ_x, ψ = sin Nx/sin x, c = cos x; p_N(1) = N(4−N²)/3.

**Theorem.** Let N ∈ {5, 7, 9, 11, 13, 15, 17, 19}. There is a set 𝓢 ⊂ (0,a_*) with density 1 at 0 such that for each a ∈ 𝓢 there is a real analytic, spherically symmetric solution on ℝ×S³, symmetric under exchange of the two centres, with: (i) the metric is not static and is invariant under an isometry that moves the centres to their future by the proper time T(a) = T_0+O(a²); (ii) the scalar field does not return: φ grows by a constant P(a) = T_0+O(a²) in each period; (iii) in the gauge t = φ, R = sin x·e^b, b = −(a/3)(p_N(cos x)/p_N(1))cos ωt+O(a²), ω = 2π/P, ω² = W_0+O(a²).

The proof works for each odd N ≥ 5 for which the computed facts of Section 3 and the following three conditions hold. For a given N this is a finite computation; the tables below do it for eight N and say nothing about others. Let ℛ_N = {k ≥ 2: W_0k²+5 is a square} = {r_1 < r_2 < …}.
 (A) α_2 ≠ 0, where α = α_0+α_2ε²+… is the rotation angle of the formal solution.
 (B) r_i ≥ 19·10^{i−1} for i ≥ 2; two members of ℛ_N∪{1} have distance ≥ 10, and two members of ℛ_N have distance ≥ 129; and r_1 ≥ 19 (N = 7, where r_1 = 11, is treated in Section 4).
 (C) R_N(k²) ≠ W_2 for all k ∈ ℛ_N, R_N the rational function of Section 3, W_2 = W_2(N) the second-order coefficient of ω².

## 1. What does not depend on N, and what is replaced
Constants may depend on N.
 (a) W_0 is not a square, since (N−1)² < W_0 < N² for N > 3. So α_0/2π = ω_0/2 is a quadratic irrational, |e^{ilα_0}−1| ≥ c_0/|l|.
 (b) By RS 1.5 the static divisors are |D_k⁰| = 2|cos(½π√(W_0k²+5))|. N² ≡ 1 mod 8, so W_0 ≡ 4 mod 8. If W_0k²+5 = n², then k is odd and n is odd (for even k it is ≡ 5 mod 8). If n is odd and n² ≠ W_0k²+5, the difference is divisible by 4. So D_k⁰ = 0 iff k ∈ ℛ_N∪{1}, and |D_k⁰| ≥ c_0/⟨k⟩ otherwise, also for k = 0. ∂_TD_1⁰ ≠ 0, since sin(Nπ/2) ≠ 0.
 (c) p_N is even in c for odd N. So the oscillation is symmetric under x → π−x, and one function F describes both centres.
 (d) k±1, k±2 ∉ ℛ_N∪{1} for k ∈ ℛ_N, by (B).
 *Section by section.*
| RS | what enters |
|---|---|
| 1, 2 | nothing. (In Section 2 the letter W_0 is an auxiliary function, not N²−5.) In 1.5 μ = kω_0. |
| 3 | T_0 = 2π/ω_0, α_0 = πω_0, and λα_0 = π at T_0. ∂_ζJ = λ/4 ≠ 0 at the static solution. |
| 4 | nothing (the N in Section 4 is the size of the matrix). |
| 5.1 | replaced by (a), (b) and Section 2. |
| 5.2, 5.3 | D_k⁰ ≠ 0 for 2 ≤ k ≤ 18: true if r_1 ≥ 19. For N = 7 see Section 4. |
| 5.4, 6.2 | k±1, k±2 ∉ ℛ_N∪{1}. For N = 7 the coupling widths of higher order are in 4.4. |
| 6 | Section 3 below. |
| 7.1 | m_n = 1+⌊log_{10}(N_n/19)⌋ ≥ #(ℛ_N∩[1,N_n]): if this number is q ≥ 2, then 19·10^{q−1} ≤ r_q ≤ N_n by (B); if q ≤ 1 it follows from N_n ≥ 125. |
| 7.2 | (A) for low k ≥ k_*, (C) for the finitely many k < k_*, (a) for (D). The distance g of two low elements of Σ: as s ≥ Λ/8−1, e^{−sg/2} ≤ (e⁸η)^{g/16} ≤ (e⁸η)⁸ for g ≥ 129, far below c_3|d_k| ≥ cη². If N_n < r_1 and η is small enough (r_1 < c_2/2η), then Σ is empty, Φ = 1, and the factor η^{−1} in δT is within the budget, since r_n−0.02x_n = 2m_n+0.08x_n+0.1 > 1. |
| 7.3–7.5, 8 | only α_2 ≠ 0, not its sign or size (a small S_N makes η_0 small). |
| 9.1–9.3, 9.5 | nothing. |
| 9.4(iii) | ν = N at k = 1, so (a,b) is a multiple of the pair from ψ = sin Nx/sin x, and b = −(a/3)cos ωt at the centre. Near the centre ψ = N−N(N²−1)x²/6+…, which gives p_N(1) = N(4−N²)/3. |
| 9.6 | nothing (with the ideal of Section 4 for N = 7: i ≤ 10 instead of i ≤ 18). |

## 2. The sets ℛ_N
Let (A,B) be the smallest positive solution of A²−W_0B² = 1. Every solution of n²−W_0k² = 5 is ±(n_0+k_0ω_0)(A+Bω_0)^i with i ∈ ℤ and |k_0| ≤ √(5(A+1)/(2W_0)). A search in this range gives only (n_0,k_0) = (N,±1) (for N = 5, 15 the two are in the same class). So the numbers k in one class satisfy k_{i+1} = 2A k_i−k_{i−1}, and with the first members
| N | (A,B) | ℛ_N |
|---|---|---|
| 5 | (9,2) | 19, 341, 6119, … |
| 7 | (199,30) | 11, 409, 4379, 162781, … |
| 9 | (57799,6630) | 1871, 117469, 216283859, … |
| 11 | (9801,910) | 209, 19811, 4096819, … |
| 13 | (2049,160) | 31, 4129, 127039, … |
| 15 | (89,6) | 179, 31861, 5671079, … |
| 17 | (24220799,1437240) | 212281, 48653879, … |
| 19 | (500001,26500) | 3499, 1003501, 3499006999, … |
*Proof of (B), except r_1 = 11 for N = 7.* In one class (N = 5, 15) r_{i+1} = 2A r_i−r_{i−1} ≥ (2A−1)r_i with 2A−1 ≥ 17. With two classes there are, by the symmetry k → −k, two sequences of positive k, one starting with 1 and one with −1; from one positive member to the next each grows by a factor ≥ 2A−1 ≥ 397 (for the first members after ±1, NB+A and NB−A, nothing is claimed here). Of r_i, r_{i+1}, r_{i+2} two are in the same sequence, so r_{i+2} ≥ 397r_i. As r_2 ≥ 190 and r_3 ≥ 1900 by the table (N = 17: r_3 > r_2), the first part of (B) follows by steps of two.
 *Distances.* Let k < l be positive with n_k² = W_0k²+5, n_l² = W_0l²+5. Then (n_kl)²−(n_lk)² = 5(l²−k²), so
 1 ≤ n_kl−n_lk = 5(l²−k²)/(n_kl+n_lk) < (5/2ω_0)(l/k−k/l),
 hence l/k > (ω_0+√(ω_0²+25))/5 > (ω_0+N)/5, which is > 1.89 for N = 5, > 2.72 for N ≥ 7 and > 5.1 for N ≥ 13. The distances in the table are ≥ 322. For the later ones l−k > 0.89·341 for N = 5, > 1.72·409 for N = 7, and l−k > 1.72k with k ≥ 209 for N = 9, 11, > 4.1·4129 for N = 13, > 4.1·179 for N ≥ 15. So all distances in ℛ_N are ≥ 129, and r_1−1 ≥ 10. ∎

## 3. Conditions (A) and (C)
RS Section 6 holds word for word with these replacements.
 – 6.1: ω² = W_0+β²W_2+…; b_1 = (p_N/ℓ)cos τ, ℓ the leading coefficient of p_N. With N = 2m+1: ℓ = (1−2m)4^m, the coefficient of c² in p_N is j_2 = (−1)^m2m(m+1) ≠ 0 (p_N = ψ−cψ_c), and β := (ℓ/j_2)·(coefficient of c²cos τ in b) = −(ℓ/3p_N(1))ε+O(ε³). For i ≤ 3, which is all that is used, a_i, b_i are even polynomials in c of degree ≤ i(N−1). *Computed fact* (F0): with these a_i, b_i, q_2, W_2 all of E1, E2, E3 hold up to O(β⁴) (exact arithmetic, for each of the eight N; the program stops if one coefficient is not 0).
 – 6.3: 𝖫_{m,W} is the same; ν² = Wm²+5; W = (ν²−5)/k² at ν = j, j² = W_0k²+5.
 – 6.4: the conic is j²−W_0k² = 5, the lines go through (N,1). The denominator is (y−1/y)³ and r is even: in Sys_± |r| ≤ N+1, n_1 = 2(N+2) unknowns, 2N+13 rows that do not vanish identically; in Sys_2 |r| ≤ 2N, n_2 = 2(2N+1) unknowns and ξ, 4N+11 rows. (These ranges are a choice of the space in which a solution is looked for; that it is found, with all rows, is the computed fact.) *Computed facts:* at more than M_N points with different slopes, with all rows, Sys_± are solvable with rank n_1, Sys_2 is solvable with rank n_2 (with the column ξ; n_2−1 without it), ξ is unique, and ξ = R_N(k²), where R_N is a quotient of polynomials of degree N+2 in K = k². The degrees are: (C1) 2n_1+4; (C2) 2(n_2−1)+4+(4n_1+4); (C3) 2(n_2−1)+4+4n_1+2(N+2); that is 4N+12, 16N+26, 18N+26. As a line through (N,1) gives j, k as quadratic polynomials in the slope over a common denominator, the number of points has to be larger than M_N = 2(18N+26) = 36N+52.
 – 6.5: (a), (b), (d) are unchanged. In (c) the powers of the opposite wave are ≤ −2j+2 < −2N, since j > N+1.
 – 6.6: the divisors in the ray average are mω_0±2n, for m ≠ 0 not 0 because ω_0 is irrational; for m = 0 they are 2n ≠ 0 except for the constant, which is the mean. L_2 = ⟨h_2⟩+⟨u_1ω_0∂_τh_1⟩ and α_2ε² = α_0S_Nβ², that is α_2 = α_0S_N(ℓ/3p_N(1))², S_N = W_2/(2W_0)+L_2.
 *Results* (exact; approximate values here):
| N | W_2 | L_2 | S_N | M_N | points | R_N−W_2 for K ≥ r_1² |
|---|---|---|---|---|---|---|
| 5 | 0.478901 | 0.0281753 | 0.0401478 | 232 | 320 | < 0 |
| 7 | −0.293868 | 0.00397777 | 6.38357e−4 | 304 | 319 | < 0 |
| 9 | −0.0576791 | 4.06079e−4 | 2.66112e−5 | 376 | 400 | < 0 |
| 11 | −0.00825604 | 3.71071e−5 | 1.52075e−6 | 448 | 480 | < 0 |
| 13 | −0.00101011 | 3.17775e−6 | 9.81344e−8 | 520 | 560 | < 0 |
| 15 | −1.11602e−4 | 2.60270e−7 | 6.62805e−9 | 592 | 600 | < 0 |
| 17 | −1.14566e−5 | 2.06246e−8 | 4.54471e−10 | 664 | 680 | < 0 |
| 19 | −1.11197e−6 | 1.59300e−9 | 3.12451e−11 | 736 | 760 | < 0 |
 The last column is exact: with K = r_1²+u, the denominator of R_N is a polynomial in u with positive coefficients, and the numerator minus W_2 times the denominator is one with negative coefficients. In all eight cases R_N(K) → −2W_0L_2 for K → ∞, exactly, so W_2−lim R_N = 2W_0S_N. (S_N is small because the leading coefficient of b_1 is 1; for b_1 = p_N cos τ it is between 65 and 621.)
 So (A) and (C) hold.

## 4. N = 7: a resonance at k = 11 in the formal solution
RS 5.2 needs D_k⁰ ≠ 0 for 2 ≤ k ≤ 18. For N = 7 this fails only for k = 11 (the next resonance is 409). RS 5.2 is used twice.
 **4.1 c_k ≠ 0.** For RS 6.2 the formal solution up to order 10 is enough (in the terms of 4.3 it is the branch x = 0, cut off before the harmonic 11 is forced): it has only harmonics ≤ 10, and RS 5.2 gives it as before. The ideal 𝓘 is replaced by the one generated by ε^{11}, δε³, δ². For k = 11 the harmonics 9, 10, 12, 13 are not resonant and not 0, and the bands around +11 and −11 are disjoint. So by Section 3 c_k ≠ 0 for all k ∈ ℛ_7, in particular c_11 ≠ 0. What follows is needed for the start of the iteration (RS 5.3), where the error has to be small in the wide strip.
 **4.2 A residual that is even.** While one harmonic of 𝓔 is not yet 0, the symmetry 𝓔(−f(θ)) = g(θ)^{−2}𝓔(θ) of RS 3.5 is not a parity about a fixed point. Put
 h(θ) = ½(θ+f(θ)), H(z) = (𝓔/g)(h^{−1}(z)).
 For even F: f(−f(θ)) = −θ gives h(−f(θ)) = −h(θ), and g(−f(θ)) = 1/g(θ) (the time reflection exchanges φ_u and φ_v). So (𝓔/g)(−f(θ)) = (𝓔/g)(θ), and **H is even, exactly**, for every small even F and every T. H = 0 iff 𝓔 = 0. At the static solution h = θ+α_0/2, g = 1, 𝓔 = 0; so by RS 1.5 the linearisation of H acts on cos mθ as multiplication by the real number D_m⁰ = 2cos(½π√(W_0m²+5)). For all F (not only even ones), replacing F by F(·+σ) replaces f by f(·+σ)−σ, h by h(·+σ)−σ and H by H(·+σ).
 **4.3 Weights.** Let F = ε cos θ+x cos 11θ+F̌, F̌ even without the harmonics 1 and 11, T = T_0+t. Give ε, x, t the weights 1, 9, 2, and work up to weight 21. All equations are solved as polynomials in ε, x, t modulo higher weight.
 *Harmonics.* Write ε cos θ, x cos 11θ with e^{±iθ}, e^{±11iθ}. By 4.2 the coefficient of a monomial with p, p′ factors εe^{iθ}, εe^{−iθ}, r, r′ factors xe^{11iθ}, xe^{−11iθ} and any power of t has the harmonic p−p′+11(r−r′). So ε^ax^bt^l has harmonics ≤ a+11b ≤ 25 if a+9b+2l ≤ 21. (In the counting the two signs of the frequency are kept independent, the rows ±1, ±11 are left out in pairs, and only at the end the inputs of both signs are put equal; solving a row only divides each frequency by a constant, so the rule survives each step. Below the positive Fourier coefficient of a row is meant. There are no terms in t alone, since H = 0 for F = 0 and every T.)
 (1) *The rows m ≠ 1, 11 of H (also m = 0)* determine F̌ = F̌(ε,x,t), as D_m⁰ ≠ 0 for these m ≤ 25. Let 𝒜, ℬ be the coefficients of cos z and cos 11z in H after this.
 (2) *The row 1.* A monomial without ε has a harmonic divisible by 11, so 𝒜 = ε𝒜′. The constant term of 𝒜′ is 0 (D_1⁰ = 0) and the coefficient of t is ∂_TD_1⁰ ≠ 0. So 𝒜′ = 0, up to weight 20, determines t = t(ε,x) uniquely. F(·+π) corresponds to (ε,x) → (−ε,−x), so t is even under this. t(ε,0) = t_2ε²+O(ε⁴). The part of t that contains x has weight ≥ 18: a term of 𝒜 with one x needs p−p′ = −10 or 12, so it has the factor ε^{10}x, and after division by ε the weight is ≥ 9+9; a term with x² or more has weight ≥ 18 anyway.
 (3) *The row 11 before t is inserted.* Monomials without x need p−p′ = 11; with one x p−p′ = 0 or 22; so, up to weight 21, ℬ = ε^{11}D(ε²,t)+xL(ε²,t), L(0,0) = D_11⁰ = 0: a term with x² has p−p′ odd and |p−p′| ≥ 11, so its weight is ≥ 29, and x³ has weight 27. *After* t = t(ε,x) is inserted, the x-dependent part of t gives only terms of weight ≥ 11+18 or ≥ 9+18. So up to weight 21
 ℬ = ε^{11}d(ε²)+xε²c(ε²), c(0) = ∂_{ε²}L(0,0)+t_2∂_tL(0,0),
 with polynomials d, c of ε². (Terms like x²ε⁹ can occur, but beyond weight 21.) All monomials up to weight 21 (i, l ≥ 0; coefficients may be 0): in the row 1 ε^{1+2i}t^l (i+l ≤ 10), ε^{10+2i}xt^l and ε^{1+2i}x²t^l (i+l ≤ 1); in the row 11 ε^{11+2i}t^l (i+l ≤ 5) and ε^{2i}xt^l (i+l ≤ 6).
 (4) *c(0) = c_11.* Differentiate in x at x = 0, modulo ε³. t_x = O(ε⁹). V = ∂_xF = cos 11θ+εV_1+ε²V_2, V_1 with the harmonics 10, 12, V_2 with 9, 13 (F̌ has no harmonic 11). All rows of ∂_xH except the row 11 are 0 (the row 1 also: 𝒜 is 0 after (2)); so ∂_xH = c(0)ε² cos 11z+O(ε³). At x = 0 𝓔 = O(ε^{11}), so the derivatives of g and h^{−1} do not contribute, and as ∂_xH starts with ε², the transformations between 𝓔 and H can be taken at ε = 0: U⁰′²(∂_x𝓔)∘U⁰ = c(0)ε² cos(11(w+α_0/2))+O(ε³). This is symmetric under 𝖱, so the projection of RS 3.5 does not change it, and the replacements of RS 3.6 are exact at this order. The input of the matrix (RS 3.4, 3.6) is G = U⁰′²V∘U⁰ = cos 11w+εG_1+ε²G_2 with G_1 in the harmonics 10, 12. The rows 10, 12 at order ε determine G_1, a harmonic 11 of G_2 is multiplied by D_11⁰ = 0, and the other harmonics of G_2 do not enter the row 11 at order ε². So c(0) is the second order term of the Schur complement, D_11^{[2]}−Σ_{l=10,12}O_{11,l}^{[1]}(D_l⁰)^{−1}O_{l,11}^{[1]} = c_11. (V has no harmonic 1 and T is not varied at this order, as in the definition of c_11 in RS 5.4.) By 4.1 it is not 0.
 (5) *The row 11 solved.* x = −ε⁹d(ε²)/c(ε²), as a power series in ε up to order 19: odd in ε, of order ≥ 9 (x = 0 is allowed; whether d(0) ≠ 0 does not matter). Insert x and t: F⁰ and T⁰ are polynomials in ε, cut off after ε^{20}, and 𝓔 = O(ε^{21}). F⁰(·;−ε) = F⁰(·+π;ε).
 (6) *U⁰, α⁰.* f∘U = U(·+α) is solved up to order 20 as in RS 5.2: at each order the harmonic m ≠ 0 has the divisor e^{imα_0}−1 ≠ 0, the mean gives α_j. The symmetry of the right side used there is the first item of RS 3.5, which does not need 𝓔 = 0. α⁰ is even in ε, α⁰ = α_0+α_2ε²+O(ε⁴). Up to the order ε² nothing is changed by x, so α_2 and all numbers of RS 5.4 are the old ones.
 **4.4 The error in the wide strip.** Each factor x has order ≥ 9 in ε, so the coefficient of ε^j in F⁰, U⁰ and in everything built from them has harmonics ≤ b(j) := j+2⌊j/9⌋ ≤ 11j/9 (t carries no harmonic; b(i)+b(j) ≤ b(i+j), so this holds for products, derivatives, compositions and for the solution of J = 0). F⁰, U⁰−w, T⁰, α⁰ are polynomials in ε. In a fixed strip the residuals 𝓔∘U⁰ and f∘U⁰−U⁰(·+α⁰) are holomorphic in ε for |ε| ≤ ε_0 by RS 1.2, 3.1–3.3, so their coefficients of order j are ≤ C^{j+1} there (as in the wide strip only finitely many harmonics occur, polynomial factors in j are included). The coefficients j ≤ 20 vanish. The same holds for J_0, the value of J at the unshifted end point (RS 3.3), which RS 7.1 uses before the root is taken: in a fixed strip f∘U⁰−U⁰(·+α⁰) = O(ε^{21}), so J_0 = O(ε^{21}) there, and J_0 is computed on a known path; so it is small in the wide strip too, and RS 3.3 gives the root there. For ε ∈ [η,2η], in ‖·‖ of width ¼log(1/η)+1, the residuals are
 ≤ Σ_{j≥21}C^{j+1}η^{j−b(j)/4} ≤ Σ_{j≥21}C^{j+1}η^{25j/36} = O(η^{175/12}),
 and their derivatives in ε at fixed width are O(η^{163/12}), a second derivative loses one more power, which h_0 = η⁸ covers. RS 7.1 needs 57/4 = 171/12 and p_0 = 53/4 = 159/12. (The tangent Z_0 is taken at fixed U; the difference to the full derivative is a space derivative of the residual times ∂_εU⁰ = O(η^{−1/4}), that is O(η^{172/12}).)
 As b(j) = j for j ≤ 8 and 25j/36 ≥ 25/4 for j ≥ 9, F⁰ and U⁰−w are O(η^{3/4}), F⁰−ε cos θ is O(η^{3/2}), the terms of order ≥ 2 divided by ε are O(η^{1/2}), and in the strip of width 1 everything is as in RS 5.3. The coefficient of cos θ in F⁰ is exactly ε. In the mean condition RS 7.3(c) O(ε^{19}), O(ε^{18}) are replaced by O(ε^{21}), O(ε^{20}).
 In RS 5.4 "|k−l| ≤ i or k+l ≤ i" is replaced by the bound b(i), which is i for the orders i ≤ 2 that are used. In RS 7.2 k = 11 is one of the finitely many low resonances; d_11 = c_11ε²+O(ε³), and N_n ≥ 125 contains both neighbours. The rest of RS 7 is unchanged. ∎

## 5. Remark, and what is open
*The total scalar charge.* The constant q (RS 9.4: the integral of r²(φ_vdv−φ_udu) from centre to centre is qπ/2) is the conserved charge of φ; it does not depend on coordinates, and q = 1 for the static universe with this Λ. Here q = 1+q_2β²+…, with q_2 = −35/384, −99/10240, −209/229376, −377/4718592, −615/92274688, −935/1744830464, −1349/32212254720, −1869/584115552256 for N = 5, …, 19. With q_2 = 0 the time average of the second order equations has no solution; with q_2 it has exactly one. This is how the second order constraint of the static universe is satisfied without a homogeneous perturbation of first order; for N = 3, and for the literature on this constraint, see `constraint_and_numerics.md`. The unstable homogeneous modes are still there: nothing is said about stability.
All odd N at once: (A) and (C) are checked here for one N after the other. Even N: p_N is odd in c, so the two centres differ by half a period, and the reflection equation has to be changed; see `returning_spherical_even_N.md` for N ≤ 20. N = 4: one oscillation alone does not continue to second order; mixed with N = 7 it does, see `returning_spherical_N4.md`. Large amplitude.
Programs: `stage8_N.py`, `resonance_N.py`, `table_N.py` (output `table_N_output.txt`, with W_2, R_N, S_N as fractions); written by Gemini, separately: `verify_odd_N.py` (Section 3 and the first three members of ℛ_N).
