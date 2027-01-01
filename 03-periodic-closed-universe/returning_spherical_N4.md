# Universes whose metric returns: the oscillation N = 4

Takumi Ishii, 1 January 2027. Written with AI systems. An addition to `returning_spherical.md` ("RS"), `returning_spherical_odd_N.md` ("OD") and `returning_spherical_even_N.md` ("EV", second version), whose notation is used. Status: proof on paper with exact rational arithmetic; read by another AI system in two rounds. Its second verdict was "proved after repair", with one repair left, the normalisation L of E in Section 3.1; the formula it proposed is used here. Nobody has read the text after that. It rests on RS and EV (for EV an AI referee's verdict is "proved").

## 0. Statement
N = 4: W_0 = 11, ω_0 = √11, T_0 = 2π/√11, α_0 = π√11, β_0 = α_0+π. The square of this oscillation drives the oscillation N = 7 at twice the frequency exactly in resonance (4·11+5 = 7²), so N = 4 alone does not continue at second order. With a fixed share of N = 7 it does. Let f_* = (7/32)√30 = 1.19814…, p_N(c) as in OD; p_4 = −16c³, p_7(1) = −105.

**Theorem.** Let s ∈ {1,−1}. There is a set 𝓢_s ⊂ (0,a_*) with density 1 at 0 such that for each a ∈ 𝓢_s there is a real analytic, spherically symmetric solution on ℝ×S³ with: (i) the metric is not static and has an isometry Θ that exchanges the two centres, and Θ² moves the centres to their future by the proper time T(a) = T_0(1+s f_*a/33)+O(a²); (ii) the scalar field does not return: φ∘Θ = φ+P/2, P > 0; (iii) in the gauge t = φ, R = sin x·e^b,
 b = −(a/3)[c³cos ωt+s f_*(p_7(c)/p_7(1))cos 2ωt]+O(a²), ω = 2π/P, ω² = 11−(2/3)s f_*a+O(a²).

*What is different from EV.* (1) The frequency and the rotation angle move at first order in a, not at second order. Therefore every higher resonance is removed at first order, by an explicit formula, and the finite systems of RS 6 (the rational function R_N) are not needed. (2) The harmonics 1 and 2 are treated together. (3) The resonances 22 and 41 lie among the harmonics of the formal solution.

*Signed amplitude.* Moving the origin of t by half a period changes (cos ωt, cos 2ωt) into (−cos ωt, cos 2ωt). At the centres it changes F(θ) into F(θ+π), exactly. So a solution with s = −1 and amplitude a can be written as one with s = +1 and amplitude −a; the two families together are described by one signed amplitude in 𝓢_+∪(−𝓢_−). (This is a statement about the description. That the solutions form a curve, or depend analytically on the amplitude, or are the only ones, is not claimed.) Below s is kept and ε > 0.

## 1. What is taken from EV
The constructions and identities of Sections 1, 2, 3 and 8 of EV hold for N = 4: they use only smallness and λ_0α_0 = π. What changes: the sizes O(ε^{3/4}) in the wide strip in EV 3 become O(ε^{1/2}); the evenness in ε of EV 5 is not available (see the remark above for what replaces it); the exponents of EV 7 and the mean of the tangent are in Section 5; the first order form of the solution in EV 8 has two harmonics, 11+5 = 4² and 4·11+5 = 7². Section 4 of EV holds too: W_0 = 11 ≡ 3 mod 4. So D_k⁰ = 0 iff k ∈ ℛ∪{1},
 ℛ = {k ≥ 2: 11k²+5 is a square} = {2, 22, 41, 439, 818, 8758, 16319, 174721, …},
and |D_k⁰| ≥ c_0/⟨k⟩ for the other k. All solutions of n²−11k² = 5 come from (4,±1), (7,±2) by (n,k) ↦ (10n+33k,3n+10k); so k_{i+2} = 20k_{i+1}−k_i in each of two classes, 2, 41, 818, … and 1, 22, 439, …. The two classes alternate, and the differences of neighbours obey the same recursion within each class: 1, 20, 19, 398, 379, …, increasing in pairs. Distances: 20 and 19 for 2, 22, 41; ≥ 379 for all others. k±1, k±2 ∉ ℛ∪{1} for k ∈ ℛ, k ≥ 22.
 **D_k′.** Let D_k′ be the derivative with respect to T of the static multiplier D_k along λα = π. By EV (4.1), with μ = 2πk/T, ν² = μ²+5, dν/dT = −μ²/(νT): for k ∈ ℛ∪{1}, where ν is an integer and the cosine or sine is ±1,
 (1.1) |D_k′| = (π/T_0)(11k²/ν)·ϑ_k, ϑ_k = 1 (k even), ϑ_k = (μ/ν)(μ²+2)/(μ²+1) ≥ c > 0 (k odd). So |D_k′| ≥ c_1k, c_1 > 0.

## 2. Second order
**2.1 In the gauge t = φ** (equations E1–E3 of RS 6.1). Let b_1 = A c³cos τ+B (p_7/ℓ_7)cos 2τ, ℓ_7 = −320, p_7/ℓ_7 = c⁶−¾c⁴+(3/40)c²+1/320, a_1 the corresponding a, and ω² = 11+εW_1. *Computed fact* (G2), exact: if
 (2.1) W_1 = (21/32)B, A² = (3/40)B²,
then there are polynomials a_2, b_2 in c, cos τ with b_2(τ+π,−c) = b_2(τ,c), the same for a_2, and a number q_2 = −(297/10240)B², such that all coefficients of E1, E2, E3 up to order ε² vanish. (`second_order_N4.py` prints them; the part with AB and the part with B² are solved separately over ℚ, with all rows. Without N = 7, or with W_1 = 0, the systems have no solution; this is not used. `check_ricci_N4.py`, which shares no code with it, computes the Ricci tensor from the metric and finds all components zero up to order ε², exactly, at four points.)
**2.2 In terms of F.** At the centre 1+F = qe^{−3b}, so at first order F_1 = −3b_1(1) = −3A cos θ−(63/64)B cos 2θ. Normalise F_1 = cos θ+f cos 2θ: A = −1/3, B = −(64/63)f, and (2.1) gives f² = (63/64)²·(40/3)·(1/9) = 735/512, that is f = s f_*, and W_1 = −(2/3)f. At first order F has mean 0, so P = T(1+O(ε²)), and T_1/T_0 = −W_1/22 = f/33 ≠ 0.
**2.3 The background solves the equations of EV at second order.** As in EV 6.1 (the argument there uses only the symmetries and the small divisors 1−e^{ilβ_0}, here for |l| ≤ 4: the forcing terms have harmonics ≤ 4, and the static linear part keeps the harmonic), also modulo ε³ and with first order terms of two harmonics, the data at the centres of 2.1 give F, T, U, α, κ modulo ε³ with E = A_1 = A_2 = j = O(ε³).
**2.4 The two equations.** Take first order data F_1 = cos θ+x cos 2θ, T_1 = t, and eliminate U, κ, α by A_1 = A_2 = j = 0 as in EV 5. Consider the harmonics 1 and 2 of E at order ε². Their form can be read off before any solution is used:
 – the mean of j at first order contains no harmonic ≠ 0 of F, so the change of α that goes with t is along λα = π; U_1 has only the harmonics of F_1;
 – E = 0 at the static solution for every T and all end points, so there is no term t², and the products of t with F_1 form the total derivative t·D_k′ of the static multiplier;
 – the second order unknowns F_2 enter with D_1⁰ = D_2⁰ = 0, the second order changes of T, α, U, κ not at all;
 – of the products of two first order harmonics only 2−1 gives the harmonic 1, and only 1+1 gives 2;
 – by EV 3(e), at order ε² (the first order residual is 0) each harmonic is one real equation, after removing a phase.
 So the equations are
 (2.2) D_1′t+q_1x = 0, D_2′tx+q_2′ = 0, with real numbers q_1, q_2′ that depend neither on t, x nor on s.
 By 2.3, (t,x) = (T_0f/33, f) solves (2.2) for both signs of f. Hence q_1 = −D_1′T_0/33 and q_2′ = −D_2′T_0f²/33, and the Jacobian of (2.2) in (t,x) at this point is
 (2.3) D_1′·D_2′T_1−q_1·D_2′f = 2D_1′D_2′T_1 ≠ 0.

## 3. The formal solution
**3.1 The cut system.** Let φ_{u,0} be the value of φ_u at the static solution and
 L = (φ_{u,0}/φ_u)²E.
 By EV 3(e), L is exactly invariant under the reflection 𝖱_β, E itself is not. This matters for a projection: a harmonic above the cut, multiplied by a factor that is not symmetric, gives antisymmetric harmonics below it. So L is formed before the cut. Let Π_K be the projection onto harmonics ≤ K = 73. The unknowns F, U−w have harmonics ≤ 73, T = T_0+εt, α, κ; the equations are
 Π_KL = 0, Π_KA_1 = Π_KA_2 = 0, j = 0.
 So there are finitely many unknowns, and of the resonances only 2, 22, 41 (439 > 73). In y = w+β/2 L is even, A_1 consists of cosines of odd and A_2 of cosines of even harmonics (EV 3(e) and (1.2)); so each harmonic is one real equation. A change of β only shifts the basis, which mixes no harmonics. The static multipliers of L are those of E, and since the first order residual vanishes, the second order equations are (2.2) as well.
 *There is a formal solution F = ε(cos θ+f cos 2θ)+O(ε²) of the cut system, F even with the coefficient ε of cos θ, U odd.*
 *Proof.* Write εx_k for the coefficient of the harmonic k = 2, 22, 41 in F. For given t and x's the other harmonics of F (divisors D_k⁰ ≠ 0), and α, κ, U (∂_αj ≠ 0, 1−e^{ilβ_0} ≠ 0) are determined as formal power series in ε with coefficients polynomial in t, x, as in EV 5. (The linear part of L at the static solution acts on F only: first F is found, then α from j = 0, then κ and U−w.) There remain the harmonics 1, 2, 22, 41 of L, divisible by ε². Divide by ε² and put ε = 0. Among the sums ±k±l of two elements of {1,2,22,41} only 1+1 = 2 and 2−1 = 1 lie in this set. So the equations are (2.2) for (t,x_2), and D_k′tx_k = 0 for k = 22, 41. At (T_1,f,0,0) the Jacobian is (2.3) times D_22′D_41′T_1² ≠ 0. The implicit function theorem for formal power series in finitely many variables gives the solution. ∎
**3.2 Which harmonics occur at which order.** *At order i ≥ 1 of this solution only harmonics k ≤ 2i+2⌊i/10⌋ occur for i ≤ 18, and k ≤ (11/5)i for all i. Harmonics 3 ≤ k < 22 do not occur below order ⌈k/2⌉, 22 not below order 10, 41 not below order 19.*
 (3.1) k ≤ (11/5)·(order).
 *Proof.* Induction on the order m. First the non-resonant part of order m is found from the equations of order m: the forcing consists of products of lower orders, and static inverses, derivatives and constant shifts create no harmonics. Then the coefficients of order m of εx_2, εx_22, εx_41 (and εt) are found from the resonant equations of order m+1. The parts of order m of α, κ, U are a known part plus the static linear response to these four, and the unknowns of order m+1 do not enter, as the static rows vanish. In these equations a term with an unknown of order m is either in the Jacobian of 3.1, or a product of a known non-resonant term of order m with one of first order. Thus 22 and 41 do not influence each other at the same order. In all other terms the harmonic is a signed sum of known harmonics, and the orders add up to m+1.
 For m ≤ 9 all harmonics up to order m are ≤ 2m by induction, as the forcing of the resonant equations has harmonics ≤ 2(m+1) ≤ 20 < 22. At m = 10 the harmonic 22 may appear. As long as 41 is absent, the bound 2i+2⌊i/10⌋ is kept by products, since ⌊·⌋ of a sum is at least the sum of the ⌊·⌋, and by the entry of 22 at an order ≥ 10. For m ≤ 18 the forcing has harmonics ≤ 2·19+2 = 40, so 41 does not appear. At orders ≥ 19 use the additive bound (11/5)i, which 22 at order ≥ 10 and 41 at order ≥ 19 satisfy. ∎ (Whether the coefficients of 22 at order 10 and of 41 at order 19 are ≠ 0 does not matter. `exponents_N4.py` computes the same orders for k ≤ 90.)
**3.3 The solution of the full equations.** Keep the orders ≤ 32: polynomials F⁰, U⁰, T⁰, α⁰, κ⁰ in ε. By (3.1) the expressions L, A_1, A_2 formed with them have at orders ≤ 32 only harmonics ≤ 70, so nothing is lost by Π_K, and at these orders they vanish; multiplying by (φ_u/φ_{u,0})² gives the same for E. (The resonant coefficients of order 32 come from the equations of order 33, with harmonics ≤ 72.) The equation for 439 does not have to be solved.
 *First order.* α⁰ = α_0+α_1ε+O(ε²), and since the first variation of j in the direction of F_1, which has mean 0, is 0, λα = π+O(ε²), hence α_1 = −α_0T_1/T_0 = −α_0f/33 ≠ 0.
 *The wide strip.* Let σ = ¼log(1/η)+1, ε ∈ [η,2η]. Replace ε in the polynomials by a complex number u, |u| ≤ cη^{11/20}. In the strip of width σ+1 a term of order i is at most C|u|^ie^{(11/5)i(σ+1)} ≤ (C′c)^i, a finite sum; the end points of the rays move by O(c) and stay in the domain where E, A_1, A_2, j are analytic (Lemma 1 of EV). So for small c these are analytic and bounded in |u| ≤ cη^{11/20}, and they vanish at u = 0 to the order 33. By Schwarz's lemma and Cauchy's estimate, for u = ε real,
 errors O(η^{33·9/20}) = O(η^{14.85}), their derivatives in ε O(η^{13.85}).
 For i ≤ 9 the harmonics are ≤ 2i and a term of order i is O(η^{i/2}); for i ≥ 10 it is O(η^{9i/20}). So F⁰, U⁰−w and derivatives are O(η^{1/2}) in the wide strip, O(η) in the strip of width 1, and ∂_εF⁰ = O(η^{−1/2}) in the wide strip (from f cos 2θ).

## 4. The matrix
Take the model operator EV (3.5) at a state close to the formal one (the differences as in RS 7.2), s ≥ 1 the width. The w-dependent part of the kernels and K̃ are O(η^{1/2}) in the wide strip, and O(η) for s = 1.
**4.1 Diagonal.** D_k at the state is, for k ≥ 2, the static diagonal for the constants T, α, plus O(ε²) (D_k is here the diagonal before the row operation of 4.2): the parts linear in F have the harmonics ±1, ±2 in w and contribute neither to the mean nor to the coefficient 2k, which in the cosine basis falls on the diagonal. (For k = 1 the column is replaced in 4.2.) As λα = π+O(ε²) and ∂_αD_k = O(k),
 (4.1) D_k = D_k^{stat}(T)|_{λα=π}+O(kε²) = D_k⁰+D_k′T_1ε+O(kε²)+O(k³ε³) at k ∈ ℛ, and |D_k−D_k⁰| ≤ C(k+1)ε for all k, for k ≤ c_2ε^{−1/2}.
 (At k ∈ ℛ the second derivative of 2cos(½πν) in T is O(k), since the cosine vanishes there, and the third is O(k³); the same for the sine, and the factor in (1.1) changes nothing. For k ≤ c_2ε^{−1/2} the errors divided by kε are O(ε)+O(k²ε²) = O(ε).)
 – k ≤ c_2ε^{−1/2}, k ∉ ℛ∪{1}: |D_k| ≥ c_0/⟨k⟩−C(k+1)ε ≥ δ/⟨k⟩ for c_2, δ small. Not in Σ.
 – k ≤ c_2ε^{−1/2}, k ∈ ℛ, k ≥ 22: X_{kk} = O(ε²) by Remark 1 of RS 4 with ν = 1, as in RS 7.2. So by (1.1)
 (4.2) d_k = D_k′T_1ε+O(kε²)+O(k³ε³), |d_k| ≥ ckε, uniformly in these k. No further condition is needed.
 – k > c_2ε^{−1/2}, k ∈ Σ: as in RS 7.2, |d_k| ≥ ¼γk^{−2} under the condition (N) |D_k| ≥ ½γk^{−2}, γ = η^{1/2}; it holds at every step if |D_k| ≥ γk^{−2} is required at the first step with N_n ≥ k (Section 6). (By (D) for β, |D_q| ≥ c|q−k|^{−5/2} for 0 < |q−k| ≤ ck^{2/5}; so |X_{kk}| ≤ Cη²k^{−2} by Remark 1 of RS 4. The rows 1, 2 do not lie in this neighbourhood.)
**4.2 The harmonics 1 and 2.** As in EV 7 the unknown is t = εδT in the place of G_1, with the column B = ε^{−1}U′²(∂_TE+K_1ζ_T+K_2ζ_T*), projected. By EV 7 its part of order ε⁰ is the derivative of E along λα = π for the data linear in ε. So (up to phases, in the basis 1, 2cos kw)
 B_1 = ½D_1′+O(ε), B_2 = ½fD_2′+O(ε), B_k = O(ε^{⌈k/2⌉−1}) for 3 ≤ k ≤ 20 and by (3.1) in general, B_0 = O(ε).
 *Size of the column off the entries 1, 2.* For the formal state let j be the order of a term of U′²(∂_TE+K_1ζ_T+K_2ζ_T*); ∂_T is taken with the data fixed and does not lower the order, and the denominators in ζ_T are non-zero constants plus terms obeying (3.1). In B the term is O(η^{j−1}), and its weight is e^{s|k−1|}, s ≤ ¼log(1/η)+1.
 – j = 1: only the entries 1, 2. – j = 2: k ≤ 4, so at most Cη·e^{3s} ≤ Cη^{1/4}.
 – j ≥ 3: by (3.1) at most Cη^{j−1−((11/5)j−1)/4} = Cη^{9j/20−3/4} ≤ Cη^{3/5}. – k = 0: O(η)e^s.
 (So the bound k ≤ 2j is not needed; it can fail for (j,k) = (10,22), (19,41).) The sum over all j, including the Taylor series of the equations, is estimated with a complex amplitude u as in 3.3 and a little more width, which also pays for the polynomial weights in k. At a later state of the iteration the differences of successive states are used as in RS 7.2: the j-th changes the column by O(η^{b_j−1}), losses of width included, and b_j ≥ 10. So off the entries 1, 2 the column satisfies (4.1) of RS with Cη^{1/4}, and with Cη for s = 1.
 *The row operation.* B_2 is not small. Subtract r = B_2/B_1 times the row 1 from the row 2, on both sides of the equation. The new row 2 has the entry 0 in column 1 and the entries M_{2l}−rM_{1l} for l ≥ 3. With m = l−2 the second part is bounded by the sequence Co_{m+1}, with the same factor 1/⟨l⟩: (4.1) holds. The entry M_{20}−rM_{10} is O(η), with the weight e^{2s} still O(η^{1/2}). The diagonal entry after the operation is
 (4.3) D̂_2 = M_22−rM_12 = ε[D_2′T_1−(fD_2′/D_1′)q_1]+O(ε²) = 2D_2′T_1ε+O(ε²).
 Here M_12 = q_1ε+O(ε²) and M_22 = D_2′T_1ε+O(ε²) are the derivatives of the left sides of (2.2) in the direction of F_2: the family of 2.4, with α eliminated by j = 0, is differentiated at the state, and the z of EV 3(c), which is unique before the mean condition, is 𝒱−𝒱(·+β)−δα there. So the matrix with α variable is the one of the model operator. In the basis 2cos the input 2 and the output ½ cancel in column 2, in column 1 only the output ½ remains. The direction G = 2cos 2w at fixed w differs from a δF at fixed θ by O(ε) in the harmonics 2±1, 2±2; multiplied by the static rows 1 and 2, which are 0, this contributes nothing at order ε.
 For s = 1 all entries off the diagonal satisfy Lemma M with O(η), so X_{22} = O(η²). So 1 ∈ P by |B_1| ≥ c, and 2 ∈ Σ with d_2 = D̂_2+O(η²), |d_2| ≥ cη.
 In the norm of RS 4 the row operation costs Ce^{s} ≤ Cη^{−1/4}, once. Row 1 itself is unchanged, so δT is read from it as before.
**4.3 Gaps.** (4.2) of RS: the distances of 2, 22, 41 are ≥ 19, and s ≥ Λ/8−1, so e^{−sg/2} ≤ Cη^{19/16}, far below c_3|d_k| ≥ cη. The other low ones have distance ≥ 379, a pair with a high element k ≥ cη^{−1/2} has distance ≥ ck^{2/5}, and e^{−sg/2} is far below η^{1/2}k^{−2}.
**4.4 Cost.** Each low element costs (cη)^{−1}. Let e_n = #(ℛ∩[1,N_n]). High elements occur only when N_n ≥ cη^{−1/2}; the logarithm of their cost is O(N_n^{3/5}log N_n), and since N_n ≤ C(n+1)²x_n this is ≤ 0.05x_nlog(1/η) for small η. So M^{−1} costs η^{−r_n+0.02x_n} with
 r_n = e_n+0.1x_n+0.35.
 δT = t/ε: read row 1 in the strip of width 1, where M_{1l} = O(η): |δT| ≤ C(η^{−1}‖H‖_1+‖G‖_1), within the cost, as e_n ≥ 3.

## 5. Iteration
As EV 7, with the following numbers. ε ∈ [η,2η], α = α⁰(ε) fixed, β = α+π, σ_n, ρ_n, N_n, x_n, h_n as in RS 7.1, errors [E,A_1,A_2,j]_n ≤ η^{14x_n} (n = 0: 14.85 ≥ 14).
 – *Mean condition.* By EV (7.1) the mean of z(Z_n⁰) is −α⁰′(ε)+O(ε^{13}) = −α_1+O(ε), **not small**, and it stays so at the later states and for the corrected tangents. So |ς| ≤ Cη^{14x_n−r_n+0.02x_n}; no factor η^{−1}. Since ‖Z_0‖_{σ_0} = O(η^{−1/2}), the step is ≤ η^{b_n}, b_n = 14x_n−l_n, l_n = r_n+½.
 – p_0 = 13.5, p_n = 8.9x_{n−1}.
 – The conditions (minimum over n ≤ 60, `exponents_N4.py`): Lip Δ_n ≤ η^{b_n}/h_n: 7x_n−2−l_n ≥ 1.05; tangent p_n−r_n−2 ≥ 2.42; new tangent b_n−½−8.9x_n ≥ 0.65 (tails: 9.4x_n−½ ≥ 8.9x_n, with equality at n = 0, where the actual gain of the cut is 0.995·0.0759·125 > 9.44 > 9.4 and pays for the constant); quadratic terms 2b_n−17.5x_n ≥ 2.6; tails b_n+9.4x_n−17.5x_n ≥ 1.95; residual of ςZ_n^c: b_n+½+8.9x_n−17.5x_n ≥ 1.95; Lip M^{−1}: 7x_n+1−r_n−2 ≥ 2.55. For n > 60: neighbours within each of the two classes have a ratio > 19.9, so e_n ≤ 2+2log N_n/log 19.9, N_n ≤ 126(n+1)²x_n, so l_n ≤ x_n and all margins are ≥ cx_n.
 The limit is a solution of E = A_1 = A_2 = j = 0, and EV 8 gives the universe.

## 6. Parameters
α⁰′(ε) = α_1+O(ε), α_1 ≠ 0: the angle is a good parameter itself.
 (D) |e^{ilβ}−1| ≥ γ_0|l|^{−5/2}. For |l| ≤ cη^{−1/2} it follows from |e^{ilβ_0}−1| ≥ c_0/|l|. For larger l the excluded set consists of ≤ C(|l|η+1) intervals of length ≤ Cγ_0|l|^{−7/2}; the sum is O(η^{7/4})+O(η^{5/4}).
 (N) for c_2ε^{−1/2} < k ≤ N_n, that is only for ε > (c_2/k)²: |D_k| ≥ γk^{−2} is required once for each k, at the first step with N_n ≥ k; as in RS 8 the later changes are ≤ ½γk^{−2}. Between two parameters near the same zero of the main term ±2cos(½kβ) the difference quotient of D_k in ε is ≥ ck in absolute value (its sign changes from zero to zero): the cosine gives ½k|α_1|, and q_k is Lipschitz with the constant C (the kernels are Lipschitz with values in BV; a phase kΔα is compensated by one integration by parts). The excluded set is covered by ≤ C(kη+1) intervals of length ≤ Cγk^{−3}; the sum over k > cη^{−1/2} is O(γη) = O(η^{3/2}).
 So the excluded part of [η,2η] has measure O(η^{5/4}) = o(η). The coefficient a of cos θ in F is ε+O(η²), with small Lipschitz constant of the difference, as in RS 8; so 𝓢_s has density 1 at 0.
 (iii) at first order is 2.2: b = −(1/3)F_1 at the centre, and the two modes are c³ and p_7(c)/p_7(1). The metric is not static.

## 7. A numerical test (not part of the proof)
`numeric_N4.py` solves E = A_1 = A_2 = 0, j = 0 by Newton's method for given ε, unknown T, α, κ, seven more harmonics of F and of U; 73 equations. Both families are found:
| s | ε | residual | f (limit ±1.198143) | (ω²−11)/F_2 (limit −0.66667) | (α/α_0−1)/F_2 (limit −0.030303) |
|---|---|---|---|---|---|
| + | 0.002 | 2·10^{−12} | 1.197154 | −0.66674 | −0.030295 |
| + | 0.004 | 9·10^{−12} | 1.196160 | −0.66681 | −0.030286 |
| + | 0.008 | 9·10^{−11} | 1.194152 | −0.66693 | −0.030269 |
| − | 0.004 | 1·10^{−11} | −1.200103 | −0.66650 | −0.030319 |
 F_2 is the coefficient of cos 2θ in F. The differences from the limits are proportional to ε. The two smallest singular values of the Jacobian are proportional to ε, as (2.3) says. More precisely (`check_jacobian_N4.py`): eliminate all unknowns except T and F_2. By (2.2), written as E_1 = ε²a(t−(T_0/33)x), E_2 = ε²b(tx−(T_0/33)f²) with two fixed vectors a, b, the two remaining columns divided by ε tend to a+xb and (T_0/33)(−a+xb), x = ±f_*. Extrapolated to ε = 0 from ε = 0.0004 and 0.0008 this holds up to 0.25 percent for both families.

## 8. What is open
N ≥ 21, all N at once, large amplitude, stability.
Programs, in `checks/returning_n4/`: `second_order_N4.py` ((G2)), `check_ricci_N4.py` ((G2) from the Ricci tensor), `check_D_formula.py` ((1.1) against finite differences of the field equations, k = 1, 2, 3, 22), `exponents_N4.py` (Sections 3.2 and 5), `numeric_N4.py` and `check_jacobian_N4.py` (Section 7).
