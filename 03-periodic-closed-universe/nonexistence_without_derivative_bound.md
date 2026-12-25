# The bound on 100 derivatives is not needed

Takumi Ishii, 25 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed by a human expert. Two AI systems (Gemini, Google; Claude, Anthropic) refereed earlier versions and found no fatal error; their corrections are included. This is an addition to `nonexistence_theorem.md` (fifth version, "NT" below). Notation, equation numbers and Lemmas 1–4 are those of NT. It replaces the first half of Section 3 of NT; Sections 4–7 of NT are used unchanged.

## Statement

A *modulus* is a nondecreasing function ϖ_0 : [0,∞) → [0,∞) with ϖ_0(δ) → 0 for δ → 0.

**Theorem 1.** For every modulus ϖ_0 there is ε_0 > 0 such that every solution as in Section 0 of NT (smooth, 2π/ω-periodic in t = φ, symmetric under x → π−x) with
 (H1′) |ω−2| + |q−1| + sup|b| ≤ ε_0,
 (H3′) |b(t,0) − b(t′,0)| ≤ ϖ_0(|t−t′|)·sup|b| for all t, t′
is the static universe.

So (H2), the bound for m+2 ≈ 102 derivatives, is dropped, and (H3), a bound for one derivative, is replaced by equicontinuity of b/sup|b|, only at the centre x = 0.

**Corollary.** There is no sequence of nonstatic smooth solutions, periodic and symmetric as in Section 0 of NT, with ω_j → 2, q_j → 1 and b_j = ε_j[(1+4cos²x)cos ω_jt + o(1)] uniformly in (t,x), ε_j → 0. So no family of smooth solutions follows the formal series, not even at leading order in the sup norm.

*Proof of the Corollary.* If ε_j = 0 for infinitely many j, then b_j(t,x) = 0 there, which contradicts Theorem 1 (any modulus will do). So let ε_j ≠ 0, and drop the finitely many j for which the o(1) term exceeds 1; then sup|b_j| ≥ 4|ε_j| > 0. Then g_j := b_j(·,0)/sup|b_j| satisfies sup_ℝ|g_j ∓ cos ω_jt| → 0. The functions cos ω_jt are uniformly Lipschitz, and each g_j, being continuous and periodic, is uniformly continuous on ℝ. So ϖ_0(δ) := sup_jsup_{|t−t′|≤δ}|g_j(t)−g_j(t′)| is a modulus, and (H3′) holds for all j, (H1′) for large j. This contradicts Theorem 1. ∎

*What is still excluded by hypothesis:* sequences for which b_j(·,0)/sup|b_j| is not equicontinuous, that is, for which along a subsequence there are c > 0 and |t_j−t′_j| → 0 with |b_j(t_j,0)−b_j(t′_j,0)| ≥ c sup|b_j|. Examples are ever higher frequencies, or ever steeper fronts, that carry a fixed fraction of the amplitude. (`nonexistence_with_short_waves.md` treats them if the first oscillation carries a fixed fraction, too.) Also outside the theorem: ω not close to 2, solutions without the symmetry x → π−x (they are treated in `nonexistence_without_mirror_symmetry.md`), and solutions of low finite regularity.

## Step 1. What follows from C⁰ closeness alone

Suppose Theorem 1 is false for ϖ_0. Then there is a sequence of nonstatic solutions with (H1′), ε_0 = 1/j, and (H3′). O(·), o(·) refer to j → ∞; C is absolute.

*The fields are those of (S).* F = qe^{−3b(t(s),0)} − 1 → 0 uniformly. Let d_1 be the supremum of the d ≤ 3.4 such that on 0 ≤ v−u ≤ d the null coordinates exist, r > 0 for u < v and (φ_u,φ_v,H) of the given solution are within the radius of uniqueness of Lemma 1 of (½,½,¼). Near the centre this holds, because there φ_u = φ_v = ½(1+F) and H = 1/6 + (1+F)²/12. On this set the fields are those of (S), so they differ from the static ones by O(sup|F|), and r = sin((v−u)/2) + O((v−u)sup|F|) > 0 for 0 < v−u ≤ d. So away from the centre x stays away from 0 and π, where the null coordinates of the given smooth periodic metric could end, and they extend beyond d, by periodicity by a length independent of u; the closeness holds there with half the radius of uniqueness, because the difference from the static fields is O(sup|F|). The set of the admissible d is therefore open and closed, d_1 = 3.4.
 As in NT, q and b are Lipschitz functionals of F ∈ C⁰, so sup|b| + |q−1| ≤ C sup|F|; F ≢ 0; T = ∫N(t,0)dt → π.

*Limit.* |F(s) − F(s′)| ≤ C sup|b|·ϖ_0(C|s−s′|) ≤ C sup|F|·ϖ_0(C|s−s′|). So F/sup|F| is equicontinuous. In (8) f and f′ are Lipschitz functionals of F ∈ C⁰: |f − u − π| + |f′ − 1| ≤ C sup|F|, and they are equal to their linear parts up to O(sup|F|²) ((7′) of NT). With h = f − T, |h−u| ≤ |T−π| + C sup|F| → 0, we get f′²F(h) − F = o(sup|F|) from equicontinuity, and 𝓛_TF = o(sup|F|) as in NT. The limits F_∞ of F/sup|F| are continuous, not zero, and 𝓛_πF_∞ = 0. So F_∞ has only the harmonics ±1, and after a translation
 (a) F = 15ε cos θ + Δ, sup|Δ| = o(ε), Δ without harmonics ±1, ε → 0+, sup|F| ≤ Cε.

*The period.* Multiply (8) by e^{−iθ} and integrate over a period. In the term with F∘f substitute w = f(u): it becomes ∫F(w)f′(f^{−1}(w))e^{−iθ(f^{−1}(w))}dw, where f^{−1}(w) − w + π and f′ − 1 are linear in F up to O(ε²), by (7′) and time reflection. By Lemma 2 f′ − 1 is O(ε) in C^{1/2}, so f′(f^{−1}(w)) − f′(w−π) = O(ε^{3/2}); in the same way Y_2(u,f(u)) − Y_2(u,u+π) = O(ε^{5/2}). In Y = Y_1 + Y_2 the linear part K(u,v) = Y_1^u + Y_1^v is C¹ in v with ∂_vK bounded by C sup|F| and with the modulus o(1)·sup|F|. So the harmonic +1 of (8) is
 2e^{iμπ/2}cos(½π√(μ²+5))·(15ε/2) + B̂(F,F) = o(ε²), μ = 2π/T,
with a bilinear translation invariant expression B that is bounded in C⁰. B(15ε cos θ, 15ε cos θ) has only the harmonics 0, ±2, so B̂(F,F) = o(ε²). As the derivative of the cosine at μ = 2 is not 0,
 (b) T − π = o(ε).
The linear part of f − u − π and of f′ − 1 at 15ε cos θ is 2πε cos θ and its derivative up to o(ε) (NT, end of Section 2, for μ = 2; and μ = 2π/T → 2). So by (a), (b)
 (c) h = u + 2πε cos θ + εη(u), sup|η| + sup|η′| → 0. Hence h′ = 1 − (4π²ε/T)(sin θ + o(1)).
Note that no derivative of F was used: h ∈ C¹ is controlled by F ∈ C⁰.

**Lemma A.** Let I = {0 ≤ θ ≤ π}. For large j, h is an increasing map of I into itself with one fixed point u_+, θ(u_+) = π/2 + o(1), and the orbits u_n = hⁿ(u) are monotone and converge to u_+. A_n = (hⁿ)′(u) satisfies 0 < A_n ≤ Ce^{−cεn}. So Σ_nA_n^p ≤ C_p/ε for p ≥ 1.
*Proof.* At θ = 0 h moves to the right by ≈ 2πε, at θ = π to the left. h − u has the derivative −(4π²ε/T)(sin θ+o(1)) ≠ 0 where cos θ is small, so there is one zero. Fix a small δ. On δ ≤ θ ≤ π−δ h′ ≤ 1 − c_δε. An orbit is at most C/ε steps outside this set, and there h′ ≤ 1 + o(ε). ∎

## Step 2. Two facts

(i) (Lemma 3 of NT) K(u,v) = ∫_u^vk(v−u,s−u)F(s)ds, k smooth, and k(π,0) = k(π,π) = k_0 := −5π/4. (From k̂(μ) = (k(π,π)e^{iμπ} − k(π,0))/(iμ) + O(μ^{−2}) and the formula in Lemma 3.)

(ii) f″ = f′(ϖ_u − f′ϖ_v) at (u,f(u)).
*Proof.* Differentiate f′ = (φ_u/φ_v)(u,f(u)), see (7). The two terms with φ_uv cancel because φ_u = f′φ_v, so f″/f′ = φ_uu/φ_u − f′φ_vv/φ_v. By X_u = f′X_v (NT, Section 2; X_u = φ_uu/φ_u − ϖ_u, X_v = φ_vv/φ_v − ϖ_v) this is ϖ_u − f′ϖ_v. ∎
 So f″ is an algebraic expression in far fields and f′. It does not contain F(u), F(f(u)) (these cancel by (8)).

## Step 3. One more derivative

**Lemma B.** Let h be as in Lemma A, p ≥ 2, a = (h′)^p, k_0 real. Let H, ℓ ∈ C¹(I) and
 (d) H + a·H∘h = ℓ, ℓ′ = 2k_0H + q on I.
Suppose, with constants C and some X ≥ 0,
 |H|, |ℓ| ≤ Cε, |q|, |a′| ≤ Cε(1+X), |q∘h − q| ≤ C(ε² + ε^{3/2}X).
Then |H′| ≤ C′(ε + ε^{1/2}X) on I, where C′ depends only on C, p, k_0 and the constants of Lemma A.

*Proof.* Put Y = H − ½ℓ. Then Y + aY∘h = ½(ℓ − aℓ∘h). As ℓ∘h − ℓ = ∫_u^{h(u)}(2k_0Y + k_0ℓ + q),
 (e) Y + aY∘h + k_0∫_u^{h(u)}Y = P, P = −½∫_u^{h(u)}(k_0ℓ+q) + ½(1−a)ℓ∘h.
As |h−u|, |1−a| ≤ Cε and |ℓ′| ≤ Cε(1+X),
 |P| ≤ Cε²(1+X), P′ = −½[h′(k_0ℓ+q)∘h − (k_0ℓ+q)] − ½a′ℓ∘h + ½(1−a)h′ℓ′∘h = O(ε² + ε^{3/2}X).
Put a_n = A_n^p. For a bounded function W on I the only bounded solution of Z + aZ∘h = W is RW(u) = Σ_n(−1)ⁿa_nW(u_n), because a_n → 0. By Lemma A |RW| ≤ (C/ε)sup|W|; and by summation by parts
 |RW| ≤ C sup|W| + Σa_n|W(u_n) − W(u_{n+1})| ≤ C sup|W| + C sup|W′|,
since |u_n−u_{n+1}| ≤ Cε, Σ|a_n−a_{n+1}| ≤ C. So |RP| ≤ C(ε² + ε^{3/2}X) =: S. From (e) Y = RP − k_0Σ(−1)ⁿa_n∫_{u_n}^{u_{n+1}}Y. The intervals [u_n,u_{n+1}] are disjoint and lie between u and u_+, and a_n ≤ C. So
 |Y(u)| ≤ S + C|∫_u^{u_+}|Y||, hence |Y| ≤ CS by Gronwall's lemma.
Differentiate (e): Y′ + (h′)^{p+1}Y′∘h = P′ − a′Y∘h − k_0(h′Y∘h − Y) =: W. Here |Y| ≤ Cε in the second term and |Y| ≤ CS in the third, so |W| ≤ CS. Y′ is bounded, so |Y′| ≤ (C/ε)·CS = C(ε + ε^{1/2}X). Finally H′ = Y′ + ½ℓ′ and ℓ′ = 2k_0H + q. The term |q| ≤ Cε(1+X) is of the required size. ∎

*Why this is better than Step c of NT.* There the term 2k_0H was estimated by its Lipschitz constant, which leads to C_0M_m/√m and needs m ≈ 100. Here it is kept in the equation, where it acts like a Volterra operator along the orbit. On the real line the orbit has bounded length and Gronwall's lemma is enough.

## Step 4. All derivatives

**Proposition C.** For every i there is an absolute constant K_i such that ‖F‖_{C^i(ℝ)} ≤ K_iε for large j.

*Proof.* Induction on m ≥ 1: let |F^{(i)}| ≤ K_iε for i < m (for m = 1 this is (a)). Let X = sup|F^{(m)}|, which is finite since the solution is smooth. Differentiate (8) m−1 times and put H = F^{(m−1)}, p = m+1. This is (d) on I (modulo T) with
 ℓ = −∂^{m−1}[Y^u(u,f(u)) + f′²Y^v(u,f(u))] − {∂^{m−1}(f′²F∘f) − f′^{m+1}F^{(m−1)}∘f}.
We check the hypotheses of Lemma B. The following kinds of functions occur in ℓ′.
 *Preparation.* For F = 0 we have X_u = X_v = 0, so Y^u and Y^v vanish identically as functions of (u,v), and so do their derivatives. Write Y^u = Y^u_1+Y^u_2, Y^v = Y^v_1+Y^v_2 (linear and nonlinear part). Then
 ∂^m[Y^u+f′²Y^v] = ∂^m[K(u,f(u))] + ∂^m[(f′²−1)Y^v_1(u,f(u))] + ∂^m[Y^u_2+f′²Y^v_2].
The first two terms are treated in 3, the last one in 2.
 1. *Far fields and their derivatives of order ≤ m−1 along (u,f(u)), and f′, …, f^{(m)}, f^{(m+1)}* (the last one by (ii)), minus their static values. By Lemma 2 and (6) of NT they are functionals of F ∈ C^{m−1} with values in C^{1/2}. So they are O(ε), and change by O(ε^{3/2}) in one step u → h(u). For Y^u, Y^v and their derivatives of order ≤ m−1 the static values are 0.
 1′. *Pointwise values* F^{(i)}(u), F^{(i)}(f(u)), i ≤ m−1. They are O(ε) and change by O(εX) + O(ε²) in one step.
 2. *∂^m[Y^u_2+f′²Y^v_2].* On Y^u_2 use d/du = D + (f′−1)∂_v, on Y^v_2 use d/du = f′D + (1−f′)∂_u, D = ∂_u+∂_v. ∂_vY^u and ∂_uY^v are algebraic in far fields, without F(u), F(v) (NT, before (6)); so the terms with at least one ∂_v on Y^u_2 or one ∂_u on Y^v_2 are products of a factor f^{(i)} − δ_{i1}, i ≤ m, and a derivative of order ≤ m−1, both of kind 1 and O(ε). The rest is, up to powers of f′, D^mY_2 = (dY_F − dY_0)[F^{(m)}] + products of at least two F^{(i)}, i < m, by translation invariance; dY_F is the derivative of the functional Y at F. By Lemma 2 this is O(εX) + O(ε²) in C^{1/2}. So it changes by O(ε^{3/2}X + ε^{5/2}) in one step.
 3. *The linear part of the m-th derivative of K:*
 ∂^mK(u,f(u)) = f′^mk(f−u,f−u)F^{(m−1)}(f(u)) − k(f−u,0)F^{(m−1)}(u) + (terms with F^{(i)}, i ≤ m−2, at u and f(u), and integrals of F, with coefficients of kind 1). The linear part of Y^v alone, which occurs multiplied by f′²−1, has the same form with other kernels.
 *The nonlinear terms of ℓ′.* Each of them is, up to a bounded factor (a smooth function of f′ and f−u, which changes by O(ε^{3/2}) in one step), of one of these types: a function of kind 2; or a product of two or more O(ε) factors of the kinds 1, 1′. (f^{(m+1)} always comes with a factor Y^v or, for m ≥ 2, F∘f. In the braces the term f′^{m+1}F^{(m−1)}∘f has been subtracted, so every other term has the form (product of f^{(j)}, j ≤ m, with at least one j ≥ 2)·F^{(k)}∘f, k ≤ m−2; its derivative contains F^{(k)}, k ≤ m−1, and f^{(m+1)}, but not F^{(m)}.) So F^{(m)} occurs only in kind 2, linearly, and there is no term with X². So they are O(ε(1+X)) and change by O(ε² + ε^{3/2}X) in one step.
 *The linear terms.* k(f−u,f−u) and k(f−u,0) are k_0 + O(ε), and the coefficients are of kind 1. So the pointwise terms with i = m−1 are −k_0[F^{(m−1)}∘f − F^{(m−1)}] + (kind 1, minus static value)·(kind 1′). Replace F^{(m−1)}∘f = H∘h by (ℓ−H)/a, a = 1+O(ε): this is 2k_0H − k_0ℓ + O(ε)·(kind 1′, ℓ). The remaining linear terms are smooth integrals of F, pointwise values of F^{(i)}, i ≤ m−2, and ℓ itself. All these are O(ε), so first |ℓ′| ≤ Cε(1+X); then ℓ and the other terms are Lipschitz with the constant Cε(1+X), and they change by O(ε²(1+X)) in one step. Together ℓ′ = 2k_0H + q with |q| ≤ Cε(1+X), |q∘h−q| ≤ C(ε²+ε^{3/2}X). Finally a′ = p·f′^{p−1}f″ = O(ε) by 1.
 Lemma B gives |F^{(m)}| ≤ C(ε + ε^{1/2}X) on I. By the time reflection s → −s (which exchanges f and f^{−1} and leaves (8), divided by f′², invariant; for F̃(s) = F(−s) one finds h̃(s) = −h^{−1}(−s) = s + 2πε cos θ(s) + o(ε) in C¹, so Lemmas A and B apply with the same constants) the same holds on −π ≤ θ ≤ 0. So X ≤ C(ε+ε^{1/2}X), and X ≤ 2Cε for large j. (“Large” depends on i and ϖ_0, K_i only on i.) ∎

## Step 5. End

Fix m as in Section 5 of NT. By Proposition C, ‖F‖_{C^{m+1}(ℝ)} ≤ K_{m+1}ε, which is (9a) of NT, with an absolute constant. There is no circle: m is chosen in NT only from the absolute constant C_0, before K_1, M and κ_* (NT, Section 5, “Order of the constants”). From (9a) on, Section 3 and Sections 4–7 of NT use only (a), T−π = O(ε), which is contained in (b), and (9a). They end with a contradiction. This proves Theorem 1. ∎

## Remarks
1. The number m ≈ 100 stays inside the proof but no longer appears in the hypotheses.
2. Smoothness is used only through X < ∞, that is, qualitatively.
3. The same form of the equation, with the term 2k_0H kept, should also remove m ≈ 100 from Step c of NT in the complex domain. There the orbits have length up to ½log(1/ε), so Gronwall's lemma gives a factor e^{|k_0|·length}, which has to be absorbed by the decay of A_n and of κ. This is not needed for Theorem 1.
