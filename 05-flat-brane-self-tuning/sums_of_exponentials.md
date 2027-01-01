# Sums of exponentials: for almost all coefficients, no self-tuning, for any number of scalars

**Status.** Paper proofs by Claude. Theorems J, J′ and L were read line by line by an AI system of another developer (GPT, OpenAI): "correct", no counterexample. One false remark and some small gaps in wording were found and are repaired. Proposition K was read by Gemini (Google): correct after one small repair in wording, which is made. In the readings of Theorem L and Proposition K the results used from other places were taken as given. The results rest on Theorem G′ (`smooth_potentials.md`) and Theorem H (`nearly_flat.md`). **No human has refereed any of it. Not in Lean.**
**Credit.** The elementary proof that the exceptional set of coefficients is closed, the first form of Proposition K and the example with u(0) < 0 come from GPT's reading.
**Novelty.** A literature search with an AI system found neither these statements nor a counterexample. The non-degeneracy condition is that of Kouchnirenko and Khovanskii for Newton polytopes, here for real exponents and real positive points.

## Setting

k > 0, V, T, f ∈ C^∞(ℝ^N), f > 0. Flat brane, reflection symmetry:
(1) φ′ = p,  p′ = 4kup + ∇V(φ),  u′ = 2|p|²  (y ≥ 0),
(2) ½|p|² − V(φ) = ku²,
(3) u(0) = (T + cf)(φ(0)),  p(0) = ½∇(T + cf)(φ(0)).
A solution is good if it exists for all y ≥ 0, u is bounded and u_∞ = lim u > 0. S is the set of c that have a good solution. (Usually one also asks that p is bounded. That is a smaller set.)

V(φ) = B(φ) + Σ_{i∈Λ} A_i e^{λ_i·φ}, Λ finite, λ_i ∈ ℝ^N distinct and ≠ 0, A_i ≠ 0, and B ∈ C^∞ with B and all its derivatives bounded (for example a constant).

Let P be the convex hull of 0 and the λ_i. An *outer face* is a nonempty set F ⊂ Λ, consisting of all i with λ_i on some face of P that does not contain 0. Put V_F(ψ) = Σ_{i∈F}A_i e^{λ_i·ψ}. V is **non-degenerate** if for no outer face F there is ψ ∈ ℝ^N with V_F(ψ) = 0 and ∇V_F(ψ) = 0.

**Theorem J.** (i) If V is non-degenerate, S has Lebesgue measure zero, for all smooth T and f > 0.
(ii) For given exponents λ_i, the set of (A_i) ∈ ℝ^Λ (A_i ≠ 0) for which V is degenerate is contained in a closed set of measure zero. It does not depend on B, T, f.
(iii) (Small curvature.) If V is non-degenerate, the tensions with a small curvature have length at most C·h₀^{2−δ}, as long as the slope u of the warp factor stays below a fixed bound. The exact statement is Theorem J′ below.

## Proof of (i)

**Step 1. The exponentials are bounded along a good solution.** Let m(φ) = max(1, max_i e^{λ_i·φ}). *If V is non-degenerate, m(φ(y)) is bounded on [0,∞) for every good solution.*
Suppose not. Then there are y_n → ∞ with m_n = m(φ(y_n)) → ∞. From u′ = 2|p|² we have ∫₀^∞|p|² < ∞, so η_n = ∫_{y_n}^{y_n+3}|p|² → 0, and |φ(y) − φ(y_n)| ≤ (3η_n)^{1/2} → 0 for y in J_n = [y_n, y_n+3]. Pass to a subsequence such that e^{λ_i·φ(y_n)}/m_n → w_i ∈ [0,1] for all i. As m_n → ∞, max w_i = 1. Let F = {i : w_i > 0}. Uniformly on J_n, e^{λ_i·φ(y)}/m_n → w_i.
*Two equations.* By (2), ∫_{J_n}V = ∫_{J_n}(½|p|² − ku²) is bounded. Divide by 3m_n: Σ_{i∈F}A_iw_i = 0. There are a_n in the first and b_n in the last third of J_n with |p(a_n)|², |p(b_n)|² ≤ η_n. By (1), ∫_{a_n}^{b_n}∇V = p(b_n) − p(a_n) − 4k∫_{a_n}^{b_n}up is bounded, and b_n − a_n ≥ 1. Divide by (b_n − a_n)m_n: Σ_{i∈F}A_iw_iλ_i = 0.
*A point ψ.* The vectors (λ_i·φ − t)_{i∈F}, φ ∈ ℝ^N, t ∈ ℝ, form a linear subspace of ℝ^F, which is closed. It contains (λ_i·φ(y_n) − log m_n)_{i∈F}, so also the limit (log w_i)_{i∈F}. So there are ψ, t with w_i = e^{λ_i·ψ − t} for i ∈ F. Then V_F(ψ) = 0 and ∇V_F(ψ) = 0.
*F is an outer face.* Put λ_0 = 0, and x_{i,n} = λ_i·(φ(y_n) − ψ) − (log m_n − t) for i ∈ Λ ∪ {0}. Then x_{i,n} → 0 for i ∈ F and x_{i,n} → −∞ for i ∉ F, in particular for i = 0. If there is ξ ∈ ℝ^N and a number e with λ_i·ξ = e for i ∈ F and λ_i·ξ < e for i ∈ (Λ ∪ {0})∖F, then F is an outer face, and this contradicts the non-degeneracy. If there is no such (ξ,e), then by the theorem of the alternative (Motzkin) there are numbers α_i ≥ 0 for i ∉ F, not all zero, and real numbers β_i for i ∈ F with Σ_{i∉F}α_i(λ_i,1) = Σ_{i∈F}β_i(λ_i,1). Then Σ_{i∉F}α_ix_{i,n} = Σ_{i∈F}β_ix_{i,n}. The right side tends to 0 and the left side to −∞. Contradiction. ∎

**Step 2. Cut-off.** Let s(φ) = Σ_i e^{λ_i·φ}, χ ∈ C^∞(ℝ) with χ = 1 on (−∞,1] and χ = 0 on [2,∞), and V_K = χ(s/K)V, K ∈ ℕ. On {s ≤ 2K} every e^{λ_i·φ} is at most 2K, so all derivatives of s and V of all orders are bounded there. So V_K ∈ C^∞(ℝ^N), and V_K and all its derivatives are bounded.
By Step 1 a good solution for V has s(φ(y)) < K for all y, for some K ∈ ℕ. There V_K = V in a neighbourhood, so it is a good solution for V_K, with the same T, f and c. As V_K and u are bounded, p is bounded too: |p|² = 2(V_K + ku²). By Theorem G′ (`smooth_potentials.md`), S(V_K) has measure zero. S ⊂ ∪_K S(V_K). ∎

## Proof of (ii)

There are finitely many outer faces. Fix one, F, with n elements, and let d be the dimension of its affine hull. Let K_F = {b ∈ ℝ^F : Σb_i = 0, Σb_iλ_i = 0}. The n vectors (λ_i,1) span a space of dimension d+1, so dim K_F = n − d − 1. Fix j ∈ F and let L be the span of the λ_i − λ_j, i ∈ F, dim L = d. V_F has a singular zero at some ψ if and only if (A_i e^{(λ_i−λ_j)·ψ})_{i∈F} ∈ K_F, and here ψ may be replaced by its orthogonal projection to L. So the degenerate (A_i)_{i∈F} form the image of the smooth map L × K_F → ℝ^F, (ψ,b) ↦ (b_ie^{−(λ_i−λ_j)·ψ}). The dimension of L × K_F is n − 1, so the image D_F has measure zero.
Let D be the set of all A ∈ ℝ^Λ with A|_F ∈ D_F for some outer face F. It is a finite union of cylinders of measure zero, and contains the degenerate coefficients. *D is closed.* Let A^{(q)} → A, A^{(q)} ∈ D. For a subsequence the face F is the same, with points ψ_q. Divide e^{λ_i·ψ_q}, i ∈ F, by their maximum over F, and pass to limits w_i ∈ [0,1], max w_i = 1. Then Σ_FA_iw_i = 0 and Σ_FA_iw_iλ_i = 0. Let F′ = {i ∈ F : w_i > 0}. As in Step 1, w_i = e^{λ_i·ψ − t} on F′ for some ψ, t, and there is a linear function that is constant on the λ_i, i ∈ F′, and smaller on those with i ∈ F∖F′. So F′ belongs to a face of the face F, hence to a face of P that does not contain 0, and A|_{F′} ∈ D_{F′}. So A ∈ D. ∎

## Theorem J′: small curvature

Now let the slices of the brane be de Sitter with Hubble rate h ≥ 0, as in `nearly_flat.md`: with a(0) = 1, u = −a′/(ka),
(1′) φ′ = p,  p′ = 4kup + ∇V(φ),  u′ = 2|p|² + h²/(ka²),  (2′) ½|p|² − V(φ) + h²/(ka²) = ku²,
(3′) u(0) = U(φ(0),c), p(0) = ½∇U(φ(0),c), U ∈ C^∞(ℝ^N×ℝ), ∂_cU > 0.
Time s = ∫u dy, a = e^{−ks}, S = (1/2k)log(1/h₀) (that is a² = h₀). For R, M ≥ 1 let S_M(h₀,R) be the set of c ∈ [−R,R] for which there are 0 ≤ h ≤ h₀ and a solution of (1′)–(3′) on 0 ≤ s ≤ S with |φ(0)| ≤ R, u(0) ≥ 1/R and u ≤ M. (Regularity further inside is not needed. u ≤ M says that the extrinsic curvature of the slices stays below a fixed scale until the warp factor has reached a² = h₀.)

**Theorem H\*.** Let V ∈ C^∞(ℝ^N) have bounded derivatives of every order ≥ 2. For all R, M ≥ 1, δ > 0 there is C with |S_M(h₀,R)| ≤ C·h₀^{2−δ}, 0 < h₀ ≤ 1.
*Proof.* In the proof of Theorem H regularity is used only in Steps 4 and 5, to get u ≤ C(1+S) and D = ∫₀^S|P|²ds ≤ C log(2+S) on [0,S]. Here u ≤ M is assumed, and 2D ≤ log(u(S)/u(0)) ≤ log(RM). The other steps are unchanged. ∎

**Theorem J′.** Let V = B + Σ A_ie^{λ_i·φ} be non-degenerate. For all R, M ≥ 1, δ > 0 there is C with |S_M(h₀,R)| ≤ C·h₀^{2−δ}, 0 < h₀ ≤ 1.
*Proof.* It is enough to show: *there are K and h_* ∈ (0,1] such that s(φ) < K on [0,S] for every solution in the definition of S_M(h₀,R) with h₀ ≤ h_*.* Then these are solutions for V_K, which has bounded derivatives, and Theorem H\* applies to V_K.
Suppose this fails. Then there are h_{0,n} → 0, solutions on [0,S_n], and intervals J_n ⊂ [0,S_n] of length 1 such that m_n = max over J_n of m(φ) → ∞. Shift J_n to [0,1]. Use P = p/u, ℓ = log u, β = h²/(ka²u²), g = e^{−2ℓ}∇V. We have ∫_{J_n}|P|² ≤ ½log(RM), ℓ ∈ [−log R, log M], β → 0 uniformly, and
½|P|² − e^{−2ℓ}V + β = k,  (uP)_s = 4kuP + ug.
The functions φ_n − φ_n(0) are bounded in H¹(0,1) and the ℓ_n are bounded and nondecreasing. After passing to a subsequence φ_n − φ_n(0) converges uniformly to a continuous function, ℓ_n converges almost everywhere, and e^{λ_i·φ_n(0)}/m_n converges. So e^{λ_i·φ_n(s)}/m_n → w_i(s) uniformly, w_i is continuous, for each i either w_i > 0 on [0,1] or w_i = 0 on [0,1], and max_{i,s}w_i(s) = 1. Let F = {i : w_i > 0} ≠ ∅.
For every interval I ⊂ [0,1], ∫_Ie^{−2ℓ_n}V ds is bounded. Divide by m_n and let n → ∞: ∫_Ie^{−2ℓ}Σ_FA_iw_i ds = 0. So Σ_FA_iw_i(s) = 0 for all s.
Let I = [s₁,s₂] and small ε > 0. For each n there are a_n ∈ [s₁,s₁+ε], b_n ∈ [s₂−ε,s₂] with |P(a_n)|², |P(b_n)|² ≤ log(RM)/ε. So ∫_{a_n}^{b_n}ug ds is bounded in n. The integrand ug/m_n is bounded uniformly in n, so the two missing pieces of I contribute at most Cε. Divide by m_n and let n → ∞: |∫_Ie^{−ℓ}Σ_FA_iw_iλ_i ds| ≤ Cε. Let ε → 0: the integral is 0. So Σ_FA_iw_i(s)λ_i = 0 for all s.
Now fix s. As in Step 1 of the proof of (i), applied to the sequence φ_n(s) and the numbers m_n → ∞, F is an outer face and w_i(s) = e^{λ_i·ψ − t} on F. So V_F has a singular zero at ψ. Contradiction. ∎

*Relation to (i).* For the good flat solutions with u(0) > 0, (i) follows again with h₀ → 0 and a union over R, M. It does not follow for all: u(0) can be negative. Example: N = k = 1, W = 1 − 2e^{−x}, V = W′²/8 − W², T = W, f = 1, c = 0, x = log(1+y), u = W runs from −1 to 1. So the proof of (i) by Theorem G′ is needed.

## Proposition K: some degenerate cases

Let ℝ^N = ℝ × ℝ^{N−1} ∋ (x,z) and
V(x,z) = B(x) + e^{αx}Q(z), α > 0, Q(z) = Σ_{i∈Λ}A_ie^{μ_i·z}, A_i ≠ 0, μ_i distinct,
with B and all its derivatives bounded. Assume
(a) Q ≥ 0 everywhere;
(b) there is x₀ with B′(x) ≥ 0 for x ≥ x₀ (for example B constant);
(c) 0 lies in the affine hull of the μ_i;
(d) for every F ⊊ Λ that belongs to a proper face of the convex hull of the μ_i, Q_F = Σ_FA_ie^{μ_i·z} has no point with Q_F = 0 and ∇Q_F = 0.
Q itself may have such points: V may be degenerate, as for Q = cosh z − 1.

**Proposition K.** Then S has measure zero for all smooth T, f > 0, and the conclusion of Theorem J′ holds.

*Proof.* The exponents are λ_i = (α,μ_i). By the proofs above it is enough to show that x is bounded above along a good solution, and uniformly bounded above for the solutions in Theorem J′. Indeed, suppose then that m → ∞ along a sequence as in Step 1 (or as in the proof of J′), with limits w_i and F = {w_i > 0}. F is an outer face and V_F has a singular zero ψ = (ψ₀,ζ), so Q_F(ζ) = 0 and ∇Q_F(ζ) = 0. By (d), F = Λ. So αx_n + μ_i·z_n − log m_n converges for every i. By (c) there are numbers θ_i with Σθ_i = 1, Σθ_iμ_i = 0. So αx_n − log m_n converges and x_n → ∞. Contradiction.
*Flat case.* Let q = x′. Where x ≥ x₀, q′ = 4kuq + B′(x) + αe^{αx}Q(z) ≥ 4kuq. Suppose that q(y₁) > 0 and x(y₁) ≥ x₀ for some y₁. Then q stays positive and x stays ≥ x₀, so q(y) ≥ q(y₁)exp(4k∫_{y₁}^yu) → ∞ exponentially. This contradicts ∫q² < ∞. So q ≤ 0 whenever x ≥ x₀, and x ≤ max(x(0),x₀).
*Small curvature.* On the interval 0 ≤ s ≤ S, that is 0 ≤ y ≤ Y, we have u ≥ 1/R, u ≤ M and ∫₀^Yq²dy ≤ M/2. Let y₁ be the infimum of the points with x ≥ x₀ and q > 0 (if there are none, x ≤ max(R,x₀)). On [0,y₁] x ≤ max(R,x₀). On (y₁,Y] q > 0, x ≥ x₀ and q′ ≥ γq, γ = 4k/R. So q(r) ≤ e^{−γ(Y−r)}q(Y), and for r ≤ t, q(r) ≤ e^{−γ(t−r)}q(t). Hence (∫_{y₁}^Yq)² = 2∫q(t)∫_{y₁}^tq(r)dr dt ≤ (2/γ)∫q² ≤ M/γ, and x ≤ max(R,x₀) + (M/γ)^{1/2}. ∎

*(b) matters.* For N = 2, Q = cosh z − 1 and B = W′²/8 − W² (k = 1) with W = 3 − 2e^{−x} for x ≥ 0, there is a good solution with z = 0, x = log(1+y) → ∞. Here B′ < 0 for large x. So m is not bounded along good solutions. This case is Theorem L below.

## Theorem L: two scalars that run away along a valley

The setting is that of Theorem J, with N = 2, φ = (x,z) ∈ ℝ²; "good" here includes that p is bounded. Let
V(x,z) = B(x) + e^{αx}Q(z), α > 0, Q(z) = Σ_{i=1}^nA_ie^{μ_iz}, n ≥ 2, A_i ≠ 0, μ_i distinct. Assume
(a) Q ≥ 0, and Q″ > 0 at every zero of Q;
(b) min μ_i ≤ 0 ≤ max μ_i;
(c) B is smooth, B and all its derivatives are bounded, B″(x) → 0 for x → ∞, and either B′(x) ≥ 0 for all large x, or B′(x) ≤ −c₁e^{−βx} for all large x, with some c₁, β > 0.
The conditions in (c) for large x hold if B is there a constant plus a finite sum of exponentials e^{−β_jx}, β_j > 0. (That B is smooth and bounded with all its derivatives on the whole line is a separate assumption.) Example: Q = cosh z − 1.

**Theorem L.** S has Lebesgue measure zero.

### Proof of Theorem L

If B′ ≥ 0 for large x, this is Proposition K. (Its condition (c) holds because n ≥ 2, and (d) because a proper face of an interval is one point.) So let B′(x) ≤ −c₁e^{−βx} for large x. By the proof of Proposition K the exponentials in V are bounded along every good solution with x bounded above, and by Theorem G′ and a cut-off (proof of Theorem J) the c with such a solution form a set of measure zero. From now on we consider good solutions with limsup x = ∞. C, c, … denote positive constants that may depend on the solution, but not on X, a, b, y₀ below, unless this is said.

**Step 1. The valleys.** By (b), Q has a positive lower bound for large |z|: the terms with the largest and the smallest exponent dominate and are positive by (a), or are constant. So Q has finitely many zeros z*, and there are δ, κ, C_Q > 0 such that near each zero, with ζ = z − z*, |ζ| ≤ δ,
Q″ ≥ κ,  ζQ′(z) ≥ κζ²,  ½κζ² ≤ Q ≤ C_Qζ²,  |Q′| ≤ C_Q|ζ|,
and Q ≥ q₀ > 0 outside these neighbourhoods. By (2), e^{αx}Q = V − B is bounded along the solution. So if x ≥ X on an interval and X is large, then z stays near one zero z* on this interval, and ζ² ≤ Ce^{−αX}.

**Step 2. Decay in the valley.** Let u_* > 0, u_* ≤ u ≤ M for y ≥ y_*. Let [a,b] ⊂ [y_*,∞) be an interval with x ≥ X. w = ζ² satisfies there
w″ − 4kuw′ = 2ζ′² + 2e^{αx}ζQ′(z) ≥ Kw,  K = 2κe^{αX}.
Let ν > 0 with ν² + 4kMν ≤ K. The function W = w(a)e^{−ν(y−a)} + w(b)e^{−ν(b−y)} satisfies W″ − 4kuW′ ≤ KW and W ≥ w at both ends. By the maximum principle w ≤ W on [a,b]. If b = ∞, then w ≤ w(a)e^{−ν(y−a)}, because w is bounded (let b → ∞).

**Step 3. x → ∞.** Fix a large X. We show that x ≥ X for all large y. Suppose not. Since limsup x = ∞, there are arbitrarily late a < e < b with x(a) = x(b) = X, x(e) = X+1 and x ≥ X on [a,b]. Let η = η(a) = ∫_a^∞|p|²dy; it tends to 0 for a → ∞. The interval [a,b] is chosen after X, ν and t₁ below. Let τ = min(y−a,b−y). Then |x(y) − X| ≤ (ητ)^{1/2}, and by Step 2 ζ² ≤ Ce^{−ντ}. So
αe^{αx}Q ≤ C exp(α(X + (ητ)^{1/2}) − ντ),  −B′(x) ≥ c₁exp(−β(X + (ητ)^{1/2})).
There is t₁, depending on X but not on a and b, such that αe^{αx}Q ≤ −½B′(x) if η ≤ 1 and τ ≥ t₁. Let a be so late that (ηt₁)^{1/2} ≤ ½. Then x ≤ X + ½ where τ ≤ t₁, so a + t₁ < e < b − t₁ =: b₁. On [a+t₁,b₁], q = x′ satisfies
q′ = 4kuq + B′(x) + αe^{αx}Q(z) < 4kuq.
As x(e) = X+1 and x(b₁) ≤ X+½, q is negative somewhere in [e,b₁]. Once q < 0, it stays negative up to b₁, and |q|′ ≥ 4ku_*|q|. Let d ≥ e be the infimum of the points of [e,b₁] with q < 0. Then x(d) ≥ X+1, so ½ ≤ ∫_d^{b₁}|q| ≤ |q(b₁)|/(4ku_*), that is |q(b₁)| ≥ 2ku_*. For all y, |q′| ≤ C, because u, p, B′ and e^{αx}Q = V − B are bounded. So |q| ≥ ku_* on [b₁, b₁ + ku_*/C], and η ≥ ∫q² ≥ (ku_*)³/C, which does not depend on a. This is a contradiction for late a. As X was arbitrary, x → ∞.

**Step 4. The tail.** By Step 3 the solution has x ≥ X, |ζ| ≤ δ for all y ≥ y₁(X), with one z*. By Step 2 with b = ∞, |ζ| decays exponentially there, and x grows at most like y^{1/2}. So e^{αx}(|ζ| + ζ²) → 0. Hence for all X, ε > 0 there is an integer n₀ with
(4) x ≥ X, |ζ| ≤ δ, e^{αx}(|ζ| + ζ²) ≤ ε for all y ≥ n₀, u(n₀) ≥ ½u_∞.
For a rational u_* > 0 choose X and ε, depending on u_*, k and V only, as in Step 5, and fix this choice before n₀ and R. Let 𝒯 = 𝒯(z*,u_*,n₀,R) be the set of good solutions that satisfy (4), u(n₀) ≥ u_*, and |φ|, |p|, |u| ≤ R on [0,n₀], |p|, |u| ≤ R everywhere, |c| ≤ R. The good solutions with limsup x = ∞ lie in countably many such sets. So it is enough to show that the c belonging to one 𝒯 form a set of measure zero. In the rest of the proof C depends only on 𝒯.

**Step 5. A quadratic inequality at the time n₀.** For two solutions in 𝒯 write δ for "2 minus 1" (δφ, δp, δu, δx, δz), and
D₁₂ = δu − 2p₁·δφ,  𝓑 = V(φ₂) − V(φ₁) − ∇V(φ₁)·δφ,  Q₁₂ = |δp|² + 2k(δu)² + 2𝓑,  ω = exp(−4k∫_{n₀}^yu₁).
Then (ωD₁₂)′ = ωQ₁₂ (`convex_potentials.md`, Section 1; it follows from (1) and (2)).
*Claim.* 𝓑 ≥ −½Λ|δφ|² for y ≥ n₀, with Λ = 4k²u_*², if X is large and ε small.
The part of B is at least −½ sup_{x≥X}(−B″)₊(δx)², and sup_{x≥X}|B″| → 0 for X → ∞. The part of e^{αx}Q is
e^{αx₁}[e^{αδx}Q(z₂) − Q(z₁) − αδxQ(z₁) − Q′(z₁)δz].
If |δx| ≥ 1, it is at least −e^{αx₁}[(1 + α|δx|)Q(z₁) + |Q′(z₁)||δz|] ≥ −Cε(1 + |δx| + |δz|) ≥ −Cε|δφ|², by (4), Q ≥ 0, |δz| ≤ 2δ and |δφ| ≥ 1.
If |δx| ≤ 1, use e^{αδx} ≥ 1 + αδx and Q ≥ 0. It is at least
e^{αx₁}[Q(z₂) − Q(z₁) − Q′(z₁)δz + αδx(Q(z₂) − Q(z₁))] ≥ e^{αx₁}[½κ(δz)² − α|δx||δz|q̄], q̄ = max|Q′| between z₁ and z₂,
and this is at least −Ce^{αx₁}q̄²(δx)² ≥ −Ce^{αx₁}max(ζ₁²,ζ₂²)(δx)² ≥ −Cε(δx)², as e^{αx₁} ≤ e^αe^{αx₂}. ∎(Claim)
Put g = 2ku₁(n₀). As u₁ is nondecreasing, g² − 4ku₁g ≤ −4k²u₁(n₀)² ≤ −Λ for y ≥ n₀. With η = δφ, 2gη·η′ ≤ |η′|² + g²|η|², so
(ωg|η|²)′ ≤ ω(|δp|² − Λ|η|²) ≤ ωQ₁₂ = (ωD₁₂)′.
ω decays exponentially and δφ, D₁₂ grow at most linearly. Integrate from n₀ to ∞: D₁₂(n₀) ≤ g|δφ(n₀)|² ≤ C₁|δφ(n₀)|², C₁ = 2kR. Exchanging the solutions, D₂₁ ≤ C₁|δφ|² at n₀.

**Step 6. Back to the brane.** All in this paragraph at y = n₀. D₁₂ + D₂₁ = 2δp·δφ, so δp·δφ ≤ C₁|δφ|². Put τ = φ + (C₁φ − p) ∈ ℝ². Then
|δτ|² = |δφ|² + |C₁δφ − δp|² + 2δφ·(C₁δφ − δp) ≥ |δφ|² + |C₁δφ − δp|².
So |δφ| + |δp| ≤ C|δτ|, and −C|δτ|² ≤ 2δp·δφ − D₂₁ = D₁₂ ≤ C|δτ|². As δu = D₁₂ + 2p₁·δφ and τ is bounded on 𝒯, also |δu| ≤ C|δτ|.
On [0,n₀] both solutions stay in the compact convex set |φ|, |p|, |u| ≤ R, where the right side of (1) is Lipschitz. So |δφ| + |δp| + |δu| ≤ C|δτ| on [0,n₀], and |Q₁₂| ≤ C|δτ|². From (ωD₁₂)′ = ωQ₁₂ on [0,n₀], |D₁₂(0)| ≤ C|δτ|². By (3) and Taylor's formula,
D₁₂(0) = (c₂ − c₁)f(φ₂(0)) + O(|δφ(0)|²),
and f is bounded below on |φ| ≤ R. So |c₂ − c₁| ≤ C|δτ|². In particular τ determines c, and c is a function of τ on a bounded subset of ℝ² with |c(τ) − c(τ′)| ≤ C|τ − τ′|². By a lemma of Ferry (Fathi, Figalli and Rifford, arXiv:0711.1359, Lemma A.3: for D ⊂ ℝ^N, N ≤ 2, and g : D → ℝ with |g(x) − g(x′)| ≤ C|x − x′|², g(D) has measure zero) the values of c form a set of measure zero. ∎

## Remarks

1. *A simple case.* If on every outer face the λ_i are affinely independent, then K_F = 0 and V is non-degenerate for all A_i ≠ 0. For N = 2 and exponents in general position this holds whenever no three λ_i lie on an edge of P that does not contain 0.
2. If all A_i > 0 or all A_i < 0, V is non-degenerate, as V_F ≠ 0. (For B = const and all A_i < 0 more is true: only constant solutions are good.)
3. Good solutions with φ → ∞ exist: N = 1, W = w₀ − be^{−φ}, V = ⅛W′² − kW², u = W, p = ½W′. So the theorem is not empty at infinity.
4. *Two different sides.* Theorem H″ with h₀ → 0 replaces Theorem G′ when the two sides have potentials V_±, both non-degenerate, and the brane function U(φ,c), ∂_cU > 0, is general, for the solutions with u > 0 at the brane on both sides. Step 1 is applied on each side.
5. *What is left.* The case of more than two scalars that run away along a valley, and ridges (Q ≤ 0) instead of valleys, are treated in `valleys_and_ridges.md`. Not covered are, for example, valleys with zeros of Q of higher order, and zeros near which Q changes sign. Such coefficients are not generic, but symmetry or supersymmetry can force them.
6. *Contrast.* The potentials of Theorem 4 of `two_scalars.md`, for which S contains an interval, have infinitely many separate features. Theorem J says that finitely many exponentials with generic coefficients cannot do this.
7. *Where N = 2 is used in Theorem L:* only in the last lemma.
8. *Why u ≤ M in Theorem J′.* For potentials with bounded second derivatives Theorem H needs no such assumption. For exponentials there are solutions with h > 0 that are regular at the horizon but follow for a long time a scaling solution (P constant), on which u grows like a power of 1/a. For them the constants above are not uniform. For N = 1 and one exponential, linearization at the scaling solution suggests that the starting slope P(0) must be tuned to a power of h₀ that is at least 4 to follow it down to a horizon of size h₀. We have no proof in general.
