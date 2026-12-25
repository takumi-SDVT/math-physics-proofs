# Two measure-zero theorems for flat branes with bulk scalars

**Status.** Theorem B is proved in Lean 4 (folder `lean/`). Theorem A and the Corollary are paper proofs, read line by line by a second AI system (Gemini); six small gaps found there are filled. No human has refereed them.

## Main results, and what is already known

The results, with the notation of Section 0:
- **Theorem A** (any number of scalars, every smooth V): the set of c that have a good solution with φ converging has measure zero. The literature search of 25 December 2026 found no version of this. "Not found" is not a proof of novelty.
- **Corollary**: for analytic V, the same for all good solutions that stay in a bounded region.
- **Theorem B** (one scalar, every C² V): the set of all c that can be hidden has measure zero, and there are countably many non-stationary good solutions. This has been proved in Lean 4 (folder `lean/`, theorem `hiddenG_null`).

**Theorem B is partly known, in the language of cosmology.** Put t = −y, θ = 4ku, φ_R = (16k/3)^{1/2} φ and U = −(16k/3)V. Then (1), (2) become the equations of a flat isotropic universe with mean curvature θ and potential U: φ_R'' = −θφ_R' − U', θ' = −(3/2)φ_R'², θ²/3 = ½φ_R'² + U. Good solutions become solutions with θ bounded, and bounded away from zero, towards the past.
- Ringström, arXiv:2505.00429, Proposition 10.8 and Remark 10.9: U ∈ C^∞, U ≥ 0, U'' ≠ 0 wherever U' = 0, and U → ∞ at both ends. If θ is bounded to the past, φ converges to a critical point with U'' < 0, and each such point is reached by two solutions up to time translation. The initial data of these solutions lie in countably many submanifolds of codimension one.
- Foster, gr-qc/9806098, Theorem 1: U ∈ C³, U ≥ 0. For almost all initial data φ is unbounded to the past.
- Giambò, Giannoni, Magli, arXiv:0802.0992, Theorem 3.7: the collapsing case, for C² potentials bounded below with isolated critical points and further conditions. For almost all initial data a singularity forms.
- Csáki, Erlich, Grojean, Hollowood, hep-th/0004133, Section 5 (read in the original): the closest result about branes. One scalar, brane action T·f(φ), no reflection symmetry assumed. If gravity is localized and there is no singularity, only isolated values of T are allowed, and their number is bounded in terms of the critical points of V with V < 0 and V'' ≥ 0, their (5.30). So "one scalar, regular solutions need fine-tuning" has been known since 2000. Their argument assumes a power law for the graviton zero mode at infinity, from which φ tends to a constant; it rebuilds the superpotential from its Taylor series at that point, which needs an analytic superpotential; and the discreteness is stated as generic, by counting two equations for φ_0 and T. On one point they cover more: Theorem B assumes reflection symmetry.
- Nitti, Silva Pimenta, Steer, arXiv:1711.10969, Section 3.1 (read in the original): several scalars, no brane, V analytic, near a critical point with no massless direction. At a minimum of V the superpotential with only attractive directions has no continuous deformation. Requiring this one leaves at most a discrete set. At a saddle they note that only special initial conditions reach the point. Theorem A turns this picture into a statement about c, for every critical point, degenerate ones included, and for V only smooth.

What Theorem B adds to the physics result of 2000 and to the cosmology theorems:
1. A complete proof, with no assumption on how φ behaves far away. φ may run to infinity.
2. Every C² potential: degenerate or non-isolated critical points, no sign or growth condition.
3. The conclusion holds without exception for every T and f > 0, not only for generic ones. The conclusion is measure zero. It is weaker than "isolated values": for special T and f that are only C², we do not exclude an uncountable set of measure zero. What is countable without exception is the set of non-stationary good solutions, up to translation.
4. The step from solutions to c. Measure zero in the space of initial data does not by itself give measure zero for c.
5. A proof checked in Lean.

**Ingredients that are known.** Stable sets of conformally symplectic systems are isotropic under hyperbolicity conditions (for example Arnaud, arXiv:2603.00758, Proposition 3). In Theorem A the corresponding step is the vanishing of α, without a hyperbolicity assumption. The convergence used in the Corollary is of the type of Simon's theorem (1983), as described by Choi and Hung, arXiv:2405.17510, equation (1.2); we have not been able to read Simon's paper. We give a direct proof.

**Convergence is a real assumption in Theorem A.** Haraux and Jendoubi, arXiv:1502.06841, Theorem 9.1.1, give a smooth function ϕ on ℝ² with a solution of φ' = −∇ϕ that winds onto the whole unit circle. Take W = 2 − ϕ, V = ⅛|∇W|² − kW², φ' = ½∇W and u = W(φ). This solves (1) and (2) for any W, u → 2, and φ winds onto the circle. (Checked symbolically: `checks/nonconvergent_example.py`.) With T = W it is a good solution for c = 0. This is not a counterexample to measure zero: all solutions of this family give the single value c = 0.

## 0. Setting

k = κ²/6 > 0. The spacetime metric is a(y)² η + dy² on each side of the brane, with a > 0, y ∈ [0,∞), and reflection symmetry. Field space: an N-dimensional smooth, second countable manifold F with a smooth positive definite metric G. V, T, f : F → ℝ with f > 0; V is at least C², so that the system (1) below has unique solutions. For c ∈ ℝ put U_c = T + c f.
Write H = a'/a, u = −6H/κ² = −H/k, and p_i = G_ij φ'^j. In local coordinates let h(φ,p) = ½ G^{ij} p_i p_j − V(φ). The field equations for y > 0 are

(1) φ'^i = ∂h/∂p_i,  p_i' = −∂h/∂φ^i + 4k u p_i,  u' = 2|p|²,
(2) h(φ,p) = k u².

(1) is φ'' + 4Hφ' = ∇V and H' = −κ²|φ'|²/3. (2) is 6H² = κ²(½|φ'|² − V). (2) is preserved by (1). The brane conditions H(0+) = −κ²U/6 and φ'(0+) = ½∇U become

(3) u(0) = U_c(φ(0)),  p(0) = ½ dU_c(φ(0)).

**Good solution for c:** a solution of (1), (2), (3) on [0,∞) with bounded Riemann curvature and ∫_0^∞ a² dy < ∞.
**S** = set of c that have a good solution. **S_conv** = set of c that have a good solution for which φ(y) converges to a point of F as y → ∞.

**Consequences used below.** In an orthonormal frame the Riemann components are −H² and −(H' + H²), so bounded curvature makes H, and hence u, bounded. Since u' ≥ 0, u increases to a limit u_∞, and ∫|p|² dy = (u_∞ − u(0))/2 < ∞. If u_∞ ≤ 0 then a' ≥ 0 and ∫a² = ∞. Hence u_∞ > 0. Only "u bounded and u_∞ > 0" is used from here on.
A solution is *stationary* if p ≡ 0. By uniqueness for (1), this holds as soon as p = 0 and dV = 0 at one time. For a non-stationary solution the zeros of p are therefore isolated, because p' = dV ≠ 0 there, and u is strictly increasing.

**Matching lemma.** Let γ be a C¹ curve (or C¹ submanifold) in (φ,p,u)-space on whose tangent vectors, at a point q, the form α = du − 2 p_i dφ^i vanishes. Let C(φ,p,u) = (u − T(φ))/f(φ). If q satisfies (3) for some c, then c = C(q), and q is a critical point of C restricted to γ.
*Proof.* c = C(q) is the first half of (3). Then f dC = du − dT − C df = du − dU_c = du − 2p_i dφ^i = α at q, by the second half of (3). ∎

**Solution curves satisfy the hypothesis**: α = 2|p|² − 2|p|² = 0 along (1).

---

## 1. Theorem B (one scalar, general potential, statement about c)

**Theorem B.** Let N = 1 and V, T, f ∈ C². Then S has Lebesgue measure zero. More precisely, up to translation in y there are at most countably many non-stationary good solutions of (1), (2), and S is contained in the union of the sets of critical values of countably many C¹ functions of one real variable.

*Reduction to an interval.* F has countably many connected components, and a solution stays in one of them, so we may take F connected. If F is a circle, lift V, T, f and the solution to the universal cover ℝ; this does not change S. In the arc-length coordinate, G = 1 and F = J is an open interval (possibly infinite or with finite ends). Then φ' = p, p' = 4kup + V'(φ), u' = 2p², p² = 2(V(φ) + k u²).
Put w = −V/k. Then u² ≥ w(φ) always, with equality exactly when p = 0.

**Lemma 1 (turning only on new ground).** Let a non-stationary solution have u(s') > 0, s' < s and φ(s') = φ(s). Then p(s) ≠ 0.
*Proof.* If p(s) = 0, then w(φ(s)) = u(s)² > u(s')² ≥ w(φ(s')) = w(φ(s)). Contradiction. ∎

**Lemma 2 (eventual monotonicity).** For a non-stationary good solution, p has finitely many zeros in {u > 0}. So φ is eventually strictly monotone and tends to a limit e in the closure of J in [−∞,∞].
*Proof.* Zeros of p are isolated and p changes sign at each. Suppose there are infinitely many, s_1 < s_2 < …, with u(s_1) > 0. They tend to infinity. φ is strictly monotone on each [s_n, s_{n+1}] and the directions alternate. Let A be the interval between φ(s_1) and φ(s_2). By Lemma 1, φ(s_{n+2}) lies strictly beyond φ(s_n) on the same side: otherwise φ(s_{n+2}) would lie in the range of φ on [s_n, s_{n+1}]. So every pass n covers A. At a given φ ∈ A, |p| = (2(V(φ) + k u²))^{1/2} increases with the pass, because u > 0 increases. Hence ∫_{s_n}^{s_{n+1}} p² dy ≥ ∫_A |p_n| dφ ≥ ∫_A |p_1| dφ > 0 for all n, and ∫p² dy = ∞. Contradiction. ∎

By the symmetry φ → −φ it is enough to count solutions that are eventually increasing. For such a solution take b < e and a time after which u > 0, p > 0 and φ ≥ b. There the orbit is a graph u = u(φ), p = p(φ) > 0 on [b,e), with du/dφ = 2p and p = (2(V + ku²))^{1/2}, and

(4) ∫_b^e dφ/p(φ) = ∞ (it is the elapsed time).

Call this graph a *tail over b with end e*. Two tails that agree at one φ come from the same solution up to translation.

**Lemma 3 (at the end).** If e ∈ J, then p → 0, V'(e) = 0 and V''(e) ≥ 0.
*Proof.* p² → 2(V(e) + ku_∞²), and the limit is 0 because φ is bounded and p > 0. Then p' → V'(e), which must be 0. If V''(e) < 0, then V' > 0 just to the left of e. There p' = 4kup + V' > 0, so p cannot decrease to 0. ∎

**Lemma 4 (one tail per end).** Two different tails over b cannot have the same end e. This includes e = sup J.
*Proof.* Say u_1 < u_2 on [b,e), so p_1 < p_2. With D = u_2 − u_1,
dD/dφ = 2(p_2 − p_1) = 4k(u_2² − u_1²)/(p_1 + p_2) ≥ 4k u_1(b) D/p_2.
By (4), D → ∞. But u_1, u_2 are bounded. Contradiction. ∎

**Lemma 5 (ends are spaced).** Let two tails over b have ends e_1 < e_2 in J, with u_i(b) ≥ m > 0. Put ν = 4km. Then V''(ξ) ≤ −ν²/4 for some ξ ∈ [e_1, e_2].
*Proof.* Let L = max(0, max_{[e_1,e_2]}(−V'')) and suppose L < ν²/4. The second solution passes φ = e_1 with p > 0. From then on let x = φ − e_1 ≥ 0. Since V'(e_1) = 0, V'(φ) ≥ −Lx, so p' ≥ νp − Lx. For r = p − (ν/2)x we get r' = p' − (ν/2)p ≥ (ν/2)p − Lx ≥ (ν/2)p − (ν²/4)x = (ν/2) r, and r > 0 at x = 0. So p > (ν/2)x for all later times, while p → 0 and x → e_2 − e_1 > 0. Contradiction. ∎

**Counting.** Fix rational b < R in J and m = 1/n. Consider the tails over b with u(b) ≥ m and end e ≤ R. Their ends are distinct (Lemma 4). At each end V'' ≥ 0 (Lemma 3), and between any two ends V'' ≤ −ν²/4 somewhere (Lemma 5). V'' is uniformly continuous on [b,R], so the ends are a fixed distance apart, and there are finitely many. For the end sup J there is at most one tail over b (Lemma 4). Every eventually increasing non-stationary good solution has a tail counted by some (b, R, n), or a tail over a rational b with end sup J. So there are countably many. ∎

**Proof of Theorem B.**
*Non-stationary solutions.* Let c ∈ S have a non-stationary good solution. Up to translation it is part of one of countably many maximal solution curves O_j : I_j → ℝ³. The starting point lies on O_j. By the Matching lemma c is a critical value of the C¹ function C∘O_j on the interval I_j.
*Stationary solutions.* Here p = 0, V'(φ_0) = 0, V(φ_0) = −ku² < 0 and u = u_∞ > 0. On the open set {V < 0} let g = ((−V/k)^{1/2} − T)/f, a C¹ function. By (3), c = g(φ_0) and T'(φ_0) + c f'(φ_0) = 0, so f g' = −V'/(2k(−V/k)^{1/2}) − T' − g f' = 0 at φ_0. So c is a critical value of g.
The set of critical values of a C¹ function on an open subset of ℝ has measure zero, and a countable union of null sets is null. ∎

---

## 2. Theorem A (any number of scalars, convergent solutions)

**Theorem A.** Let N ≥ 1 and let G, V, T, f be C^∞. Then S_conv has Lebesgue measure zero.
No non-degeneracy of critical points of V is assumed.

Two standard theorems are quoted.
(CS) *Center-stable manifold theorem* at an equilibrium, C^r version for every finite r.
(Sard) For a C^r function on a d-dimensional manifold with r ≥ max(d,1), the critical values have measure zero.

**Step 1 (the end point).** Let φ → φ_∞ ∈ F. Then |p|² → 2(V(φ_∞) + ku_∞²). Since ∫|p|² < ∞, the limit is 0, so p → 0 and V(φ_∞) = −ku_∞² < 0. Then p_i' → ∂_iV(φ_∞), so dV(φ_∞) = 0. The solution converges to a point of
𝓔 = {(φ,0,u) : dV(φ) = 0, V(φ) = −ku², u > 0}.

**Step 2 (dimension count).** Let M be the hypersurface (2). Near e = (φ_*,0,u_*) ∈ 𝓔 it is smooth with coordinates (φ,p), because u = (h/k)^{1/2} and h(φ_*,0) = ku_*² > 0. In normal coordinates at φ_* the linearization on M is δφ' = δp, δp' = 4ku_* δp + Hess V δφ. Its eigenvalues solve μ² − 4ku_* μ − λ = 0, with λ running over the N eigenvalues of Hess V. If λ ≥ 0, exactly one root has Re μ ≤ 0. If λ < 0, both roots have Re μ > 0. So the center-stable dimension is d = #{λ ≥ 0} ≤ N.

**Step 3 (local manifold).** Fix r ≥ N and 0 < ε < ku_*. By (CS) there are a neighbourhood 𝒰 of e in M and a C^r submanifold W ⊂ M of dimension d that contains every point whose forward orbit stays in 𝒰. Shrink 𝒰 so that u ≥ u_*/2 on 𝒰. W is the graph of a C^r map with small derivative over the center-stable subspace, invariant for the vector field cut off outside a neighbourhood containing 𝒰. The linear part on that subspace has no eigenvalue with positive real part. Let z ∈ W have its forward orbit in 𝒰, and let v ∈ T_zW. Then DΦ_y v is tangent to W, and its projection w(y) to the center-stable subspace solves w' = (A + B(y))w, where A is that linear part and |B(y)| is as small as we like for 𝒰 small. In an inner product with ⟨Aw,w⟩ ≤ (ε/2)|w|² and with |B| ≤ ε/2 this gives |w(y)| ≤ e^{εy}|w(0)|. Hence |DΦ_y v| ≤ K e^{εy}|v| for y ≥ 0. (Φ_y is the flow of (1).)

**Step 4 (α vanishes).** The form α = du − 2p_i dφ^i satisfies the identity L_X α = 4ku α + 2 d(h − ku²) for the vector field X of (1). So on M, L_X α = 4ku α. For z, v as in Step 3,
α(DΦ_y v) = exp(4k∫_0^y u) α(v), whose absolute value is at least e^{2ku_* y}|α(v)|.
The left side is at most K' e^{εy}|v|, because α restricted to M is a bounded one-form on 𝒰, once 𝒰 has compact closure in the smooth part of M. Since ε < 2ku_*, α(v) = 0.

**Step 5 (transport and matching).** 𝓔 is second countable, so countably many of the neighbourhoods 𝒰_i cover it, with submanifolds W_i. Let c ∈ S_conv with starting point q. For some i and some integer j ≥ 0, Φ_y(q) ∈ 𝒰_i for all y ≥ j. Let Σ ⊂ M be the set where d(h − ku²) = 0, that is p = 0, dV = 0, u = 0. It consists of stationary points with u_∞ = 0, so by uniqueness no good solution meets it, and M_reg = M \ Σ is a smooth manifold invariant under the flow. Let Ω_j ⊂ M_reg be the open set of points whose solution exists up to time j. Then Φ_j : Ω_j → M_reg is a diffeomorphism onto an open set, and W_{i,j} = {z ∈ Ω_j : Φ_j(z) ∈ W_i} is a C^r submanifold of dimension at most N. It depends only on (i,j), and it contains q. For v ∈ T_qW_{i,j}, α(v) = exp(−4k∫_0^j u) α(DΦ_j v) = 0 by Step 4. By the Matching lemma, c is a critical value of C restricted to W_{i,j}. By (Sard) these values have measure zero for each of the countably many (i,j). ∎

---

## 3. Corollary (bounded solutions)

**Corollary.** Let G, V, T, f be C^∞. Let S_bdd be the set of c that have a good solution whose φ stays in a compact subset of F. If F and V are real-analytic, or if the critical points of V in {V < 0} form a totally disconnected set, then S_bdd has measure zero for every N.

*Proof.* It suffices to show that φ converges. Let D_y be the covariant derivative along φ. φ stays in a compact set and |p|, u are bounded, so |D_y p| is bounded and |p|² is Lipschitz. With ∫|p|² < ∞ this gives p → 0. D_y² p is bounded as well, so D_y p → 0 (compare p at y and y + h by parallel transport), and dV → 0 along the solution. The ω-limit set Ω of φ is compact, connected, and contained in {dV = 0, V = −ku_∞²}. In the totally disconnected case Ω is a point.

Analytic case. Everything below is for large y, where u > u_∞/2. Let q = k(u_∞² − u²) ≥ 0, so V + ku_∞² = ½|p|² + q. Let Ψ = q − ε⟨p,∇V⟩ with covariant derivative D_y p = 4kup + ∇V. For small ε > 0,
Ψ' = −4ku|p|² − ε(|∇V|² + 4ku⟨p,∇V⟩ + Hess V(p,p)) ≤ −δ(|p|² + |∇V|²).
So Ψ decreases to 0 and Ψ ≥ 0. Each point of Ω has a neighbourhood where |V + ku_∞²|^θ ≤ C|∇V| for some θ ∈ [½,1) (Łojasiewicz). Cover the compact set Ω by finitely many of them and take the largest θ and C, with |V + ku_∞²| ≤ 1. So one inequality holds near Ω, hence along the solution. Since 0 ≤ q ≤ |V + ku_∞²| and θ ≥ ½, Ψ^θ ≤ C'(|p| + |∇V|). Hence −(Ψ^{1−θ})' ≥ δ'(|p| + |∇V|) wherever Ψ > 0, and |p| is integrable. (If Ψ = 0 at some time, p = 0 afterwards.) So φ converges. ∎

## 4. What is not covered

N ≥ 2 and φ does not converge in F. See the other files: for smooth potentials with bounded derivatives, or bounded φ, the set of c has measure zero for every N (`smooth_potentials.md`); for potentials with only finitely many bounded derivatives there are counterexamples with N = 2 (`two_scalars.md`, Theorem 4); for convex V there is at most one c (`convex_potentials.md`).
