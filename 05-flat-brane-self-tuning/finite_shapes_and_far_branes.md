# Theorem Q: circles, branching fifth dimensions, and branes that are far away

**Status.** Paper proofs by Claude. They were read line by line only by a separate session of the same AI system (Claude), which is weaker than a reading by a different system: Theorems Q1, Q2 and Q3 "correct", no line that fails, no counterexample, nine points of wording or missing detail. These are repaired; the repaired text was not read again. The reader took Theorem H of `nearly_flat.md`, on which Part 2 rests, as given. **No human has refereed any of it, and no system of another developer has read this text. Not in Lean.**
**Credit.** That the method of `parallel_branes.md` should extend to a circle was noted by the Claude session that read that file; it gave the function F for the circle. Two literature searches made with GPT (OpenAI) sketched, for flat slices, an extension to finite graphs by means of endpoint actions, and proposed for the circle a variational form of the critical-value function and the response formula of Remark 1. The proof below was written without these sketches. Remark 2 and the idea of the staircase in Remark 4 come from the Claude session that read this file; we proved them again.
**Novelty.** Two searches with AI systems, not exhaustive, found no statement on the measure of the set of tensions for circles or graphs, and no bound for small curvature that is uniform in the distance. Known are: sum rules for a periodic fifth dimension, G. Gibbons, R. Kallosh, A. Linde (arXiv:hep-th/0011225, (2.26)–(2.28)), which are conditions on each solution; for one scalar, one brane and an infinite fifth dimension without singularities, an argument that in general only discrete tensions are possible, C. Csáki, J. Erlich, C. Grojean, T. J. Hollowood (arXiv:hep-th/0004133, Section 5); several warped spaces that meet on one brane, G. Cacciapaglia, C. Csáki, C. Grojean, J. Terning (arXiv:hep-ph/0604218), for other questions. That the values of an action on periodic orbits form a set of measure zero is a known type of theorem (for example K. Irie, arXiv:2201.09216, Lemma 2.1).

## Part 1. The shape of a finite fifth dimension

### Setting

k > 0. The fifth dimension is a finite connected graph Γ with vertices v = 0, 1, …, and edges e; loops and multiple edges are allowed. On each edge, with a coordinate y along it, the metric is a(y)²g₄ + dy², g₄ flat, de Sitter or anti-de Sitter with curvature μ ∈ ℝ, the same on all edges, u = −a′/(ka), and with a potential V_e ∈ C^∞(ℝ^N)
(1) φ′ = p,  p′ = 4kup + ∇V_e(φ),  u′ = 2|p|² + μ/(ka²),  (2) E := ½|p|² − V_e(φ) − ku² + μ/(ka²) = 0.
Reversing the direction of y changes the signs of p and u and nothing else. At the end of an edge at a vertex write p̂, û for p, u in the direction *away from the vertex*. An end of an edge at a vertex is called a corner; a loop has two corners at its vertex.
A brane sits at every vertex. Its function is t_v(φ) for v ≠ 0 and U(φ,c) for v = 0, smooth, ∂_cU > 0. The conditions are
(3) φ and a have the same value at all corners of a vertex, and Σû = 2t_v(φ), Σp̂ = ∇t_v(φ) for v ≠ 0, Σû = 2U(φ,c), Σp̂ = ∇U(φ,c) for v = 0,
with the sums over the corners at v. (These are the conditions under which the sum of the actions of the edges and of the branes is stationary. For a vertex with two corners they are the usual junction conditions. A vertex with one corner is an end with reflection symmetry; there the functions are ½ of those in `parallel_branes.md`. For a vertex 0 with two corners U is the same as there.) Normalize a = 1 at the vertex 0.
The lengths ℓ_e > 0 are not fixed. Only φ, a, the lengths and μ may change when c changes.

Examples. An interval with further branes: `parallel_branes.md`. **A circle with any number of branes ≥ 1 and no reflection symmetry.** Several warped spaces that meet on one brane, each with its own end.

**Theorem Q1.** The set S of all c for which there is a solution with μ = 0 has Lebesgue measure zero.
**Theorem Q2.** For R ≥ 1 and h₀ ∈ (0,1] let S(h₀,R) be the set of c ∈ [−R,R] that have a solution with |μ| ≤ h₀², |φ|, |p|, |u| ≤ R on Γ and all ℓ_e ≤ R. For every δ > 0 there is C, independent of h₀, with |S(h₀,R)| ≤ C·h₀^{2−δ}.

There is no condition on the growth of the V_e. For Q1 it is enough that V_e, t_v, U are of class C^{(2N+3)n}, n the number of edges.

### Proof

**Step 1. One edge.** Consider C¹ families of solutions of (1) on an edge 0 ≤ y ≤ ℓ, where the values of φ, p, u, a at y = 0, ℓ and μ all vary, and (2) is not imposed. E is constant along the edge. Let J = ∫a⁴dy, A = ∫a²dy, and ϑ = du − 2p·dφ, where at the end y = ℓ the differentials are those of the end values (the motion of the end is included). Then
(4) a⁴ϑ|_{y=ℓ} − a⁴ϑ|_{y=0} = 2J dE − (1/k)(A dμ − μ dA).
*Proof.* As in Step 2 of `parallel_branes.md`: with b = μ/(ka²), at fixed y, ϑ′ = 4kuϑ + 2dE − db and (a⁴)′ = −4kua⁴, so (a⁴ϑ)′ = 2a⁴dE − (1/k)(a²dμ − μ d(a²)). This uses only b = μ/(ka²), so a(0) may vary. The differential of the end values is that at fixed y plus the derivative along the solution times dℓ, which adds (u′ − 2|p|²)dℓ = (μ/(ka²))dℓ to ϑ. Integrate and use dA = ∫d(a²)dy + a(ℓ)²dℓ. ∎
ϑ at a corner, taken in the direction away from the vertex, is ϑ̂ = dû − 2p̂·dφ. It is ϑ at the beginning of an edge and −ϑ at its end. So, with sums over all corners and all edges, and A = ΣA_e,
(5) Σ_{corners}a⁴ϑ̂ = −2Σ_eJ_edE_e + (1/k)(A dμ − μ dA).

**Step 2. c as a critical value.** The parameters are the values of φ, p, u, log a at the beginning of each edge, the lengths ℓ_e, and μ. They vary independently, except that log a = 0 is kept at one chosen corner of the vertex 0; we direct its edge so that this corner is the beginning of the edge. The lengths may be any real numbers here; for ℓ_e ≤ 0 follow the solution backwards, (4) remains true. Let x be all of them except μ. The matching conditions (3) and (2) are not imposed. On an open set Ω of parameters all end values, E_e, J_e, A are smooth functions. At each vertex choose one corner (at the vertex 0 the one with a = 1); φ_v and a_v are the values there. For every corner κ at v let D_κ = φ_κ − φ_v, and for v ≠ 0 let W_v = Σû − 2t_v(φ_v). Define C by Σ_{corners at 0}û = 2U(φ₀,C), on the open set Ω′ where this is possible. Put
(6) F = C + (1/(2∂_cU(φ₀,C)))·[Σ_{v≠0}a_v⁴W_v − 2Σ_va_v⁴Σ_{κ at v}p̂_κ·D_κ + 2Σ_eJ_eE_e].
*At every solution for c we have F = c and*
(7) dF = (1/(2k∂_cU))(A dμ − μ dA).
*Proof.* At a solution C = c, and W_v, D_κ, E_e vanish. So in dF only the differentials of these quantities count. At a solution a = a_v at all corners of v, and Σp̂ = ∇t_v or ∇U. Hence for v ≠ 0
Σ_{κ at v}ϑ̂_κ = Σdû − 2Σp̂_κ·(dφ_v + dD_κ) = dW_v + 2∇t_v·dφ_v − 2∇t_v·dφ_v − 2Σp̂_κ·dD_κ = dW_v − 2Σp̂_κ·dD_κ,
and in the same way at the vertex 0 Σϑ̂_κ = 2∂_cU dC − 2Σp̂_κ·dD_κ. Insert this in (5):
2∂_cU dC + Σ_{v≠0}a_v⁴dW_v − 2Σ_va_v⁴Σ_κp̂_κ·dD_κ + 2ΣJ_edE_e = (1/k)(A dμ − μ dA).
The left side is 2∂_cU dF. ∎ (Checked by finite differences at exact solutions with μ ≠ 0 for circles with one and three branes, an interval, three edges between two branes, a star and a circle with a tail, N = 2: `checks/check_Q_graph.py`.)

**Step 3. Q1.** Let μ = 0. By (7) every c ∈ S is a critical value of the smooth function x ↦ F(x,0) on an open subset of a Euclidean space. By the theorem of Morse and Sard S has measure zero. The number of variables is (2N+3)n − 1 =: l, and F is of class C^l if V_e, t_v, U are of class C^{l+1}. ∎

**Step 4. Q2.** Let 𝒦 be the closure of the set of parameters (x,μ) of all solutions in the definition of S(1,R). As Γ is connected and |(log a)′| = k|u| ≤ kR, log a is bounded, so 𝒦 is bounded. Limits of such solutions satisfy all conditions with the same bounds, except that some lengths may be 0, which is allowed in Ω′, and then c ∈ [−R,R] has a limit as well. So 𝒦 is a compact subset of Ω′. Let 𝒦₀ be its part with μ = 0. There are μ₀ > 0 and a neighbourhood X of {x : (x,0) ∈ 𝒦₀} such that X × (−μ₀,μ₀) ⊂ Ω′, and by compactness, for h₀ small, all solutions in question lie in X′ × [−h₀²,h₀²] with X′ ⊂ X compact. Let λ = h₀², F₀(x) = F(x,0). At a solution (7) gives |∂_xF(x,μ)| = |μ|·|∂_xA|/(2k∂_cU) ≤ Cλ, so |∇F₀(x)| ≤ Cλ and |c − F₀(x)| ≤ Cλ. By the Lemma in Step 5 of `parallel_branes.md` (near-critical values) |S(h₀,R)| ≤ Cλ^{1−δ/2}. For the other h₀ use |S| ≤ 2R. ∎

*Curved field space.* As in `parallel_branes.md`: for a Riemannian manifold with a countable base in place of ℝ^N, and φ ∈ K compact in place of |φ| ≤ R in Q2, read D_κ in charts, countably many for Q1 and finitely many for Q2.

## Part 2. Branes that are far away

In Q2 the lengths are bounded, and C may grow with the bound. We now drop this bound for the case that the warp factor decreases away from the brane with the vacuum energy, at a rate that stays away from 0.

### Setting

The brane with the function U sits at y = 0, a = 1. From it there start one or two *arms*. On each arm y ≥ 0 measures the distance from y = 0, and (1), (2) hold between the branes. On each arm there are at most m further branes inside the arm, with u(y+) − u(y−) = 2t(φ), p(y+) − p(y−) = ∇t(φ), φ and a continuous. The potentials between the branes and the functions t are given smooth functions, a fixed finite list. At y = 0:
(8) one arm (reflection symmetry): u(0) = U(φ₀,c), p(0) = ½∇U(φ₀,c); two arms: φ agrees, u₊(0) + u₋(0) = 2U(φ₀,c), p₊(0) + p₋(0) = ∇U(φ₀,c).
How the arms end:
(e1) an arm ends at a last brane with reflection symmetry, u = −t(φ), p = −½∇t(φ); or
(e2) the two arms end on a common last brane, so that the fifth dimension is a *circle*: φ and a agree there, u₊ + u₋ = −2t(φ), p₊ + p₋ = −∇t(φ); or
(e3) the arm reaches a point with a² = h₀. Then nothing is assumed about what comes after this point: further branes, a horizon, infinite length, or a singularity.

**Theorem Q3.** For R ≥ 1 and h₀ ∈ (0,1] let S^∞(h₀,R) be the set of c ∈ [−R,R] that have a solution of this kind with |μ| ≤ h₀², and with |φ| ≤ R, 1/R ≤ u ≤ R on all arms up to their end, or up to the point a² = h₀ in case (e3). For every δ > 0 there is C, independent of h₀, with |S^∞(h₀,R)| ≤ C·h₀^{2−δ}. **No bound on the distances is assumed.**

### Proof

We use the proof of Theorem H in `nearly_flat.md` and keep its notation: time s = ∫u dy, a = e^{−ks}, P = p/u, ℓ = log u, β = (μ/k)e^{2ks−2ℓ}, g = e^{−2ℓ}∇V, S = (1/2k)log(1/h₀), so that a² = h₀ at s = S and e^{−4kS} = h₀². It is enough to treat small h₀. We may multiply all potentials, t and U by a cut-off function in φ that is 1 for |φ| ≤ R + 1. So all derivatives are bounded, those of U for |c| ≤ R + 1. All points used below have |φ| ≤ R + 1, |c| ≤ R + 1, and there ∂_cU is unchanged and has a positive lower bound.

**Step 1. Bounds.** For s ≤ S we have |β| ≤ R²h₀/k and ∫|β|ds ≤ Ch₀. By (5) there, |P| ≤ C₁; and |g| ≤ C. Between two branes ℓ_s = 2|P|² + β and |ℓ| ≤ log R. So ∫|P|²ds ≤ C over the whole arm up to s = S: the bound contains m, not the length.

**Step 2. Steps and state.** Fix δ ≤ 1, ζ = kδ/2, Λ_* as in Step 6 there, now with M₊ for all potentials of the list, and r with lΛ_*/r < ζ, where l ≤ 2N + 3 + 2(m+1) is the number of parameters below. Let s_j = jq, n = ⌊S/q⌋. An arm whose end, in the cases (e1), (e2), lies at a time > s_n is treated as in case (e3). So each arm ends either at a last brane at a time ≤ s_n, or is followed up to s_n. In case (e2) a is the same at the end of both arms, so both arms are of the same kind.
Record for each arm the kind of its end, the number of branes met, and the numbers j of the steps (s_{j−1},s_j] that contain its branes (the last one included). There are at most C(n+1)^{2(m+1)} possibilities; fix one. The brane number i is then at the time (j_i − 1 + θ_i)q, θ_i ∈ [0,1].
The state of an arm is (φ,P,ℓ; θ₁, θ₂, …; e₁, e₂, …), together with ν = μ/h₀² ∈ [−1,1]. The θ_i and ν are constant. e_i is 0 at first; at the brane number i it is set to the value of E immediately before the brane, and then it stays constant. In a step that contains branes the step map is the composition: flow with the first potential up to the first brane, jump, flow with the next potential for the time between the branes (which may be negative for nearby parameters with θ_i > θ_{i+1}), jump, and so on. (For nearby parameters θ_i may exceed 1 a little. Then times up to s_n + 2εq occur, where h₀²e^{2ks} ≤ Ch₀ as before.) After the last brane, and for the remaining steps, the state is constant. For two arms take both states with the same step number, and ν once.
Call a step *special* if on one of the arms it contains a brane or has ∫|P|² > η, otherwise *slow*. By Step 1 the number of special steps is at most a constant m_f.
In slow steps |P| + |g| ≤ C_q√η by Step 2 there (its proof works on an interval without branes, with |β| in place of β), or the arm has ended. The bounds of Step 6 there hold: for starting points within 2ε of the state of a solution the step maps have partial derivatives up to order r bounded by K′(q,r), since the flows, the jumps (u + 2t ≥ 1/(2R) near the solution) and E are smooth with bounded derivatives on the sets in question; in slow steps the first derivative is at most K_q = C₀(1+q)e^{Λ_*q}, because the linearization is the one there on each arm that has not ended and the identity in all other components, up to an error O(C_q(ε + √η + h₀)). Choose q, ε, m₀, η, and h₀ small in this order as there; for two arms with 4N+2 in place of 2N+1 in the choice of m₀, as for Theorem H″.

**Step 3. Histories.** As in Step 7 there: the solutions are covered by at most C(n+1)^Ce^{ζS} sets such that two members of one set have the same combinatorial data and the same special steps, and differ by less than ε/2 at all s_j. (Record also the cubes of the θ_i. The e_i are 0 for all solutions.)

**Step 4. Covering.** The starting points are given by t = (φ₀,c,ν,θ) for one arm and t = (φ₀,p₊(0),u₊(0),c,ν,θ) for two arms. They lie in a fixed compact set. As in Step 9 there, the Lemma of Step 8 covers the starting points of the members of one set by the images of at most Ce^{ζS}(n+1)^C maps γ of class C^r from the unit cube. On the image of γ all solutions of the step maps, with (2) and the end conditions or not, stay within distance 1 of a solution, if in a step with branes the states at corresponding stages of the composition are compared (at the same time s one of them may already have jumped and the other not). So there u ≥ 1/(2R), all components of the states are bounded, and as functions on the cube the final states (at s_n) have partial derivatives of orders 1, …, r at most C, and all intermediate states have first derivatives at most C. In particular the final states contain the state of an arm at its last brane, the θ_i and the e_i.

**Step 5. Constraints.** At a solution the following functions G_ι of the final state vanish:
the e_i, and for an arm that is followed up to s_n also the value of E at s_n;
in case (e1): W = u + t(φ) and X = 2p + ∇t(φ) at the last brane;
in case (e2), at the last brane: W = u₊ + u₋ + 2t(φ₊), X = p₊ + p₋ + ∇t(φ₊), Y = φ₊ − φ₋, Z = s₊ − s₋, where s_± are the times of the last brane on the two arms.
They are smooth functions of the final state with bounded derivatives (E at s_n contains νh₀²e^{2ks_n}/k, which is at most h₀/k). So as functions on the unit cube their partial derivatives up to order r are at most C. As in (ii) there, cover the cube by (2M−1)^l cubes of side 1/M, M = ⌈(Ch₀^{−2})^{1/r}⌉, so that on each of them the G_ι differ from their Taylor polynomials g̃_ι by at most h₀². The set {|g̃_ι| < 2h₀² for all ι} is semialgebraic of bounded complexity, contains the solutions, and |G_ι| ≤ 3h₀² on it. So it is covered by the images of at most C maps of class C¹ with first derivatives at most 1. The number of cubes is at most Ch₀^{−2l/r} ≤ Ce^{ζS}.

**Step 6. c on one piece.** Two points of one image are joined by a path of bounded length along which |G_ι| ≤ 3h₀². Apply (4) to each segment of each arm. At an inner brane φ and a are continuous, and the jump of ϑ is 2dt − 2∇t·dφ = 0. So for each arm
ϑ(0) = a⁴ϑ|_{end} − 2Σ_iJ_idE_i + (1/k)(A dμ − μ dA),
where the end is the last brane or the point s_n, and the sum is over the segments. By (8) ϑ(0) = ∂_cU dc for one arm, and ϑ₊(0) + ϑ₋(0) = 2∂_cU dc for two. Integrate along the path, after division by ∂_cU or 2∂_cU. Here A = ∫e^{−2ks−ℓ}ds and J_i are at most C and have bounded first derivatives, by Step 4.
- *Curvature:* μ = νh₀² gives at most Ch₀².
- *Constraints:* each E_i is one of the functions G_ι. Integration by parts gives at most Ch₀².
- *Arm followed to s_n:* a⁴ = e^{−4ks_n} ≤ Ch₀², and ϑ has bounded coefficients. This gives at most Ch₀².
- *(e1):* a⁴ϑ = a⁴(dW − X·dφ). Integration by parts in the first term gives at most Ch₀².
- *(e2):* a₊⁴ϑ₊ + a₋⁴ϑ₋ = a₊⁴(ϑ₊ + ϑ₋) + (a₋⁴ − a₊⁴)ϑ₋, with ϑ₊ + ϑ₋ = dW − 2X·dφ₊ + 2p₋·dY, and |a₋⁴ − a₊⁴| ≤ C|Z|. Integration by parts in the terms with dW and dY gives at most Ch₀².
So c varies by at most Ch₀² on one piece. The number of pieces is at most C(n+1)^Ce^{3ζS}. Altogether |S^∞(h₀,R)| ≤ C(1+S)^Ce^{3ζS}h₀² ≤ Ce^{4ζS}h₀² = Ch₀^{2−δ}. ∎

## Remarks

1. *The response.* At a flat solution on Γ through which there is a differentiable family, (7) gives dμ/dc = 2k∂_cU/A, where A = ∫_Γa²dy > 0 is the factor in the four-dimensional Planck mass. For a circle this is 2k∂_cU/∮a²dy. (If the vertex 0 is an end with reflection symmetry and U is normalized as in `parallel_branes.md`, u(0) = U, it is k∂_cU/A.)
2. *Another way to see (7).* For configurations on Γ with φ and a continuous let
I₄ = Σ_e∫a⁴(½|φ′|² + V_e − ku²)dy + Σ_{v≠0}a_v⁴t_v(φ_v) + a₀⁴U(φ₀,c), u = −a′/(ka).
Equations (1)–(3) say that I₄ − (μ/k)A is stationary when φ, a and the lengths vary. Under a → λa, I₄ has degree 4 and A has degree 2. So at a solution 4I₄ = 2(μ/k)A, that is I₄ = μA/(2k). Along a family of solutions with a₀ = 1, ∂_cU dc = dI₄ − (μ/k)dA = (1/(2k))(A dμ − μ dA). For μ = 0, c is a critical value of the function of the configuration defined by I₄ = 0.
3. *What it says.* A finite fifth dimension does not hide a set of tensions of positive length, whatever its shape: interval, circle, or several spaces that meet on branes. And a second brane that is far away does not help either, as long as the warp factor decreases towards it at a rate ≥ 1/R and the scalars stay bounded. This does not contradict C. Charmousis, E. Kiritsis, F. Nitti (arXiv:1704.05075), who find flat solutions for general values of the brane vacuum energy: there on one side of the brane the warp factor grows and the volume is infinite (and the action on the brane has an induced gravity term), which is not covered by any of the theorems here.
4. *Sharpness.* An interval with one further brane, reflected, is a circle with two branes. So lower bounds for the interval hold for this circle, too. By Remark 3 of `parallel_branes.md` the exponent 2 cannot be improved and δ = 0 is false. More is true: *there are smooth data with N = 2 for which |S(h₀,R)| is not bounded by C·h₀²·(log(1/h₀))^m for any C and m.* So the loss h₀^{−δ} cannot be replaced by a power of the logarithm.
*Proof.* Let η_i = e^{−i⁴}, M_i the integer part of e^{i²}, i ≥ 2, and let B_i ⊂ (0,1) be disjoint intervals of length i^{−2} that tend to 0 in order. Let g₁ : ℝ → [0,∞) be 0 outside the B_i, and on B_i a smooth staircase: it has plateaus with the values jη_i, j = 1, …, M_i, one after the other, each plateau and each rise between them of width at least w_i = i^{−2}/(8M_i), and after the last plateau it returns to 0 over a width i^{−2}/8. On B_i the derivative of order r is at most C_rη_iw_i^{−r} + C_rM_iη_ii^{2r}, which tends to 0 faster than every power of 1/i, for every r. So g₁ is C^∞. Let g be the function of Remark 3 of `parallel_branes.md` (g = 2^{−n} near 1/n). Put φ = (x,z), V = −k(1 + g₁(x))², U = 1 + c, t₁ = −1 − g₁(x) − g(z), with reflection symmetry at y = 0 and the further brane at y₁ as the end. Let x be constant on the plateau with the value jη_i, v = 1 + jη_i, 0 < d < η_i, c = jη_i + d, and z ≡ 1/n with d < 2^{−n} ≤ 2d. As shown there, this is a solution with μ = k²d(2v + d) ≤ 4k²η_i and a distance ≤ log 2/(2k). So for h₀² = 4k²η_i and R large, S(h₀,R) contains the intervals (jη_i,(j+1)η_i), j = 1, …, M_i. They are disjoint, so |S(h₀,R)| ≥ M_iη_i ≥ ½η_i·exp((log(1/η_i))^{1/2}), and η_i = h₀²/(4k²). ∎
5. *u ≥ 1/R is needed if the distance is not bounded.* V = 0, N ≥ 1 arbitrary, U = c, one further brane with t = −1, constant φ, reflection symmetry at both branes. For every c ∈ (0,1) a = 1 − kcy, u = c/(1 − kcy), μ = k²c² is a solution with the last brane at y = (1 − c)/(kc), where u = 1. So without a bound on the distance and without u ≥ 1/R the set contains all c < h₀/k for small h₀: a set of length of order h₀, not h₀². Here u(0) is small and the distance is at least of order 1/h₀. (The tension and the bulk energy are both almost zero; this is the usual relation h ∝ c for a brane in flat space.)
6. *|φ| ≤ R is needed* too: Remark 5 of `parallel_branes.md`. There are similar examples with distances that tend to infinity.
7. *Not covered.* Circles and graphs of unbounded length on which u changes sign in other ways than in Part 2, for example a brane with the vacuum energy at the bottom of a long warped space. Q3 on a curved field space (not written out). Branes that intersect. Solutions that depend on time are treated in `no_settling_down.md`, in part.
