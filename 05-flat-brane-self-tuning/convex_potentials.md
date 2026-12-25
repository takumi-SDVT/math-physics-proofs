# Theorem D: convex bulk potentials, any number of scalars

**Status.** Paper proof. The identity and the case T = 0, f = 1 were found by one AI session (Claude) and derived again by another. Parts (i) and the identity were read line by line by a second AI system (Antigravity), part (i') by a separate Claude session. No human has refereed it. Not in Lean. A literature search with AI systems found neither (I) nor the theorem.

Notation as in `one_scalar_and_convergent.md`, Section 0, with the flat metric on field space.

## 1. An exact identity
Let V ∈ C¹ and let (φ_i,p_i,u_i), i = 1, 2, solve (1) and (2) for y ≥ 0. Write δ for "2 minus 1", and
D = δu − 2p_1·δφ,  ω = exp(−4k∫_0^y u_1),
Q = |δp|² + 2k(δu)² + 2[V(φ_2) − V(φ_1) − ∇V(φ_1)·δφ].
Then (ωD)' = ωQ.
*Proof.* By (1), and |p_2|² − |p_1|² = |δp|² + 2p_1·δp,
D' = 2|δp|² + 2p_1·δp − 8ku_1 p_1·δφ − 2∇V(φ_1)·δφ.
So D' − 4ku_1D = 2|δp|² + 2p_1·δp − 2∇V(φ_1)·δφ − 4ku_1δu. The constraint (2) at both points gives
4ku_1δu + 2k(δu)² = |δp|² + 2p_1·δp − 2δV. Insert this. ∎

Let both solutions be good, for c_1 and c_2. p_i and u_i are bounded, so |δφ| ≤ C(1+y) and |D| ≤ C(1+y). Since u_1 → u_{1,∞} > 0, ω decays exponentially and ωD → 0. At y = 0, by (3),
D(0) = (c_2 − c_1) f(φ_2(0)) + R_12,  R_12 = U_{c_1}(φ_2(0)) − U_{c_1}(φ_1(0)) − ∇U_{c_1}(φ_1(0))·δφ(0).
Hence

(I) (c_2 − c_1) f(φ_2(0)) + R_12 = −∫_0^∞ ω Q dy.

For T = 0, f = 1 the left side is c_2 − c_1.

The integral in (I) is the improper integral lim_{Y→∞} ∫_0^Y ω Q dy. Without a lower bound on Q, ωQ need not be absolutely integrable, even for N = 1 and V ∈ C^∞ (V' may oscillate faster and faster along the solution). In Theorem D it is absolutely integrable.

## 2. Theorem D

**(i) Convex case.** Let F be a convex open subset of ℝ^N, N ≥ 1. Let V ∈ C¹(F) be convex, T, f ∈ C¹(F), f > 0, and let U_c = T + cf be convex for every c that has a good solution. (For example: T convex and f constant.) Then **at most one c has a good solution.** Two good solutions for this c differ by a constant shift of φ and have the same p and u.
*Proof.* Take two good solutions. V is convex, so Q ≥ 0, and ωQ is integrable. U_{c_1} is convex, so R_12 ≥ 0. By (I), (c_2 − c_1) f(φ_2(0)) ≤ 0, so c_2 ≤ c_1. Exchange the two solutions: c_1 ≤ c_2. If c_1 = c_2, then R_12 ≥ 0 and −∫ωQ ≤ 0 are equal, so both vanish. ωQ is continuous and ≥ 0, so Q ≡ 0. Hence δp ≡ 0 and δu ≡ 0, and δφ' = δp gives that δφ is constant. ∎
Only first derivatives of V, T, f are used, and uniqueness for the initial value problem is not used. So V ∈ C¹ is enough.

**(i') Complete answer when T and f are both constant.** Let F be convex and open, V ∈ C¹(F) convex, T = t_0, f = f_0 > 0. Then every good solution is constant: φ is a minimum point of V, and c = ((−min V/k)^{1/2} − t_0)/f_0. So S has exactly one element if V attains a negative minimum, and is empty otherwise.
*Proof.* Let (φ,p,u) be good and h > 0. The shifted solution (φ,p,u)(y + h) also solves (1), (2) and is bounded. Apply the identity (ωD)' = ωQ with solution 1 = the original and solution 2 = the shifted one. As p(0) = 0, D(0) = u(h) − u(0) = 2∫_0^h|p|² ≥ 0. As Q ≥ 0, D(0) = −∫ωQ ≤ 0. So p ≡ 0, hence ∇V(φ) = 0, φ is a minimum point because V is convex, and −V(φ) = ku² with u = t_0 + cf_0 = u_∞ > 0. The converse is clear. ∎
So for T and f constant, part (i) is exactly the fine-tuning of Randall and Sundrum.

*f must be constant too.* Let N = 1, k = 1, T = 0, 0 < v_0 ≤ ½, v = v_0e^{−x}, u_0 = 1 + 2v_0(1 − e^{−x}). Let V = ½v² − u_0² for x ≥ 0, continued by its tangent line for x < 0. For x > 0, V'' = v(4u_0 − 6v) > 0, so V is convex and C¹. The solution x' = v(x), x(0) = 0, p = v(x), u = u_0(x) satisfies (1) and (2), and u_∞ = 1 + 2v_0. With f(x) = e^{2v_0x} and c = 1, u(0) = 1 and p(0) = v_0 = ½cf'(0). So it is good and not constant. Part (i) still applies: T + cf is convex for c > 0, so c = 1 is the only positive value.

*Physical reading.* If the bulk potential has no tachyonic direction anywhere and the brane tension is c itself, then flat, regular, finite-Planck-mass solutions exist for at most one tension, whatever the number of scalars. Convexity refers to a flat metric on field space.
