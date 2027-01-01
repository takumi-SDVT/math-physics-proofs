# Theorems M and R: scalars that run away along a valley or a ridge, any number of scalars

**Status.** Paper proofs by Claude. Both were read line by line by an AI system of another developer (GPT, OpenAI): Theorem R "correct", Theorem M "correct after repairs", no counterexample to either. The repairs concern only the proof of Proposition S and are made. The repaired proof of Proposition S was then read as a whole by Gemini (Google), "correct after repairs" with one defect of wording, and by a separate session of Claude, "correct" with small points of wording; these are repaired too. All readings took the results used from other files as given. **No human has refereed any of it. Not in Lean.**
**Credit.** The direct proof of uniqueness in (7), the continuation argument in (8) and the barrier inequality in the form (5) come from GPT's reading.
**Novelty.** A literature search with an AI system on sums of exponentials with exceptional coefficients found neither these statements nor a counterexample. Smooth graphs of solutions that do not use the expanding directions are a standard tool (invariant manifolds of finite smoothness when there is a gap between growth rates); we prove what we need directly, because here the expanding rate is unbounded.

Theorem M extends Theorem L of `sums_of_exponentials.md` from two scalars to any number. Theorem R treats ridges of the potential instead of valleys.

## Setting

k > 0, N ≥ 2, φ = (x,z) ∈ ℝ × ℝ^{N−1}, flat brane with reflection symmetry:
(1) φ′ = p,  p′ = 4kup + ∇V(φ),  u′ = 2|p|²  (y ≥ 0),  (2) ½|p|² − V(φ) = ku²,
(3) u(0) = (T + cf)(φ(0)),  p(0) = ½∇(T + cf)(φ(0)),  T, f ∈ C^∞(ℝ^N), f > 0.
A solution is good if it exists for all y ≥ 0, p and u are bounded and u_∞ = lim u > 0. S is the set of c that have a good solution.

V(x,z) = B(x) + e^{αx}Q(z), α > 0, Q(z) = Σ_{i=1}^nA_ie^{μ_i·z}, A_i ≠ 0, μ_i distinct. Assume
(a) 0 lies in the affine hull of the μ_i, and for every set F ≠ {1,…,n} of all i with μ_i on a proper face of the convex hull of the μ_i, Σ_FA_ie^{μ_i·z} and its gradient have no common zero;
(b) (for Theorem M) |Q| ≥ q₀ > 0 outside a compact set, and at every zero of Q the Hessian of Q is definite;
(b′) (for Theorem R) |Q| ≥ q₀ > 0 outside a compact set, the zeros of Q are isolated, and for every zero z* there are δ, κ > 0 with (z − z*)·∇Q(z) ≤ κQ(z) for |z − z*| ≤ δ. (For Q ≤ 0 this holds if the Hessian at z* is definite, more generally if the lowest homogeneous part of Q at z* is negative definite. For N = 2 and Q ≤ 0 it always holds, for zeros of any order.)
(c) B is smooth, B and all its derivatives are bounded, B″(x) → 0 for x → ∞, and either B′(x) ≥ 0 for all large x, or B′(x) ≤ −c₁e^{−βx} for all large x, with some c₁, β > 0.

**Theorem M (valley).** If Q ≥ 0, S has measure zero.
**Theorem R (ridge).** If Q ≤ 0, S has measure zero.

**Facts used.** (F1) If Q ≥ 0 and B′ ≥ 0 for large x, S has measure zero (Proposition K, `sums_of_exponentials.md`). (F2) The c that have a good solution with x bounded above form a set of measure zero (proof of Proposition K, which uses only (a), and Theorem G′ of `smooth_potentials.md`; the sign of Q is not used there). So we consider good solutions with limsup x = ∞.

**Common preparation.** Q has finitely many zeros z*. Put ζ = z − z*, π = z′, q = x′. Under (b) there are δ, κ, C_Q > 0 such that for |ζ| ≤ δ
½κ|ζ|² ≤ |Q| ≤ C_Q|ζ|²,  |∇Q| ≤ C_Q|ζ|,  |ζ·∇Q(z)| ≥ κ|ζ|².
By (2), e^{αx}|Q| = |V − B| ≤ L along the solution. So where x ≥ X, X large, z stays near one zero z* as long as x ≥ X; under (b) |ζ|² ≤ Ce^{−αX}. p′ is bounded in the x-component: |q′| ≤ C. As ∫q² < ∞, q → 0. u_* > 0 is a number with u > u_* for all late y, and u < M.

## Proof of Theorem R

Let Q ≤ 0. Write E = e^{αx}, D = E|Q| and G = E|ζ·∇Q|. By (b′), for |ζ| ≤ δ, −ζ·∇Q = |ζ·∇Q| ≥ κ|Q|, so D ≤ G/κ. Both facts hold at every point with x ≥ X, for X large, because D ≤ L there forces z to be near one zero z*. With w = |ζ|², w′ = 2ζ·π and (1),
(R1) w″ − 4kuw′ = 2|π|² − 2G,
(R2) q′ = 4kuq + B′(x) − αD,
(R3) 𝓔′ = 4ku|π|² + αqD, where 𝓔 = ½|π|² + D.
Nothing is assumed about the size of the Hessian of Q at z*.

**Step 1. ∫D is small.** *For every η > 0 there are X and a₀ such that ∫_a^bD ≤ η for every interval [a,b], a ≥ a₀, with x ≥ X on [a,b].*
Integrate (R1), using ∫uw′ = [uw] − ∫u′w and u′ ≥ 0:
2∫_a^bG ≤ 2∫_a^b|π|² − [w′]_a^b + 4k[uw]_a^b.
On [a,b] w is as small as we like if X is large, since |Q| ≤ Le^{−αX} there and the zeros of Q are isolated. π is bounded, so w′ is small too. ∫_a^∞|π|² → 0 for a → ∞. ∎

**Step 2. x ≥ X for all late y.** Let X be so large that Step 1 holds with a small η and that B′ has one sign on [X,∞). Suppose the claim is false. Then there are arbitrarily late a < e < b with x(a) = x(b) = X, x(e) = X+1, x ≥ X on [a,b].
*If B′ ≥ 0 on [X,∞):* by (R2), q′ ≥ 4kuq − αD, so for y ∈ [a,b]
q(y) ≤ |q(b)|e^{−4ku_*(b−y)} + α∫_y^be^{−4ku_*(t−y)}D(t)dt.
Integrate over y: 1 = x(e) − x(a) ≤ ∫_a^bq₊ ≤ (|q(b)| + α∫_a^bD)/(4ku_*).
*If B′ ≤ 0 on [X,∞):* q′ ≤ 4kuq. So q(y) < 0, y ∈ [e,b], implies |q(y)| ≤ |q(b)|e^{−4ku_*(b−y)}, and 1 = x(e) − x(b) ≤ ∫_e^bq₋ ≤ |q(b)|/(4ku_*).
For late a and small η the right sides are < 1, as q → 0. Contradiction. ∎

**Step 3. The solution stays on the crest.** By Step 2, x ≥ X on [a,∞) for some a, and z stays near one z*. By Step 1 and p ∈ L², ∫_a^∞(|π|² + D) < ∞. So there are b_n → ∞ with π(b_n) → 0 and D(b_n) → 0. As E ≥ e^{αX}, also Q(z(b_n)) → 0, hence ζ(b_n) → 0. So 𝓔, w and w′ tend to 0 along b_n. Let y ≥ a, Π = ∫_y^∞|π|² and σ = sup_{[a,∞)}|q|. Integrate (R3) and (R1) from y to b_n and let n → ∞:
𝓔(y) + 4ku_*Π ≤ ασ∫_y^∞D,
2κ∫_y^∞D ≤ 2∫_y^∞G ≤ 2Π + w′(y) − 4ku(y)w(y) ≤ 2Π + |π(y)|²/(4ku(y)) ≤ 2Π + 𝓔(y)/(2ku_*).
(For the third inequality: 2ζ·π − 4ku|ζ|² ≤ |π|²/(4ku).) For late a, σ is so small that the two lines give 𝓔(y) = 0 and Π = 0. So ζ = 0 and π = 0 on [a,∞).

**Step 4. Conclusion.** Since ∇_zV(x,z*) = 0 for all x, {z = z*, π = 0} is invariant, and by uniqueness z ≡ z* on [0,∞). So (x,q,u) is a good solution of the problem with the single scalar x, potential B (as Q(z*) = 0), and brane functions T(·,z*), f(·,z*), for the same c. By Theorem B (`one_scalar_and_convergent.md`) the set of these c has measure zero. There are finitely many z*. ∎

## Proof of Theorem M

Let Q ≥ 0. By (F1) we may assume B′(x) ≤ −c₁e^{−βx} for large x.

**Step 1. The tail.** Steps 2, 3 and 4 of the proof of Theorem L (`sums_of_exponentials.md`) hold for z ∈ ℝ^{N−1}, with |ζ|² for ζ²: (|ζ|²)″ − 4ku(|ζ|²)′ = 2|π|² + 2e^{αx}ζ·∇Q ≥ 2κe^{αX}|ζ|² is the only property of ζ used there. So x → ∞, and for all X, ε₁ > 0 we have for all late y
(4) x ≥ X + 2, |ζ| ≤ δ/2, e^{αx}(|ζ| + |ζ|²) ≤ ε₁, |q| ≤ ε₁, u_* ≤ u ≤ M.
It is enough to treat the set 𝒯 of good solutions that satisfy (4) for y ≥ n₀, for one integer n₀, one z*, rational u_*, M, and X, ε₁ chosen in Step 3 depending on N, k, V, u_*, M only, and that satisfy |φ|, |p|, |u|, |c| ≤ R on [0,n₀]. The good solutions in question lie in countably many such sets. We show:

**Proposition S.** *Every state w̄ = (x̄,ζ̄,ū;q̄,π̄) at the time n₀ of a solution in 𝒯 has a neighbourhood 𝒩 such that the states at n₀ of all solutions in 𝒯 that lie in 𝒩 lie on a graph (q,π) = Σ(x,ζ,u) with Σ of class C^N. At such points, for every vector tangent to the graph, ϑ := du − 2p·dφ = −2J dE₀, where E₀ = ½|p|² − V − ku² and J is a number.*

**Step 2. Conclusion from Proposition S.** On the graph E₀ = 0 is, near the points considered, a C^N hypersurface 𝒲 of dimension N, because dE₀ ≠ 0 on the graph there (if dE₀ = 0 on the graph at such a point, then ϑ = 0 there by Proposition S, but the tangent vector with dx = 0, dζ = 0, du = 1 has ϑ = 1). Let Ψ be the map that takes a state at n₀ back to y = 0; it is smooth near w̄. On 𝒲 put c̃ = (u₀ − T(φ₀))/f(φ₀), (φ₀,p₀,u₀) = Ψ(w). At the state of a solution in 𝒯 that belongs to c we have c̃ = c, and by (3)
f dc̃ = du₀ − ∇(T + cf)(φ₀)·dφ₀ = du₀ − 2p₀·dφ₀ = ϑ₀.
By (1), ϑ′ = 4kuϑ + 2dE₀ along families of solutions (the computation in Step 1 of `nearly_flat.md`, for h = 0 and in the time y). On 𝒲 dE₀ = 0, and ϑ = 0 at n₀ by Proposition S. So ϑ₀ = 0, and c is a critical value of the C^N function c̃ on the N-dimensional manifold 𝒲. By the theorem of Morse and Sard these values have measure zero. Countably many neighbourhoods 𝒩 cover all states. ∎

**Step 3. Proof of Proposition S: a modified system.** Shift n₀ to 0. Put r = N+1 and ε = ku_*/(4r). Let
x′ = q,  q′ = 4kû(u)q + b(x) + E′(x)Q̂(ζ),  ζ″ = 4kû(u)ζ′ + E(x)∇Q̂(ζ),  u′ = 2(q² + |ζ′|²),
where (i) b = B′ for x ≥ X, |b| + |b′| ≤ σ everywhere, all derivatives of b bounded; (ii) E = e^{αx} for x ≥ X, E ≥ E_min := ¼e^{αX} ≥ 1, 0 ≤ E′ ≤ 2αE, |E^{(j)}| ≤ C_jE, (log E)″ bounded; (iii) Q̂(ζ) = Q(z*+ζ) for |ζ| ≤ δ, κ/2 ≤ ∇²Q̂ ≤ C, Q̂(0) = 0, ∇Q̂(0) = 0, all derivatives of order ≥ 2 bounded; (iv) û(u) = u near the interval [u_*,M], ½u_* ≤ û ≤ 2M, all derivatives bounded. Such functions exist: for E integrate a smooth function between 0 and α that is α above X and 0 below X − h, αh < log 4; for Q̂ add to the quadratic Taylor polynomial the remainder times a cutoff, after making δ small. (This is done at the beginning; (4) uses this δ.) As B is bounded, B′ has a sign for large x and B″ → 0, also B′ → 0; so σ → 0 for X → ∞. Solutions in 𝒯 solve this system for y ≥ 0.
*Order of choices.* First r, ε, then ν ≥ 16(α + ku_*) + 16, then a constant C₀, then X large (so σ small, E_min large) and ε₁ small; put ε₂ = C₀(σ + ε₁) ≤ 1/16. C denotes constants that do not depend on X, ε₁, C₀, on 𝒯 or on Y; C_ε may also depend on ε; C_R may also depend on 𝒯 (through R) and X. All constants absorbed below are of the types C and C_ε.
Write 𝖺 = 4kû(u), h(y) = E(x(y))|ζ(y)|. For Y ≥ 1, BVP(t,e) is the modified system on [0,Y] with t = (x,ζ,u)(0) and e = (q(Y),ζ(Y)) given.

**(5) Barriers and the size of ζ.** Let |q| ≤ 1. For L = log E(x(y)) we have |L′| ≤ 2α and L″ = (log E)″q² + (E′/E)(𝖺q + b + E′Q̂) ≥ −C, because Q̂ ≥ 0. So for P = e^{−sL + γy}g(y), with 0 ≤ s ≤ 3, γ bounded and log g with bounded first and second derivatives, P″ − 𝖺P′ ≤ CP. If E_min is large, P is a strict supersolution: (∂² − 𝖺∂ − ½κE)P ≤ −¼κE·P. This covers every barrier below. (If ζ vanishes at both ends, G ≡ 0 and ζ ≡ 0, and the terms with G are absent.)
*Claim:* |ζ|² ≤ G² := E(x)^{−3}[E(x(0))³|ζ(0)|²e^{−νy} + E(x(Y))³|ζ(Y)|²e^{−ν(Y−y)}].
Proof: w = |ζ|² satisfies w″ − 𝖺w′ ≥ κEw, and G² is a sum of two barriers. Use the maximum principle. ∎
*Consequence:* as |L′| ≤ 2α,
(5′) EG ≤ h(0)e^{−(ν/2−α)y} + h(Y)e^{−(ν/2−α)(Y−y)}.
*Interpolation:* if v″ = 𝖺v′ + g, then |v′(y)| ≤ C(ℓ^{−1}sup|v| + ℓ sup|g|), the suprema over a one-sided interval of length ℓ = cE(y)^{−1/2} in [0,Y], on which E and the barriers vary by bounded factors. So |ζ′| ≤ CE^{1/2}G, up to y = 0 and y = Y.
For vectors v = δζ below, apply the maximum principle to the component of v in the fixed unit direction that v has at the point where |v|/(barrier) is maximal.

**(6) Linear estimate.** Let a solution of the modified system on [0,Y] satisfy
(∗) |q| ≤ 2ε₂, EG ≤ ε₂ and G ≤ ε₂.
Consider the linearized system with forcing terms f_q, f_ζ, f_u on the right sides of the equations for q′, ζ″, u′:
δx′ = δq,  δq′ = 𝖺δq + (b′ + E″Q̂)δx + E′∇Q̂·δζ + 4kqû′δu + f_q,
δζ″ = 𝖺δζ′ + E∇²Q̂δζ + E′∇Q̂δx + 4kζ′û′δu + f_ζ,  δu′ = 4(qδq + ζ′·δζ′) + f_u.
*Let ε ≤ γ ≤ rε, e^{−γy}(|f_q| + |f_u|) ≤ F and e^{−γy}|f_ζ| ≤ F·E·H, where H = E(x)^{−3/2}e^{−νy/2}. Let δq(Y) = 0, δζ(Y) = 0. Put d = |δt|, D₀ = E(x(0))^{3/2}|δζ(0)|, A = sup e^{−γy}(|δx| + |δu| + |δq|). Then*
A ≤ C_ε(d + D₀ + F),  |δζ| + E^{−1/2}|δζ′| ≤ C e^{γy}[(D₀ + F)H + A·G].
*If x(0) ≤ R + 1, then D₀ ≤ C_Rd.* (Without a bound on x(0) the second estimate does not hold with C_Rd in place of D₀: take ζ ≡ 0, δζ(0) = 1 and x(0) → ∞.)
Proof: the forcing of the ζ-equation is at most [CE·G·A + CE^{1/2}G·A + F·E·H]e^{γy}, and He^{γy}, Ge^{γy} are barriers; at y = 0, D₀H = |δζ(0)|. This gives the second estimate, with interpolation for δζ′. Hence |ζ′·δζ′| ≤ C·EG·[(D₀+F)H + A·G]e^{γy}, and EG, G ≤ ε₂, H ≤ 1. So in the equations for δq and δu the source terms other than 𝖺δq are at most C[(σ + ε₂)A + D₀ + F]e^{γy}. Solve for δq from y = Y backwards, with the kernel e^{−∫_y^t𝖺} ≤ e^{−2ku_*(t−y)} and γ ≤ ku_*/4, and integrate δx′ and δu′ forwards, at the cost of a factor 1/γ ≤ 1/ε: A ≤ C_ε(σ + ε₂)A + C_ε(d + D₀ + F). As C_ε(σ + ε₂) ≤ ½, the claim follows. ∎
*In the same way*, with δt = 0, no forcing, λ = ku_*/2, D_Y = E(x(Y))^{3/2}|δζ(Y)|, the weight W = e^{−λ(Y−y)} instead of e^{γy} and the barrier W(D_YE^{−3/2} + A·G):
(6′) |δq| + |δx| + |δu| + |δζ| + |δζ′| ≤ C(|δq(Y)| + D_Y)e^{−λ(Y−y)}.

**(7) Uniqueness.** *Two solutions v₁, v₂ of BVP(t,0) with the same t that both satisfy (∗) are equal.*
Proof: write Δ for differences, E_i = E(x_i), h₀ = E(x(0))|ζ(0)| ≤ ε₂, d_* = 8αε₂, m = ν/2 − 2αε₂ > 2d_*. By |q_i| ≤ 2ε₂, E_i/E_j ≤ e^{d_*y}. By (5) with ζ(Y) = 0, E_i|ζ_i| + E_i^{1/2}|ζ_i′| ≤ Ch₀e^{−my}. Let A be as in (6) for Δ, with γ = ε. Then
Δζ″ − 𝖺₁Δζ′ − E₁M₁₂Δζ = Δ𝖺·ζ₂′ + ΔE·∇Q̂(ζ₂),
where M₁₂ is the mean of ∇²Q̂ on the segment between ζ₁ and ζ₂, M₁₂ ≥ κ/2. As |ΔE| ≤ C max(E₁,E₂)|Δx| ≤ Ce^{d_*y}E₂|Δx|, the right side is at most Ch₀Ae^{εy}. As Δζ = 0 at both ends, the barrier Ch₀Ae^{εy} and interpolation give |Δζ| + E₁^{−1/2}|Δζ′| ≤ Ch₀Ae^{εy}. In the q-equation write Δ(E′Q̂) = E₁′[Q̂(ζ₁) − Q̂(ζ₂)] + ΔE′·Q̂(ζ₂), at most C E₁(|ζ₁| + |ζ₂|)|Δζ| + Ch₀²|Δx| ≤ Ch₀²Ae^{εy}; in the u-equation (|ζ₁′| + |ζ₂′|)|Δζ′| ≤ Ch₀²Ae^{εy}. The other sources, apart from 𝖺₁Δq, are at most C(σ + ε₂)Ae^{εy}. As Δq(Y) = 0, Δx(0) = Δu(0) = 0, the integrations of (6) give A ≤ C_ε(σ + ε₂)A. So A = 0. ∎

**(8) The graphs Σ_Y.** Let w̄(y) be a solution in 𝒯, t̄ = (x̄,ζ̄,ū)(0), h₀ = E(x̄(0))|ζ̄(0)| ≤ ε₁, and ē its end data at Y. Apply (5) on [0,Y′] and let Y′ → ∞. By (4), E(x̄(Y′))³|ζ̄(Y′)|² ≤ ε₁²E(x̄(Y′)) ≤ ε₁²E(x̄(y))e^{2αε₁(Y′−y)}, so the second term vanishes in the limit and
E(x̄(Y))^{3/2}|ζ̄(Y)| ≤ E(x̄(0))^{3/2}|ζ̄(0)|e^{−νY/2},  E(x̄(Y))|ζ̄(Y)| ≤ h₀e^{−(ν/2−αε₁)Y}.
*First segment:* keep t = t̄ and take the end data sē, s from 1 to 0. As long as (∗) holds, |x_s(Y) − x̄(Y)| ≤ (2ε₂ + ε₁)Y. So
h_s(Y) ≤ e^{2α(2ε₂+ε₁)Y}E(x̄(Y))|ζ̄(Y)| ≤ ε₁,  E(x_s(Y))^{3/2}|ζ̄(Y)| ≤ C_Re^{−νY/4}.
By (5′), EG ≤ 2ε₁, and G ≤ EG. The q-equation, solved backwards from Y, gives |q| ≤ ε₁ + C(σ + ε₂²), because E′Q̂ ≤ C(EG)². With C₀ > 2 large, and then σ, ε₁ small, these are strict improvements of (∗), for every Y ≥ 1.
*Second segment:* keep e = 0 and take t in a closed ball 𝒫 about t̄, so small that x(0) ≤ R + 1 and E(x(0))|ζ(0)| ≤ 2ε₁ on it. Its radius does not depend on Y. Now h(Y) = 0, and the same bounds hold.
*Continuation.* By (6) and (6′) the linearization of BVP is injective; it is a linear system of ordinary differential equations with as many boundary conditions as unknowns, so it is invertible, and the solution can be continued for a short piece of the segment. For fixed Y, x, ζ, ζ′, q and u stay in a compact set by (∗), (5) and integration. So at a possible last point a subsequence of the initial states converges, the limit is a solution on [0,Y] and satisfies the strict bounds, and the continuation goes on. By (7) the result does not depend on the path. So for every t ∈ 𝒫 there is exactly one solution of BVP(t,0) with (∗), and (q,ζ′)(0) = Σ_Y(t) is smooth in t.
*Derivatives.* Here e = 0, so G ≤ C_RH. The derivatives of order i ≤ r of the solution with respect to t satisfy the linearized system, with forcing terms that are products of lower derivatives whose orders add up to i. By induction, after division by e^{iεy}, derivatives of x, q, u are at most C_R, those of ζ at most C_RH, those of ζ′ at most C_RE^{1/2}H; the last two hold also for ζ, ζ′ themselves. In E∇Q̂ each term contains ∇Q̂ = O(G) or at least one derivative of ζ: at most C_REH. In E′Q̂ each term contains Q̂ = O(G²), or ∇Q̂ and one derivative of ζ, or two derivatives of ζ: at most C_REH² ≤ C_R. In ûζ′ each term contains one factor ζ′ or a derivative of it: at most C_RE^{1/2}H ≤ C_REH. In u′ the products are at most C_R(1 + EH²). So (6) applies with γ = iε, F ≤ C_R and, for i ≥ 2, zero boundary data, and
|∂^iΣ_Y| ≤ C_R on 𝒫 for i ≤ r, uniformly in Y.
By Arzelà and Ascoli a subsequence Y_n → ∞ converges in C^{r−1} = C^N to a map Σ on 𝒫.

**(9) Solutions in 𝒯 lie on the graph.** Let w be a solution in 𝒯 with t = (x,ζ,u)(0) in the interior of 𝒫. (These t define the neighbourhood 𝒩 of w̄.) The first segment of (8), started from w, leads to a solution v_Y of BVP(t,0) with (∗). By (7) it is the one that defines Σ_Y(t). Integrating (6′) along the segment,
|v_Y(y) − w(y)| ≤ C(|q_w(Y)| + C_Re^{−νY/4})e^{−λ(Y−y)}.
At y = 0 let Y = Y_n → ∞: (q,ζ′)(0) = Σ(t) for w.

**(10) The form ϑ.** By (9) v_Y → w uniformly on [0,Y], because q_w(Y) → 0. So for large Y v_Y stays in the region where the modified system is the original one, and so do its linearizations. For a tangent vector δt, (ωϑ)′ = 2ω dE₀ with ω = exp(−4k∫₀^yu), and dE₀ is constant in y. So ϑ(0) = ω(Y)ϑ(Y) − 2J_YdE₀, J_Y = ∫₀^Yω. By (9), ∫₀^yu ≥ u_*y − C_R on [0,Y], uniformly in Y. So by (6) |ω(Y)ϑ(Y)| ≤ C_Re^{−4ku_*Y + εY} → 0, and J_Y → J = ∫₀^∞exp(−4k∫₀^yu_w) ∈ (0,∞) by dominated convergence. As Σ_{Y_n} → Σ in C¹, in the limit ϑ = −2J dE₀ at t on the graph of Σ. ∎

## Remarks

1. *Why a smooth graph is better here than the method of `smooth_potentials.md`.* In the valley the transverse direction has expansion rates of order e^{αx/2}, and the counting used there cannot pay for them. But the tail solutions are exactly those that do not use the expanding directions, and the gap between the rates (at most ε along the graph, at least about 4ku_* off it) is as large as we want. So the graph is as smooth as we want, and the classical theorem of Sard applies.
2. *Ridges are easier:* no solution can stay near a ridge except on the crest itself, and there only one scalar is left.
3. *Examples.* N = 3, Q = (cosh z₁ − 1) + (cosh z₂ − 1) (valley) or its negative (ridge), B = const ± e^{−x} for large x.
4. *Not covered.* Valleys with zeros of higher order; zeros near which Q changes sign; lower exponentials that also depend on z; more than one direction x in which the scalars run away; the analogue for small curvature.
5. *Numerical test of Proposition S (evidence, not proof).* `checks/check_M_graph.py`: N = 3, Q = (cosh z₁ − 1) + 1.5(cosh z₂ − 1) + 0.3(cosh(z₁+z₂) − 1), B′ = −0.2e^{−x}, k = ¼. The solutions of BVP(t,0) give ϑ + 2J dE₀ ≈ 2·10⁻³, 3·10⁻⁵, 5·10⁻⁷ for Y = 6, 10, 14, where |ϑ| is up to 1.
