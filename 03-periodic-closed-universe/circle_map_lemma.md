# Lemma D (a singular linear equation over a circle map close to the identity)

Takumi Ishii, 25 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed by a human expert. Two AI systems read it step by step: Gemini (Google) the first version, Claude (Anthropic) the second. They found no fatal error; their corrections are included, the last ones (wording) were not read again. Used in `nonexistence_without_mirror_symmetry.md`. Numerical test: `checks/circle_map_lemma.py` (the smallest singular value behaves like const·ε^{1/2}, so the power below is sharp).

**Setting.** Circle of length T, θ = 2πu/T, T bounded and bounded away from 0. γ > 0, p ≥ 2, k ≠ 0, c_1 are real constants. h_ε, 0 < ε ≤ ε_0, are C² circle maps (h(u+T) = h(u)+T) with
 h = u + γε(cos θ + o(1)), h′ = 1 − (2πγε/T)(sin θ + o(1)), |h″| ≤ Cε, o(1) uniform for ε → 0.

**Lemma D.** Let a be continuous, ℓ ∈ C¹, q, n continuous, all T-periodic, with
 (1) a − (h′)^p a∘h = ℓ + n, ℓ′ = 2ka + c_1ℓ + q.
Then for ε ≤ ε_1: sup|a| ≤ C_1 ε^{−1/2}( sup|q| + ε^{−1} sup|n| ).
C_1 and ε_1 ≤ 1 depend only on C, a common bound η(ε) → 0 for the o(1), γ, p, k, c_1 and the bounds for T.
 The Lemma is an estimate for given functions a, ℓ. It does not say that (1) can be solved for given q, n. For fixed ε this is false for infinitely many independent reasons: for every u that is not a fixed point ν_u(f) = Σ_{j∈ℤ}(h^j)′(u)^p f(h^j(u)) converges for f ∈ C⁰ and vanishes for f = a − h′^p a∘h, and ℓ depends on a only through a compact operator (and a constant), so the range has infinite codimension.

(If p is not an integer, read |w|^p for w^p, |w|^p/w for w^{p−1} and w|w|^p for w^{p+1} below.) Notation: M = sup|a|, Q = sup|q|, R = ε^{−1}sup|n|, L = sup|ℓ|, κ = 2|k|. C is a constant that may change. We must show M ≤ Cε^{−1/2}(Q+R) + o(1)M. As L ≤ CM + εR, |ℓ′| ≤ C(M+Q+R).

**Step 1: L ≤ Cε^{1/2}(M+Q+R).** Let |ℓ(u_0)| = L > 0 and M′ = M+Q+R; L ≤ CM′. Then |ℓ| ≥ L/2 on an interval around u_0 of length ≥ cL/M′. Steps of h are ≤ Cε, so the orbit u_j = h^j(u_0) stays there for j ≤ c_0L/(M′ε), and we take c_0 so small that this number is ≤ 1/ε. If it is < 1, then L < c_0^{−1}εM′ and we are done. Otherwise let N be its integer part, N ≥ c_0L/(2M′ε). For j ≤ 1/ε, c ≤ (h^j)′ ≤ C. From (1), a(u_0) − (h^N)′^p a(u_N) = Σ_{j<N}(h^j)′^p(ℓ+n)(u_j). ℓ has one sign on the orbit. So cNL ≤ CM + CNεR, L ≤ CM/N + CεR ≤ CεMM′/L + CεR. Multiply by L ≤ CM′: L² ≤ CεM′². ∎

**Step 2: the vector field.** By the form of h there are two fixed points: a sink u_+ (θ = π/2 + o(1)) with μ = h′(u_+) = 1 − cε(1+o(1)), and a source u_−. They divide the circle into two arcs; on one h moves points to the right, on the other one to the left. Fix δ = T/12 once and for all (the constants may depend on it) and let D be the circle without the δ-neighbourhood of u_−. For u ∈ D the orbit reaches a small neighbourhood of u_+ after ≤ C/ε steps, and |u_n−u_+| + (hⁿ)′(u) ≤ Ce^{−cεn}. Let ζ(u) = lim μ^{−n}(hⁿ(u)−u_+). Then log ζ′ = Σ_n log(h′(u_n)/μ) is bounded, because |h′(u_n)−μ| ≤ Cε|u_n−u_+|, and (log ζ′)′ = Σ_n(h″/h′)(u_n)(hⁿ)′ is bounded. So ζ ∈ C², and w := ln μ·ζ/ζ′ satisfies on D
 (2) w∘h = h′w, w ∈ C¹, |w′| ≤ Cε, cε|u−u_+| ≤ |w| ≤ Cε|u−u_+|, w′ = −cε(1+O(|u−u_+|)) near u_+ (c of size 1).
h is the time-one map of du/dx = w(u). We use x as a coordinate on each component of D∖{u_+}; x → +∞ at u_+, h: x ↦ x+1, d/dx = w d/du. For the source make the same construction with h^{−1} and change the signs of the field and of the coordinate: on the circle without a neighbourhood of u_+ there is w (again called w) with w∘h = h′w, |w′| ≤ Cε, cε|u−u_−| ≤ |w| ≤ Cε|u−u_−|, h is again the time-one map of du/dx = w, x → −∞ at u_−, and now w′ = +cε(1+O(|u−u_−|)) near u_−. The two fields are used on different halves; they need not agree.

**Step 3: the sum formula.** Put G = w^p a. By (1), (2) G(x) − G(x+1) = w^p(ℓ+n). At u_+ G → 0. So G(x) = Σ_{j≥0}[w^p(ℓ+n)](x+j). (In the half of the source G(x) = −Σ_{j≥1}[w^p(ℓ+n)](x−j).) With B(t) = t − ⌊t⌋ − ½ and g = w^pℓ,
 Σ_{j≥0}g(x+j) = ∫_x^∞g dy + ½g(x) + ∫_x^∞B(y−x)g_y(y)dy, −Σ_{j≥1}g(x−j) = −∫_{−∞}^xg dy + ½g(x) − ∫_{−∞}^xB(y−x)g_y(y)dy.
Hence
 (3) a = a_0 + ½ℓ + r, a_0 := w^{−p}∫_x^∞w^pℓ dy (source: −w^{−p}∫_{−∞}^xw^pℓ dy), r := w^{−p}[Σ_{j≥0}(w^pn)(x+j) + ∫_x^∞B g_y dy] (source: −w^{−p}[Σ_{j≥1}(w^pn)(x−j) + ∫_{−∞}^xB g_y dy]),
 (4) (w^pa_0)_u = −w^{p−1}ℓ.
Let λ(u) be the maximum of |ℓ| between u and the fixed point of the half. As |w| ~ εd by (2), |a_0(u)| ≤ C_4ε^{−1}λ(u), where C_4 depends only on p and the constants in (2) (the number c_3 of Step 4 does not occur here), and a_0 extends continuously to the fixed point. *Claim:* |r(u)| ≤ C(λ(u)+Q+R+εM).
 *Proof.* d(u) = distance to the fixed point; |w| ~ εd. (i) Σ|w^pn| ≤ |w|^pΣ(h^j)′^p·εR ≤ C|w|^pR. (ii) g_y = pw^pw′ℓ + w^{p+1}(2ka+c_1ℓ+q). The first term gives ≤ Cε∫|w|^{p−1}|ℓ|du ≤ C|w|^pλ, the terms c_1ℓ+q give ≤ ∫|w|^p(C λ+Q)du ≤ C|w|^p(λ+Q). (iii) In 2k∫B w^{p+1}a dy insert (3). The part ½ℓ is as in (ii). For the part a_0 use that B has mean 0 over a period: |∫_cell Bf| ≤ ½∫_cell|f_y|, and (w^{p+1}a_0)_y = w^{p+1}w′a_0 − w^{p+1}ℓ; so it is ≤ C∫|w|^p(ε|a_0|+|ℓ|)du ≤ C|w|^p(λ + ε sup|a_0|). The part r gives ≤ C∫|w|^p|r|du. Let S_r = sup|r| (finite: (i), (ii) and the direct bound CM of (iii)). As |a_0| ≤ M+L+|r| and εL ≤ C(εM+R), all together ρ = |w|^p|r| satisfies
 ρ(u) ≤ α(u) + C|∫_u^{u_±}ρ|, α := C|w|^pF, F := λ+Q+R+εM+εS_r.
 |w|^p is not monotone in d, but |w| ~ εd by (2), so at a point nearer to the fixed point |w| is ≤ C|w(u)|, and λ does not decrease with d. So α there is ≤ Cα(u), and the integral form of Gronwall's lemma gives ρ ≤ Cα, |r(u)| ≤ C(λ(u)+Q+R+εM+εS_r). Take first the supremum over u: S_r ≤ C(L+Q+R+εM) for small ε. Then εS_r ≤ C(εL+Q+R+εM) ≤ C(Q+R+εM), and this is put back into the estimate at the point u. ∎
 So
 (5) ℓ_u = 2ka_0 + q̃, |q̃(u)| ≤ C(λ(u)+Q+R+εM).

**Step 4: the arc I_e where kw < 0**, together with the two fixed points (k is constant, so w has the sign opposite to k there; h moves right if k < 0). There |a| ≤ C(ε^{1/2}M+Q+R) =: S_e, up to the fixed points.
 By Step 1 |q̃| ≤ S := C(ε^{1/2}M+Q+R) (ε small). Let w > 0, k < 0 (the other case is the same after u → −u) and consider the half of the sink, on [α,u_+], where α is at distance δ from u_−. From (4), (5)
 (6) (w^pa_0ℓ)_u = −w^{p−1}ℓ² − κw^pa_0² + w^pa_0q̃.
Fix u_* with d_* = d(u_*) ≥ c_3ε, at distance ≥ 2δ from u_−. Multiply (6) by χ = exp(−c_2|∫_{u_*}^uw^{−1/2}|) and integrate over [α,u_+]. |χ′|w^p|a_0ℓ| ≤ c_2χw^{p−1/2}|a_0ℓ| ≤ ½c_2χ(w^{p−1}ℓ²+w^pa_0²) is absorbed for small c_2 = c_2(κ). At u_+ the boundary term is 0, at α it is ≤ e^{−c/√ε}(M+Q+R)², smaller than every power of ε. So
 ∫χ(w^{p−1}ℓ²+w^pa_0²)du ≤ C∫χw^pq̃²du + (exp. small) ≤ C w(u_*)^p (εd_*)^{1/2}S², C = C(c_3).
 For the last step put t = (d/ε)^{1/2}, t_* = (d_*/ε)^{1/2} ≥ √c_3. Then w ~ ε²t², |du| = 2εt dt, w(u_*)^p(εd_*)^{1/2} ~ ε^{2p+1}t_*^{2p+1}, so ∫χw^p du ≤ Cε^{2p+1}∫e^{−c|t−t_*|}t^{2p+1}dt ≤ Cε^{2p+1}(1+t_*^{2p+1}) ≤ C(1+c_3^{−p−1/2})w(u_*)^p(εd_*)^{1/2}. (This is the first constant that depends on c_3. Until c_3 is chosen under *Near u_+*, everything holds for each c_3 > 0; S does not depend on c_3.) The boundary term is ≤ Cε^{p−1}e^{−c/√ε}S², because S contains ε^{1/2}M, so (M+Q+R)² ≤ Cε^{−1}S²; for ε ≤ ε_1(c_3) it is smaller than the main term. Let J be the interval of length c_5(εd_*)^{1/2} next to u_*, on the side away from u_+, with c_5 = min(1,√c_3,c(δ)). Then |J| ≤ d_*, d_* ≤ d ≤ 2d_* on J, so w is comparable with w(u_*) there, and χ ≥ c. On J this gives a point u_1 ∈ J with |a_0(u_1)| ≤ C(c_3)S, and ∫_J|ℓ|du ≤ C(c_3)|J|(εd_*)^{1/2}S. By (4) |a_0(u_*)| ≤ C|a_0(u_1)| + C∫_J|ℓ|/w du ≤ C(c_3)S, for all u_* with d_* ≥ c_3ε. Also there is u_2 ∈ J with |ℓ(u_2)| ≤ C(c_3)(εd_*)^{1/2}S.
 *Near u_+.* Order of the constants: C_4 (Step 3) does not depend on c_3; fix c_3 with C_4c_3κ ≤ ½; then c_5, C(c_3), ε_1. Let u_* now be the point with d_* = c_3ε, u_2 ∈ J as above, |ℓ(u_2)| ≤ C(c_3)εS, and m = max|a_0| on d ≤ c_3ε. For d(u) ≤ c_3ε integrate (5) from u_2 to u_*, where |a_0| ≤ C(c_3)S has just been shown, and then from u_* to u, where |a_0| ≤ m: |ℓ(u)| ≤ C(c_3)εS + c_3εκm. So m ≤ C_4ε^{−1}max_{d≤c_3ε}|ℓ| ≤ C(c_3)S + ½m, m ≤ CS.
 The half of the source is the same with h^{−1}. The two halves cover the arc, whose length is T/2+o(1) > 4δ. By (3), Step 1 and the claim |a| ≤ CS inside the arc, and at the fixed points by continuity of a. ∎
 *Consequence at the fixed points* (they belong to both arcs): ℓ(u_±) = (1−h′^p)a − n, so |ℓ(u_±)| ≤ Cε S.

**Step 5: the arc I_o where kw > 0.** Take one half, y = distance from the fixed point u_±, ω = |w|. Let 𝒜 = κωa_0² + ℓ². (4), (5) become, for the outward derivative and with a sign s_0 = ±1,
 ωa_0,_y + pω_ya_0 = s_0ℓ, ℓ_y = −s_0κa_0 + (±)q̃,
so 𝒜_y = −(2p−1)κω_ya_0² ± 2ℓq̃. On a neighbourhood of the fixed point that does not depend on ε, ω_y > 0 by (2), and this term has the good sign; outside it y ≥ c, so ω ≥ cε and |ω_y| ≤ Cε ≤ Cω. So 𝒜_y ≤ C𝒜 + 2|ℓ||q̃|. (Divide by (𝒜+τ²)^{1/2} and let τ → 0 where 𝒜 may vanish.) a_0 is bounded, so 𝒜(0) = ℓ(u_±)². For b(y) = max_{[0,y]}𝒜^{1/2}, λ ≤ b, we get b(y) ≤ C|ℓ(u_±)| + C∫_0^y(b+Q+R+εM), hence
 𝒜^{1/2}(y) ≤ C(εS + y(Q+R+εM)).
For y ≥ ε: |a_0| ≤ C(εy)^{−1/2}𝒜^{1/2} ≤ C S + Cε^{−1/2}(Q+R+εM). For y ≤ ε: |ℓ| ≤ Cε(S+Q+R+εM), and |a_0| ≤ Cε^{−1}max_{[0,y]}|ℓ| ≤ CS, as Q+R+εM ≤ CS. The two halves cover I_o. With (3) and |r| ≤ C(b+Q+R+εM): |a| ≤ C S + Cε^{−1/2}(Q+R) + Cε^{1/2}M.

**End.** Steps 4 and 5 give M ≤ Cε^{−1/2}(Q+R) + Cε^{1/2}M. ∎

*Remarks.* 1. No continuity modulus of a is used. A function a that oscillates on the scale ε of one step of h is excluded by Step 3: G is a sum over the forward (backward) orbit, and it is 0 at the fixed points. 2. On I_o the solutions of the homogeneous equation oscillate on the scale ε^{1/2}; this causes the factor ε^{−1/2}. 3. For the term with n the factor ε^{−1/2} is probably not needed (numerical observation of an AI referee); we do not use this.
