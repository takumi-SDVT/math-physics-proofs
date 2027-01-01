# Theorem P: several parallel branes, any number of scalars

**Status.** Paper proofs by Claude. They were read line by line only by a separate session of the same AI system (Claude), which is weaker than a reading by a different system: Theorem P1 "correct", Theorem P2 "correct after a small repair" of the proof of the lemma in Step 5, no counterexample. The repair and the points of wording are made; the repaired text was not read again. **No human has refereed any of it, and no system of another developer has read this text. Not in Lean.**
**Credit.** Theorem P1 for two branes, the function C + B·E that corresponds to F below, and Remarks 4 and 5 are also contained, with a proof by Sard's theorem, in the report of the literature search made with GPT (OpenAI). We had planned the same argument independently and checked it. Both examples in Remark 3 come from the Claude session that read the proof; we proved them again.
**Novelty.** For one scalar and solutions in general position the need for a fine-tuning with a second brane is known: O. DeWolfe, D. Z. Freedman, S. S. Gubser, A. Karch (arXiv:hep-th/9909134, §3.1), C. Csáki, J. Erlich, C. Grojean, T. J. Hollowood (arXiv:hep-th/0004133, §2, by counting free parameters and conditions), N. Tetradis (arXiv:hep-th/0012106). The last one also estimates how the curvature responds to a change of the tension near a tuned solution. Two searches with AI systems found no statement for several scalars and all smooth data, and none on the length of the set of tensions with small curvature. They were not exhaustive. The lemma in Step 5 is close to results of Y. Yomdin (Math. Ann. 264 (1983) 495–515) on near-critical values; we give a proof.

## Setting

k > 0, V ∈ C^∞(ℝ^N), with no condition on its growth. The metric is a(y)²g₄ + dy², g₄ flat, de Sitter or anti-de Sitter with curvature μ ∈ ℝ (μ = h² for Hubble rate h, −1/L² for anti-de Sitter of radius L). u = −a′/(ka). In the bulk
(1) φ′ = p,  p′ = 4kup + ∇V(φ),  u′ = 2|p|² + μ/(ka²),  (2) E := ½|p|² − V(φ) − ku² + μ/(ka²) = 0.
The brane whose vacuum energy is c sits at y = 0, and a(0) = 1. Its brane function is U(φ,c), smooth with ∂_cU > 0 (for example T + cf, f > 0).
*One side.* y ≥ 0 measures the distance from this brane. There are m ≥ 1 further branes at 0 < y₁ < … < y_m, with fixed smooth functions t₁, …, t_m on ℝ^N. The last one is the end of space, with reflection symmetry:
(3) at y_i, i < m: φ and a are continuous, u(y_i+) − u(y_i−) = 2t_i(φ), p(y_i+) − p(y_i−) = ∇t_i(φ);  at y_m: u = −t_m(φ), p = −½∇t_m(φ).
*At y = 0*, either reflection symmetry:
(4) u(0) = U(φ(0),c), p(0) = ½∇U(φ(0),c),
or two sides, each as above with its own potential V_±, its own branes, and the same k, μ, φ(0), a(0) = 1:
(4″) u₊(0) + u₋(0) = 2U(φ(0),c),  p₊(0) + p₋(0) = ∇U(φ(0),c).
(2) holds in every segment. The distances y_i are not fixed. Nothing but φ(0), the distances and μ may change when c changes.

**Theorem P1 (flat branes).** The set S of all c for which there is a solution with μ = 0 has Lebesgue measure zero. For one side it is enough that V, t_i and U are of class C^{N+m+1}; for two sides with m₊ and m₋ further branes, C^{2N+m₊+m₋+1}.

**Theorem P2 (small curvature of either sign).** For R ≥ 1 and h₀ ∈ (0,1] let S(h₀,R) be the set of c ∈ [−R,R] that have a solution with |μ| ≤ h₀², with |φ|, |p|, |u| ≤ R everywhere and all y_m ≤ R. For every δ > 0 there is C, which depends on δ, R, k and the functions V, t_i, U but not on h₀, with |S(h₀,R)| ≤ C·h₀^{2−δ}. (|·| is Lebesgue outer measure.)

We have no value for C. Both hold also for a field space that is any Riemannian manifold with a countable base, with |φ| ≤ R replaced by φ ∈ K, K compact.

## Proof

**Step 1. Shooting from the end.** Consider one side. The parameters are q, ℓ₁, …, ℓ_m and the curvature, where q = φ(y_m), ℓ_i = y_i − y_{i−1}, y₀ = 0. Put a = 1 at y_m, start there with (3) at y_m, and integrate (1) inwards, with the jumps (3). At y = 0 divide a by a(0) and multiply μ accordingly by a(0)^{−2}. So the natural parameter is ν, the curvature in the normalization a(y_m) = 1, and μ = ν/a(0)². On the open set Ω of parameters (q,ℓ,ν) for which the integration is possible (ℓ_i may be negative or zero here), φ(0), p(0), u(0), μ and the numbers E_i, the values of E in the segments (y_{i−1},y_i), are smooth functions. The constraint E_i = 0 is not imposed. E is constant in each segment: E′ = p·(4kup + ∇V) − ∇V·p − 2ku(2|p|² + b) + 2kub = 0, with b = μ/(ka²), b′ = 2kub.

**Step 2. An identity.** Let ϑ = du − 2p·dφ, J_i = ∫_{y_{i−1}}^{y_i}a⁴dy, A = ∫₀^{y_m}a²dy, with a(0) = 1. *On Ω, at y = 0,*
(5) ϑ = −2Σ_iJ_idE_i + (1/k)(A dμ − μ dA).
*Proof.* For variations at fixed y, (1) gives ϑ′ = d(2|p|² + b) − 2(4kup + ∇V)·dφ − 2p·dp, and dE = p·dp − ∇V·dφ − 2ku du + db, so ϑ′ = 4kuϑ + 2dE − db. As (a⁴)′ = −4kua⁴ and a⁴db = (1/k)(a²dμ − μ d(a²)),
(a⁴ϑ)′ = 2a⁴dE − (1/k)(a²dμ − μ d(a²)).
At a brane, the variation of the state at the moving point y_i is the variation at fixed y plus the derivative along the solution times dy_i. So ϑ_moving = ϑ + (u′ − 2|p|²)dy_i = ϑ + (μ/(ka²))dy_i, on both sides of the brane. By (3) ϑ_moving is the same on both sides, because 2dt_i − 2∇t_i·dφ = 0. So ϑ at fixed y is continuous across y_i, i < m. At y_m, ϑ_moving = −dt_m + ∇t_m·dφ = 0, so ϑ = −(μ/(ka²))dy_m there. Integrate from 0 to y_m:
−(μ/k)a(y_m)²dy_m − ϑ(0) = 2ΣJ_idE_i − (1/k)[A dμ − μ∫₀^{y_m}d(a²)dy],
and ∫₀^{y_m}d(a²)dy + a(y_m)²dy_m = dA. ∎ (Checked by finite differences for N = 2 and m = 2: `checks/check_P_branes.py`; and by the reader for m = 1, 2, 3, also on a curved field space: `checks/check_P_reader.py`.)

**Step 3. c as a critical value.** *Reflection symmetry.* On the open subset Ω′ of Ω where u(0) lies in the range of U(φ(0),·), define C by U(φ(0),C) = u(0). It is smooth, and
∂_cU·dC = du − ∇U·dφ = ϑ + (2p − ∇U)·dφ(0).
At a solution for c we have C = c, E_i = 0 and 2p = ∇U. Put
F = C + Σ_i(2J_i/∂_cU)E_i.
So at a solution F = c, and by (5)
(6) dF = (1/(k∂_cU))(A dμ − μ dA).
*Two sides.* The parameters are those of both sides, with ν₊ and ν₋ replaced by functions of a common μ as in Step 6 (near μ = 0, which is all that is used; for μ = 0 this means ν₊ = ν₋ = 0). Define C by 2U(φ₊(0),C) = u₊(0) + u₋(0), on the open set where this is possible. Then 2∂_cU·dC = ϑ₊ + ϑ₋ + 2p₋·(dφ₋ − dφ₊) + (2p₊ + 2p₋ − 2∇U)·dφ₊, where all is taken at y = 0. Put
F = C + Σ(J_i/∂_cU)E_i − (p₋/∂_cU)·(φ₋(0) − φ₊(0)),
with the sum over the segments of both sides. At a solution F = c, and (6) holds with A₊ + A₋ in place of A and 2∂_cU in place of ∂_cU.

**Step 4. Proof of P1.** Let μ = 0, that is ν = 0. F is a smooth function of (q,ℓ) ∈ ℝ^{N+m} (both sides: ℝ^{2N+m₊+m₋}) on an open set. By (6), dF = 0 at every solution, and F = c there. So S is contained in the set of critical values of F. By the theorem of Morse and Sard it has measure zero. Under the conditions stated F is of class C^l, where l is the number of variables, which is enough for a real-valued function: if V, t_i, U ∈ C^{r+1}, then ∇V, ∇t_i, ∇U, ∂_cU ∈ C^r, so the states at y = 0 and C, J_i, E_i, ∂_cU are of class C^r in the parameters. ∎

**Step 5. Near-critical values.** *Lemma.* Let F₀ be a C^∞ function on a neighbourhood of a compact set K ⊂ ℝ^l, M > 0 and δ > 0. There is C such that for 0 < λ ≤ 1 the set {c : |c − F₀(x)| ≤ Mλ for some x ∈ K with |∇F₀(x)| ≤ Mλ} has measure at most Cλ^{1−δ}.
*Proof.* Take r ≥ 2 with l/r ≤ δ. Choose ρ > 0 such that F₀ is smooth on a neighbourhood of the closed 2ρ-neighbourhood K′ of K. Let ε = λ^{1/r}, and let λ₀ ≤ 1 be so small that open cubes of side 2ε have diameter at most ρ for λ ≤ λ₀.
*Case λ₀ < λ ≤ 1.* Each c of the set lies within Mλ of a value of F₀ on K, so the measure is at most a constant C′, and C′ ≤ C′λ₀^{−(1−δ)}λ^{1−δ}. (We may assume δ < 1.)
*Case λ ≤ λ₀.* Cover K by at most Cε^{−l} open cubes of side 2ε that meet K. They lie in K′. On one cube let P be the Taylor polynomial of F₀ of degree r − 1 at the centre. Then |F₀ − P| ≤ Cε^r = Cλ and |∇F₀ − ∇P| ≤ Cε^{r−1}, with constants that depend on the derivatives of F₀ on K′. So at the points x considered, |∇P| ≤ C₁ε^{r−1}. The set Y = {|∇P|² < 4C₁²ε^{2(r−1)}} in the open cube is semialgebraic, of a complexity that depends only on l and r. After rescaling the cube to unit size, Y is covered by the images of at most C(l,r) maps of class C¹ from open unit cubes (0,1)^n, n ≤ l, to Y with first derivatives at most 1 (Yomdin and Gromov; Binyamini and Novikov, arXiv:2009.02082, Theorem 1). So on each of these images P varies by at most Cε·ε^{r−1} = Cλ. So the c that belong to one cube lie in at most C(l,r) intervals of length Cλ. Altogether the measure is at most Cε^{−l}λ = Cλ^{1−l/r} ≤ Cλ^{1−δ}. ∎

**Step 6. Proof of P2.** Let 𝒦 be the set of parameters (q,ℓ,ν) of all solutions in the definition of S(1,R), h₀ = 1. Along them the states are bounded by R, and |log a| ≤ kR². So 𝒦 is bounded, and limits of such solutions are integral curves with the same bounds that satisfy all conditions, except that some distances may be 0. So the closure of 𝒦, which we call 𝒦 again, is a compact subset of Ω′. In particular the part 𝒦₀ of 𝒦 with ν = 0 is compact. By μ = ν/a(0)² we have ∂μ/∂ν = a(0)^{−2} > 0 at ν = 0. So there are ν₀ > 0 and a neighbourhood X of the compact set of all x = (q,ℓ) with (x,0) ∈ 𝒦₀ such that X × (−ν₀,ν₀) lies in Ω′ and ∂μ/∂ν > 0 on it. For fixed x the map ν ↦ μ is strictly increasing there, so (x,μ) are coordinates on this set; after X is made a little smaller, they take all values in X × (−μ₀,μ₀) for some μ₀ > 0. We use (x,μ) from now on; with a point (x,μ) the whole segment from (x,0) to (x,μ) belongs to X × (−μ₀,μ₀). For |μ| ≤ h₀², h₀ small, all solutions in question lie in this set, with x in a fixed compact subset of X, by compactness. (For the other h₀ use |S| ≤ 2R and enlarge C.) For two sides do this on each side.
In these coordinates F, A and ∂_cU are smooth, with bounded derivatives near 𝒦₀. Let λ = h₀² and F₀(x) = F(x,0). At a solution, (6) gives ∂_xF = −(μ/(k∂_cU))∂_xA, so |∂_xF(x,μ)| ≤ Cλ. Hence |∇F₀(x)| ≤ Cλ and |c − F₀(x)| = |F(x,μ) − F(x,0)| ≤ Cλ. By the Lemma |S(h₀,R)| ≤ Cλ^{1−δ/2} = Ch₀^{2−δ}. ∎

*Curved field space.* The same with dφ, ∇ and covariant derivatives: for a family of solutions D(φ′) = (D dφ) as in Theorem H‴, only first-order rules are used in (5). In (6) for two sides the product p₋·(φ₋ − φ₊) is read in a chart near the common point. So F is defined only locally there. Cover the set of solutions by countably many charts for P1 and, as 𝒦 is compact, by finitely many for P2, and apply Step 4 and the Lemma in each of them. ∎

## Remarks

1. *What it says.* With a second brane at a finite distance, as in the models of Randall and Sundrum with a stabilized distance, scalars do not hide a set of tensions of positive length, for any number of scalars and any smooth potential, without any condition on the growth of V. So for smooth data an interval of hidden tensions, as in the example with two scalars in `two_scalars.md` (Theorem 4 there), needs an infinitely long fifth dimension. This concerns regular solutions of (1) with the brane conditions above, that is an action with two derivatives.
2. *The response.* At a flat solution through which there is a differentiable family, (6) with F = c gives dμ/dc = k∂_cU/A, A = ∫₀^{y_m}a²dy > 0 (two sides: 2k∂_cU/(A₊+A₋)). A is the factor in the four-dimensional Planck mass. So μ ≈ k∂_cU·δc/A, the usual relation between vacuum energy and expansion. Nothing suppresses the response except the two factors ∂_cU and 1/A themselves, which can be small; Remark 5 uses this.
3. *Neither the exponent 2 nor the loss δ can be improved.* Let g ≥ 0 be a smooth function on ℝ that is constant = 2^{−n} near 1/n for every n ≥ 1, and 0 on (−∞,0]. (It exists, because 2^{−n} tends to 0 faster than every power of 1/n.) We use constant scalars at points near which all the functions involved are constant. If there V = −kv², U = 1 + c = v + d and −t₁ = v + e with v ≥ 1 and 0 < d < e ≤ 2d, then u′ = k(u² − v²), u(0) = v + d, u(y₁) = v + e is a solution, with μ = k²d(2v + d) and
y₁ = (1/(2kv))·log[(e/d)·(2v + d)/(2v + e)] ≤ log 2/(2k).
*Exponent.* N = 1, V = −k, t₁ = −1 − g(φ). For c ∈ (0,½) take v = 1, d = c, e = 2^{−n} with c < 2^{−n} ≤ 2c, φ ≡ 1/n. So for R large, h₀ small, S(h₀,R) contains (0, h₀²/(3k²)].
*Loss.* N = 2, φ = (x,z), V = −k(1 + g(x))², t₁ = −1 − g(x) − g(z). For j ≥ 1 and d ∈ (0,½) take x ≡ 1/j, v = 1 + 2^{−j}, c = 2^{−j} + d, and z ≡ 1/n, e = 2^{−n} with d < 2^{−n} ≤ 2d. So for R large and η = h₀²/(4k²) small, S(h₀,R) contains the intervals (2^{−j}, 2^{−j} + η) for all j ≥ 1. Those with 2^{−j} ≥ η are disjoint. So |S(h₀,R)| ≥ η·⌊log₂(1/η)⌋, and the bound C·h₀² is false.
4. *S need not be discrete.* m = 1, U = 1 + c, t₁ = −t, V = −kt², t a positive smooth function: every critical point of t gives a flat solution with constant scalar and c = t − 1, for every distance. Critical values of t can accumulate. On ℝ they can even be dense in an interval (t constant near each integer j ≥ 1, with values that run through the rational numbers of the interval). So S can be dense, but by P1 its length is zero.
5. *|φ| ≤ R is needed in P2.* V = −k, U = 1 + cf with f > 0 smooth and f = ε_n near φ_n, ε_n → 0, |φ_n| → ∞, t₁ = −1 − 2f. For every c ∈ [1,3/2] and every n, φ ≡ φ_n, u(0) = 1 + cε_n, u(y₁) = 1 + 2ε_n, μ = k²(u(0)² − 1) is a solution with y₁ ≤ log 2/(2k). So for every h₀ > 0 a whole interval of c has curvature ≤ h₀².
6. *Not covered.* A fifth dimension that is a circle with no brane at which it is symmetric under reflection; the same method seems to apply, but we have not written out and checked this case. P2 without a bound on the distance (for the last brane far away one would combine the proof with that of Theorem H). Intersecting branes. Anything that depends on time; a static flat end state is excluded for almost all c by P1, but nothing is said about the evolution.
