# Theorem G: if all derivatives of V are bounded, no interval of tensions, for any number of scalars

**Status.** Paper proof by Claude, read twice, line by line, by separate sessions of the same AI system: a first version (Theorem G and Corollaries 1 and 2) and the full text including Theorem G′. No false step was found; the small gaps in wording that were found are filled. **No human has refereed it. Not in Lean.**
**Credit.** The idea that Theorem G extends to general smooth T and f, with an identity for ϑ off the constraint (2), comes from the first reading, and so do the places of the two gaps in the proof of the lemma cited in Step 3.
**Novelty.** Two literature searches with AI systems found neither this statement nor Theorem 4 of `two_scalars.md`. The principle behind the proof is known; see "What is known". So this is a new application of a known principle, not a new principle.

## Setting

k > 0. On y ≥ 0 consider

(1) φ' = p,  p' = 4k u p + ∇V(φ),  u' = 2|p|²,
(2) ½|p|² − V(φ) = k u²  (preserved by (1)),
(3) u(0) = c,  p(0) = 0.

A solution is **good for c** if it exists for all y ≥ 0, p and u are bounded, and u_∞ = lim u(y) > 0. S is the set of c that have a good solution.

## Statement

Let N ≥ 1, let r ≥ 2 be an integer, and let V ∈ C^{r+1}(ℝ^N) have bounded derivatives of orders 2, …, r+1. Let M₊ ≥ 0 with Hess V ≤ M₊. For a > 0 put Λ(a) = ½(a + (a² + 4M₊)^{1/2}).

**Theorem G.** The set of c that have a good solution with a = 4ku_∞ and

(4) r·a > N·Λ(a)

has measure zero.

**Corollary 1.** If V ∈ C^∞(ℝ^N) and every derivative of V of order ≥ 2 is bounded, then S has measure zero. (N arbitrary; the bounds may depend on the order.)
*Proof.* For every a > 0, (4) holds for large r. Take the union over r. ∎

**Corollary 2.** If V ∈ C^∞(ℝ^N), the set of c that have a good solution with φ bounded has measure zero. (N arbitrary, no other condition on V.)
*Proof.* For |φ| ≤ R replace V by χV with a cutoff χ = 1 on |φ| ≤ R+1, and use Corollary 1. Take the union over R ∈ ℕ. ∎

**Theorem G′ (general T and f).** Let V, T, f ∈ C^∞(ℝ^N), f > 0, all derivatives of V of order ≥ 2 bounded, and replace (3) by u(0) = U_c(φ(0)), p(0) = ½∇U_c(φ(0)), U_c = T + cf. Then the set of c that have a good solution has measure zero. The same holds without any bound on V for the c that have a good solution with φ bounded.

**Idea.** The one-form ϑ = du − 2p·dφ is multiplied by exp(4k∫u) along the flow, and at y = 0 it is dc. So a piece of the N-dimensional disc of starting points whose image at time y is still small and smooth has c-width about e^{−ay}. The number of such pieces needed to cover all good solutions is e^{o(y)} times the number created at arbitrarily small scales. By the theorem of Yomdin and Gromov the second number is at most e^{(NΛ/r)y}.

## Proof

Sup norms are used on ℝ^D, D = 2N+1. A state is X = (φ,p,u). Φ^t is the flow of (1) on ℝ^D; the vector field (p, 4kup + ∇V(φ), 2|p|²) is C^r.

**Step 0. Late times and classes.** Let a solution be good. Then ∫|p|² < ∞. Hess V is bounded and p, u are bounded, so ∇V(φ(y)) is bounded (a very large value would persist for a unit of time and make p large). So p' is bounded and p → 0; then p' is uniformly continuous, so p' → 0 and ∇V(φ) → 0.
Fix ū > 0 for which a₀ = 4kū satisfies (4). Choose ζ > 0 with NΛ(a₀)/r < a₀ − 4ζ. The numbers q, ε, σ below depend only on V, r, k, ū, ζ. For R ∈ ℕ and Y₀ ∈ ℕ let 𝒮 be the set of good solutions with
- |p| ≤ σ, |∇V(φ)| ≤ σ, |u − ū| ≤ σ for all y ≥ Y₀,
- |X| ≤ R on [0,Y₀], and c of a fixed sign with |c| ≥ 1/R.
For each admissible ū fix one choice ζ(ū), q(ū), ε(ū), σ(ū), before R and Y₀. The set of admissible ū is open, and the intervals (ū − σ(ū), ū + σ(ū)) cover it. Countably many suffice. So countably many classes 𝒮 contain all solutions of the theorem with c ≠ 0, and it is enough to show that c(𝒮) has measure zero.

**Step 1. The form ϑ.** Let X(y,s) be a C¹ family of solutions with (2). Then ∂_y[ϑ(∂_sX)] = 4ku·ϑ(∂_sX), where ϑ(δX) = δu − 2p·δφ. *Proof.* The left side is 4p·δp − 2(4kup + ∇V)·δφ − 2p·δp = 2p·δp − 2∇V·δφ − 8kup·δφ, and (2) gives p·δp − ∇V·δφ = 2kuδu. ∎
At y = 0, p = 0 and u = c, so ϑ = dc.

**Step 2. The derivative of the time-q map.** There is C₀, depending only on N, k, ū and the bounds of V, such that for every q ≥ 1, if ε and σ are small (depending on q),
‖DΦ^q(X)‖ ≤ K_q := C₀(1+q)e^{Λ(a₀)q} for all X with |X − X*(y)| ≤ 2ε, X* ∈ 𝒮, y ≥ Y₀.
*Proof.* During the time q such an orbit has |p| ≤ C_q(ε+σ) and |u − ū| ≤ C_q(ε+σ), and φ moves by at most C_q(ε+σ). Third derivatives of V are bounded (r ≥ 2), so the linearized equation has the coefficient matrix A_H + O(C_q(ε+σ)), A_H(δφ,δp,δu) = (δp, Hδφ + a₀δp, 0), with the fixed matrix H = Hess V(φ(0)). In the eigenvectors of H, A_H splits into blocks [[0,1],[h,a₀]] with |h| ≤ M₀ and h ≤ M₊, and a zero. The eigenvalues ½(a₀ ± (a₀²+4h)^{1/2}) have real part ≤ Λ(a₀), so ‖e^{A_Hq}‖ ≤ ½C₀(1+q)e^{Λ(a₀)q}, uniformly in h. Gronwall's inequality takes care of the small error. ∎ (The constraint (2) is not used: X need not satisfy it.)

**Step 3. The tool.** For a C^r map h on (0,1)^l put |h|_r = the largest of the suprema of the partial derivatives of orders 1, …, r of the components (the values of h are not included).
*Theorem (Yomdin, Gromov; in this form Theorem 1 of Binyamini and Novikov, arXiv:2009.02082).* Let X ⊂ [0,1]^n be a semialgebraic set of dimension l, given by polynomial equations and strict inequalities with sum of degrees β. (It need not be closed.) There are at most C(n,l,r,β) maps (0,1)^l → X of class C^r whose images cover X and whose partial derivatives of orders ≤ r are at most r!.
*Lemma.* Let τ : (0,1)^l → ℝ^D be C^r with |τ|_r ≤ 1. Let T_j : (−2,2)^D → ℝ^D, j ≥ 1, be C^r with |T_j|_r ≤ K, K ≥ 1. Put T^0 = id, T^j = T_j∘…∘T_1. There is C_r = C(r,l,D) such that for every n there are at most C_r(C_rK^{l/r})^n maps ψ : (0,1)^l → (0,1)^l of class C^r with
(a) h_j = T^j∘τ∘ψ is defined on (0,1)^l and has values in (−2,2)^D for 0 ≤ j ≤ n, and |h_n|_r ≤ 1;
(b) the images of the ψ cover G_n = {t : T^j∘τ(t) is defined and lies in (−1,1)^D for 0 ≤ j ≤ n}.
*Proof.* For an integer m the cube (0,1)^l is covered by (2m−1)^l open cubes of side 1/m contained in it. If |h|_r ≤ M, then on such a cube h varies by less than lM/m.
n = 0: take m = l, and keep the cubes that meet G_0. There τ has values in (−2,2)^D.
From n to n+1: let ψ belong to n, h = h_n, H = T_{n+1}∘h. By the chain rule |H|_r ≤ c_1K. (Constants c_i depend on r, l, D only.) Let κ > 0 and m = ⌈(c_1K/κ)^{1/r}⌉, and let a be the affine map onto one of the (2m−1)^l cubes of side 1/m. The partial derivatives of order r of H∘a are at most κ. Let P be the Taylor polynomial of H∘a of degree r−1 at the centre and R = H∘a − P. All partial derivatives of R of orders 0, …, r are at most c_2κ; for order r this is so because those of P vanish. Fix κ with c_2κ ≤ ¼. The set X = {(t,P(t)) : t ∈ (0,1)^l, |P(t)| < 3/2} is semialgebraic of dimension l, of a complexity bounded in terms of r, l, D. Rescale the second factor to (0,1)^D and apply the theorem. We get at most c_3 maps φ of class C^r into (0,1)^l (into the open cube, because X lies over it) with |φ|_r ≤ r!, |P∘φ|_r ≤ 3r!, whose images cover {|P| < 3/2}. Then |H∘a∘φ|_r ≤ |P∘φ|_r + |R∘φ|_r ≤ c_4. Let m′ ≥ 2lc_4 be an integer and b the affine map onto one of the (2m′−1)^l cubes of side 1/m′. For ψ′ = ψ∘a∘φ∘b we have h_{n+1} = H∘a∘φ∘b, |h_{n+1}|_r ≤ 1, and h_{n+1} varies by less than ½. Keep ψ′ only if its image meets G_{n+1}. Then h_{n+1} has values in (−3/2,3/2)^D. For j ≤ n the values are among those of the old h_j. This is (a).
(b): a point of G_{n+1} is ψ(a(t)) for some a and t, and |H(a(t))| < 1, so |P(t)| < 5/4. So t is in the image of some φ, and then of some φ∘b.
The number of maps grows by a factor of at most (2m)^lc_3(2m′)^l ≤ C_rK^{l/r}. ∎
(The T_j are different maps, no compactness is used, and C_r depends on neither n nor K. The lemma is, up to wording, Lemma 3.3 of Burguet, Liao and Yang, arXiv:1404.1771. We prove it here because two points are left out there; both can be filled. Values: subdividing makes derivatives small but not values, so pieces far from G_{n+1} must be dropped before T_{n+2} is applied; dropping loses nothing, because they contain no point of G_{n+1}. Boundary: there the maps φ go from [0,1]^l to [0,1]^l and are smooth only inside, so φ may run into the boundary, where the previous ψ is not smooth; with open cubes this does not happen. The exponent printed there is l/r, in the statement and in the proof (page 14 of the arXiv version, read as an image and in the text layer), as here. We could not open the published version, doi:10.1112/plms/pdv031.)

**Step 4. Choice of q, ε, σ.** By the choice of ζ we can fix q so large that
(5) C_rK_q^{N/r} ≤ e^{(a₀−3ζ)q}, C_r from Step 3 with l = N, D = 2N+1.
Then fix ε so small that Step 2 applies, that ε^{s−1} times the partial derivatives of order s of Φ^q are ≤ K_q for 2 ≤ s ≤ r on the 2ε-neighbourhood of the states X*(y), y ≥ Y₀, and that ε ≤ ¼ and 8kε ≤ ζ/2. (The derivatives of the vector field up to order r are bounded where |p|, |∇V|, |u| are bounded, so those of Φ^q are.) Last, fix σ > 0 so small that Step 2 applies, σ ≤ ε/8, 4kσ ≤ ζ/2, and m₀ = ⌊ε/(8σq)⌋ satisfies m₀ ≥ N·log 5/(ζq) (this is used in Step 5). So the order is ζ, q, ε, σ, and none of them depends on R, Y₀ or n.

**Step 5. Histories.** Let y_j = Y₀ + jq. Say that X, X* ∈ 𝒮 have the same n-history if |X(y_j) − X*(y_j)| < ε/2 for 0 ≤ j ≤ n. *𝒮 is covered by at most C_1e^{ζqn} sets such that any two members of one set have the same n-history.* *Proof.* For p and u this holds since 2σ < ε/2. φ moves by at most σq in a step, so by at most ε/8 in m₀ steps. Divide ℝ^N into cubes of side ε/8 and record the cube of φ at the times y_{im₀}. The first cube is one of C, since |φ(Y₀)| ≤ R; each later one is one of 5^N neighbours of the one before. Equal records give |φ − φ*| ≤ 3ε/8 at all y_j. The number of records is at most C·5^{N(n/m₀+1)} ≤ C_1e^{ζqn}. ∎
(This is the only place where the large-scale histories are counted, and it rests on ∫|p|² < ∞ from Step 0: u is bounded, so p → 0 and φ slows down. For a solution that kept moving at unit speed the count could be e^{hy} with h > a, and the argument would fail. The lemma of Step 3 counts only the histories inside one small moving box.)

**Step 6. The disc of starting points.** By (2) at y = 0, V(φ₀) = −kc². So for the fixed sign, c = ±(−V(φ₀)/k)^{1/2} is a C^{r+1} function of φ₀ near the starting points of 𝒮. The map φ₀ ↦ Φ^{Y₀}(φ₀,0,c(φ₀)) is C^r near the compact set of those φ₀ with |c| ≥ 1/R and |X| ≤ R on [0,Y₀]. Cover this compact set by L small cubes Q_i = α_i((0,1)^N), α_i affine, such that |ε^{−1}Φ^{Y₀}(α_i(t),0,c(α_i(t)))|_r ≤ 1 on (0,1)^N. (Take the open cubes, overlapping.) By continuity we can take the cubes so small that every solution that starts in some Q_i, good or not, exists on [0,Y₀] and has |X| ≤ R+1 there. L does not depend on n.

**Step 7. Conclusion.** Fix n, a set of Step 5 with a member X*, and a cube Q_i that contains a starting point of this set. Put X_j* = X*(y_j),
T_j(v) = ε^{−1}[Φ^q(X*_{j−1} + εv) − X_j*],  τ(t) = ε^{−1}[Φ^{Y₀}(α_i(t),0,c(α_i(t))) − X_0*].
Then |τ|_r ≤ 1, and |T_j|_r ≤ K_q on (−2,2)^{D} by Steps 2 and 4. If α_i(t) starts a member of the set, then T^j∘τ(t) = ε^{−1}(X(y_j) − X_j*) ∈ (−1,1)^D for 0 ≤ j ≤ n, so t ∈ G_n. So the starting points of the set in Q_i are covered by the images of at most C_r(C_rK_q^{N/r})^n maps α_i∘ψ of Step 3.
Let ψ be one of them. By (a), all solutions that start in the image of α_i∘ψ (good or not) have |X(y_j) − X_j*| < 2ε for 0 ≤ j ≤ n. u is nondecreasing in y, so u ≥ ū − σ − 2ε for y ≥ Y₀, and 4k∫_{Y₀}^{y_n}u ≥ (a₀ − ζ)nq. Also |p(y_n)| ≤ σ + 2ε ≤ 1. Put γ = c∘α_i∘ψ. By Step 1, for a unit coordinate vector e,
|∂_eγ| = exp(−4k∫_0^{y_n}u)·|ϑ(∂_eX(y_n))| ≤ C_2e^{−(a₀−ζ)nq}·ε,
since |∂_eX(y_n)| = ε|∂_eh_n| ≤ ε. (C_2 contains exp(−4k∫_0^{Y₀}u) ≤ e^{4k(R+1)Y₀}, by Step 6. Step 1 applies to all these solutions, because (2) holds for c = c(φ₀).) So γ((0,1)^N) lies in an interval of length C_3e^{−(a₀−ζ)nq}. By (5) and Step 5, the outer measure of c(𝒮) is at most
C_1e^{ζqn} · L · C_re^{(a₀−3ζ)qn} · C_3e^{−(a₀−ζ)qn} = C_4e^{−ζqn} → 0 as n → ∞. ∎

## Proof of Theorem G′

Work in the space of (φ₀,c) ∈ ℝ^{N+1}. Let X(·;φ₀,c) be the solution of (1) with X(0) = (φ₀, ½∇U_c(φ₀), U_c(φ₀)), whether (2) holds or not. Put E = ½|p|² − V(φ) − ku² and G(φ₀,c) = E at y = 0. Good solutions start in Z = {G = 0}.

**Step 8. Off the constraint.** For every solution of (1), E is constant. For a C¹ family of solutions of (1),
(6) ∂_y[ϑ(∂_sX)] = 4ku·ϑ(∂_sX) + 2∂_sE.
(Direct computation; `checks/check_G_offconstraint.py`.) At y = 0, ϑ = d_φU_c + f dc − ∇U_c·dφ₀ = f dc. So, with A(y) = 4k∫_0^yu,
(7) f(φ₀)∂_sc = e^{−A(y)}ϑ(∂_sX(y)) − 2∂_sG·∫_0^ye^{−A}.

**Step 9. Three kinds of zeros.** *Claim:* let M be a C^∞ submanifold of ℝ^{N+1} of dimension d. The set of c for which some (φ₀,c) ∈ Z ∩ M starts a good solution has measure zero. *Proof* by induction on d. For d = 0, M is countable. Let d ≥ 1. It is enough to treat a coordinate cube of M whose closure is compact and contained in a larger chart of M (countably many such cubes cover M), and, as in Step 0, one class 𝒮 with fixed ū (now with |X| ≤ R on [0,Y₀] and |c| ≤ R in place of the condition on the sign of c). Put a₀ = 4kū. Choose ζ = a₀/10, then β > 0 with dβ ≤ ζ/2, then an integer m with (m − d)β ≥ a₀, then r ≥ m+1 with dΛ(a₀)/r < a₀ − 4ζ, and q, ε, σ as in Step 4 with l = d in place of N in (5).
- *Zeros of G|_M with d(G|_M) ≠ 0.* Near them Z ∩ M is a submanifold of dimension d−1. Use the induction hypothesis.
- *Zeros where d(G|_M) = 0 but some derivative of G|_M of order ≤ m is not zero.* Take one of lowest order. Then some derivative g of G|_M of one order less has g = 0, dg ≠ 0 there. So the point lies in one of finitely many submanifolds {g = 0, dg ≠ 0} of dimension d−1. Use the induction hypothesis.
- *Zeros where all derivatives of G|_M of order ≤ m vanish ("flat zeros").* Steps 1 to 7 apply with the disc M in place of the disc of starting points, up to the maps ψ, which are now maps of (0,1)^d. Let ψ be one of them, α the coordinate map of M, g = G∘α∘ψ. E is constant along solutions, so g = E(X(y_n)), and E(X_n* + εh_n) has partial derivatives of orders 1, …, r bounded by C, independently of n. (E is a fixed C^∞ function whose derivatives are bounded on the states at late times.) Divide (0,1)^d into cubes of side s = e^{−βnq}, at most (s^{−1}+1)^d. If such a cube contains a point that ψ sends to a flat zero, then g and its derivatives of orders ≤ m vanish at that point, so |∂g| ≤ Cs^m on the cube. By (7), with f ≥ f_min > 0 on the closure of the coordinate cube and ∫_0^{y_n}e^{−A} ≤ C (|u| ≤ R+1 on [0,Y₀] as in Step 6, and u ≥ ū − σ − 2ε > 0 later), c varies on this cube by at most C(e^{−(a₀−ζ)nq} + s^m)·s. The total length is at most
C e^{ζqn}e^{(a₀−3ζ)qn}s^{−d}(e^{−(a₀−ζ)nq} + s^m)s ≤ C(e^{(dβ−ζ)nq} + e^{(a₀−2ζ−(m−d)β)nq}) → 0. ∎
With M = ℝ^{N+1} the claim is the first statement of Theorem G′. (G may vanish identically, for example for V = T = 0, f = exp((8k)^{1/2}φ₁). Then every point is a flat zero, ∂g = 0, and the third case applies at once with d = N+1. In the same way the submanifolds of the first case, on which G = 0, consist of flat zeros.) For bounded φ use a cutoff of V as in Corollary 2. ∎

(For the case T = 0, f = 1 this contains Corollaries 1 and 2 again. Theorem G itself keeps the explicit condition (4).)

## What is known (read in the original unless marked)

- **The principle.** Good approximation by simple objects beats the growth of complexity, and then critical values have measure zero. Yomdin, *Approximational complexity of functions* (1988): the Morse–Sard theorem for some classes of functions on infinite-dimensional spaces (seen only in the zbMATH review and as quoted in the next paper). Lerario, Rizzi and Tiberio, arXiv:2407.02296, Theorem D (= Theorem 28): if f : H → ℝ^m is approximated on a bounded set to order q^{−n} by polynomials of bounded degree in n variables, and q > β₀(d,m), then the critical values have measure zero. Their Theorem B shows that some threshold is needed. Theorem G has the same form: the rate a must beat NΛ/r. Theorem 4 of `two_scalars.md` plays the part of their Theorem B.
- **The nearest dynamical use.** Arnaud and Féjoz: if f*ω = αω with 0 < α < 1 and L is a closed C^∞ invariant submanifold with topological entropy of f|_L below |log α|, then L is isotropic. The proof uses Yomdin's theorem (arXiv:2110.05062, Proposition 4; also Proposition 6 in Arnaud, arXiv:2603.00758). Part (2) of that proposition is a C^r version, in which the entropy is corrected by a term of order 2/r times a growth rate, like NΛ/r in (4). There the rate of the two-form is compared with an entropy, as here for the one-form. Differences: their L is closed and invariant, and the conclusion is about L, not about a set of parameters.
- **One scalar, in the language of cosmology.** With t = −y, U = −V and u in the place of the Hubble rate, (1) and (2) are the equations of a flat universe with N scalars, and a good solution is a past without singularity that starts from scalars at rest. Foster, gr-qc/9806098, Theorem 1, and Giambò, Giannoni and Magli, arXiv:0802.0992, Theorem 3.7, have results for N = 1 under conditions on V (see `one_scalar_and_convergent.md`).
- **Branes.** Csáki, Erlich, Grojean and Hollowood, hep-th/0004133: tuning is needed for one scalar without singularities (Section 5); for one scalar, Theorem G is a sharper form of their argument (they obtain discrete values "generically"); the end of Section 6 says that an extra scalar could be used to restore self-tuning or even to produce nonsingular solutions, and that "a more detailed analysis is required". For smooth T, f and the class of V in Corollary 1, Theorem G′ answers this (if the proof is right): they do not, up to a set of tensions of measure zero.
- **A pair of the same kind.** Burguet, arXiv:1812.04308: a theorem on Lebesgue-almost every point of C^∞ maps, proved with reparametrizations, and in Appendix A a counterexample for C^r maps for every finite r. Theorem G and that Theorem 4 are a pair of this kind.
- **What was already within reach of classical tools.** If φ converges, Theorem A (center-stable manifold, isotropy, Sard) gives measure zero for C^∞ data, whether or not the limit is a degenerate critical point. So the content of Theorem G that goes beyond classical tools is about solutions for which φ does not converge. This never happens in the following case: there are δ, δ′ > 0 such that |∇V| < δ and V < 0 imply |det Hess V| > δ′ (and the third derivatives are bounded). Then the set {|∇V| < δ₁, V < 0}, for small δ₁, consists of small pieces with positive distances from each other, one around each critical point; a good solution enters it with p → 0 and stays in one piece, so φ converges. For bounded φ the condition says that the critical points of V with V < 0 are non-degenerate, which is the generic case. So Theorem G is new information only for V with degenerate critical points, or with |∇V| small far out.
- **It contains Sard's theorem.** If ∇V(φ₀) = 0 and V(φ₀) < 0, the constant solution is good for c = (−V(φ₀)/k)^{1/2}. So Corollary 2 contains the statement that the negative critical values of a C^∞ function on ℝ^N have measure zero, and by adding constants to V all critical values. The proof does not use Sard's theorem. This is a consistency check, not a new result: Condition (4) needs V ∈ C^{N+2}, more than Sard's C^N, and Whitney's functions lie below C^N.
- **Not read.** Yomdin and Comte, *Tame Geometry with Application in Smooth Analysis* (2004), Chapter 10 ("Some Applications and Related Topics"). Its Theorem 10.12 is, according to arXiv:2407.02296 (Theorem E), the scalar case of a global Sard theorem for series Σp_k(π_kx) of polynomials of bounded degree with |p_k| ≤ q^{−k}, and its Section 10.2.3 treats Kupka's function; so these parts are about functions on Hilbert spaces, not about flows. Also not read: Briskin and Yomdin, *Critical and near-critical values in polynomial control problems I*, Israel J. Math. (1992); Yomdin (1988). We had no access. The second is about endpoint maps of control systems and could contain a version for trajectories. "Not found" is not a proof of novelty.

## Why the counterexamples of Kupka type do not apply

Lerario, Rizzi and Tiberio (arXiv:2609.05991) disproved the sub-Riemannian Sard conjecture with C^∞ data; Wang and Zelenko (arXiv:2610.24080) gave an equiregular example. The construction is Kupka's: infinitely many independent choices, the n-th one worth 2^{−n}, so that the sums Σε_n2^{−n} fill an interval. In arXiv:2609.05991, Section 3.1, the n-th choice is a bump on an interval of length ℓ_n ~ n^{−2} with height κ_n ~ 2^{−n/3}n^{2/3}. The height is exponentially small and the width only polynomially small, so all derivatives tend to zero and the data are C^∞. Three things make this possible, and none is available here.
1. **The choices are free.** A horizontal curve may leave one branch and enter the other wherever they meet. The space of curves has infinite dimension. Here all solutions start on one disc of dimension N, and each is fixed by its starting point. A choice can be made at time y only by solutions that were already different at y = 0 by at least about e^{−Λy}.
2. **A choice costs no time.** There, infinitely many choices fit into a bounded interval. Here the change of c caused at time y is e^{−ay} times the change of the action after y. To fill an interval by choices up to time y one needs at least e^{ay} of them, and more if each is worth less.
3. **Smooth data limit the number of choices.** By Step 5 the large-scale choices number e^{o(y)}, because the good solution slows down. By Step 3 the choices made at small scales number at most e^{(NΛ/r + o(1))y}. For r > NΛ/a this is less than e^{ay}.
So a smaller and flatter bump, which is what makes the data C^∞ there, makes things worse here. The example of Kupka type that does exist in our problem is Theorem 4 of `two_scalars.md`: a ripple of wavelength e^{−5T} and amplitude e^{−5MT} gives about e^{5T} choices in a time 4T. It needs Hess V to grow with the order m of smoothness, as (4) requires.
In the language of the known principle: Yomdin's condition is fast approximation by functions of finitely many variables, and Kupka's function does not satisfy it (arXiv:2407.02296, Section 1.1). Here the weight e^{−ay} and the bound on histories give the fast approximation.

## Relation to the other results
- **With `two_scalars.md`**: for N = 2 and every finite m, C^m-bounded potentials with an interval in S exist (Theorem 4). With all derivatives bounded at once they do not exist (Corollary 1). In Theorem 4, a = 1, Λ = 1+μ, μ = 10(m+1), so the right side of (4) is about 20m: no contradiction, and the necessary growth of Hess V with m is explained up to a constant factor.
- **Theorem A and its Corollary** (T = 0, f = 1): Corollary 2 contains them and needs neither convergence nor analyticity nor totally disconnected critical points. For general T and f, Theorem G′ contains the C^∞ case.
- **Finite smoothness, N ≥ 3, φ bounded**: some smoothness is needed. By Whitney (1935) there is V ∈ C^{N−1}(ℝ^N) that is not constant on an arc of critical points; constant solutions then give an interval in S. Between C^{N−1} and (4) the question is open.
- **Not covered**: V whose derivatives grow at infinity along the solution (for example exponentials), unless φ is bounded.
