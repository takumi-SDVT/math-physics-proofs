# Theorem F: with two scalars, bounded φ gives measure zero, unbounded φ does not

**Status.** Paper proof, found and written by one AI session (Claude) and read line by line by a separate session of the same system. The reader found one false step in the proof of Theorem 4 (a condition in 4.7 needs M > 12); it is repaired here by assuming m ≥ 12. The exact equations of 4.3 were derived again by a different route and the exponents collected by a program (`checks/check_two_scalars.py`). No human has refereed it. Not in Lean. A literature search with AI systems did not find Theorems 1, 3 or 4; the lists of citing papers were not searched completely.

Setting: N = 2, T = 0, f = 1, equations (1)–(3) and "good" as in `one_scalar_and_convergent.md`, Section 0. "Identity C" is identity (I) of `convex_potentials.md`, Section 1. In Section 4, T_j and T are times, not the brane function.

## 0. Results

**Theorem 1.** Let V ∈ C²(ℝ²) with Hess V bounded and uniformly continuous. The set of c that have a good solution with

  liminf_{y→∞} λ_min(Hess V(φ(y))) > −4k²u_∞²

has measure zero.

**Theorem 2.** Let V ∈ C²(ℝ²). The set of c that have a good solution with φ(y) converging has measure zero.

**Theorem 3 (φ bounded).** Let V ∈ C²(ℝ²). The set of c that have a good solution with φ bounded has measure zero.

**Theorem 4 (counterexample).** For every k > 0 and every integer m there is V ∈ C^∞(ℝ²), with all partial derivatives of order ≤ m bounded, for which S contains a nonempty open interval.

With m = 3, Hess V is Lipschitz, hence uniformly continuous. Along the good solutions of Theorem 4 the liminf in Theorem 1 equals −4k²u_∞² (§4.9), so the strict inequality in Theorem 1 cannot be replaced by ≥.

No step below is heuristic, except the paragraph marked "Idea" in §4.

**Conventions.** δ denotes the difference (solution 2) − (solution 1). ω(y) = exp(−4k∫_0^y u_1). D = δu − 2p_1·δφ. Identity C is used in the form

(C) (ωD)' = ω·Br, Br = |δp|² + 2k(δu)² + 2[V(φ_2) − V(φ_1) − ∇V(φ_1)·δφ], D(0) = c_2 − c_1.

---

## 1. Preliminaries for the positive results

**1.1 Late times.** Let the solution be good, and let either Hess V be bounded or φ be bounded. Then p → 0, ∇V(φ) → 0 and V(φ) → −ku_∞².

*Proof.* ∫|p|² = (u_∞ − c)/2 < ∞. ∇V(φ(y)) is bounded: this is clear if φ is bounded. If |Hess V| ≤ M_0, then over a unit of time ∇V(φ) changes by at most M_0 sup|p|, so a very large value of |∇V(φ(y_0))| would change p by more than 2 sup|p| within a unit of time. Hence p' is bounded and p → 0. Now p' = 4kup + ∇V(φ) is uniformly continuous in y, so p → 0 implies p' → 0 (Barbalat), hence ∇V(φ) → 0. The last claim is (2). ∎

**1.2 Lemma (quadratic estimate ⇒ null set).** Let E ⊂ ℝ² be a set of starting points φ(0) of solutions with p(0) = 0 whose values c all have the same sign and satisfy |c| ≥ 1/N. Suppose that for some C, r_0 > 0

(1.1) |c − c'| ≤ C|φ_0 − φ_0'|² for all φ_0, φ_0' ∈ E with |φ_0 − φ_0'| ≤ r_0.

Then {c(φ_0) : φ_0 ∈ E} has measure zero.

*Proof.* By (2), V(φ_0) = −kc². If ∇V(φ_0) = 0, then −kc² is a critical value of the C² function V on ℝ². These values form a null set by Sard's theorem (C² is enough for functions ℝ² → ℝ), and so do the corresponding c, since |c| ≥ 1/N. Let ∇V(φ_*) ≠ 0. Near φ_* the function c(φ_0) = ±(−V(φ_0)/k)^{1/2} is C² with nonzero gradient, so (s,τ) with s = c and τ a linear function are bi-Lipschitz coordinates. By (1.1), |δs| ≤ C'(|δs|+|δτ|)², so in a small ball |δs| ≤ C''|δτ|² for points of E. Divide the τ-range into n equal intervals. The points of E over one interval have s in a set of diameter ≤ C'''/n², so c(E ∩ ball) has outer measure ≤ C'''/n → 0. Countably many balls cover {∇V ≠ 0}. ∎

The value c = 0 is one point and is ignored from now on. Since V(φ_0) = −kc², for c, c' of equal sign with |c|,|c'| ≥ 1/N we also have |δc| ≤ C|δφ_0| on bounded sets.

---

## 2. Proof of Theorem 1

Let |Hess V| ≤ M_0.

**2.1 Countable decomposition.** Fix a rational h_0 ≥ 0 and ū > 0 with h_0 < 4k²ū². Put a = 4kū, so h_0 < a²/4. Choose in this order:
- β ∈ (0,a/2) with β(a−β) > h_0, and ν > 0 with 3ν = β(a−β) − h_0;
- r > 0 with |Hess V(φ) − Hess V(φ')| ≤ ν whenever |φ−φ'| ≤ r (**uniform continuity is used here**);
- σ > 0 small, depending on all of these; in particular 2σ < βr, a − 4kσ > 2β and σ < ū/2.

For Y_0, N ∈ ℕ let 𝒮 = 𝒮(h_0,ū,Y_0,N) be the set of good solutions with

- λ_min(Hess V(φ(y))) ≥ −h_0, |p| ≤ σ, |∇V(φ)| ≤ σ, |u−ū| ≤ σ for y ≥ Y_0;
- |φ|,|p|,|u| ≤ N on [0,Y_0], and |c| ≥ 1/N.

For fixed h_0 the intervals (ū−σ(h_0,ū), ū+σ(h_0,ū)) cover {u > √h_0/(2k)}, and countably many of them suffice. Given a good solution as in Theorem 1 with c ≠ 0, choose a rational h_0 ≥ 0 with −liminf λ_min < h_0 < 4k²u_∞², then an interval of the countable family containing u_∞, then Y_0 and N. By 1.1 the solution lies in 𝒮. So countably many 𝒮 suffice, and by Lemma 1.2 it is enough to prove (1.1) for two solutions of the same 𝒮 with c of equal sign.

**2.2 The difference equation.** Take two different solutions of 𝒮. On [0,Y_0] they stay in a fixed ball, so |δ(y)| ≤ C|δ(0)| ≤ C|δφ_0| there. Choose r_0 so small that |δφ_0| ≤ r_0 gives |δφ(Y_0)| < r. Let y_1 ∈ (Y_0,∞] be the first time with |δφ| = r. On [Y_0,y_1), energy conservation gives

 k(u_1+u_2)δu = ½(p_1+p_2)·δp − (V(φ_2)−V(φ_1)), so |δu| ≤ C(|δφ|+|δp|),

 δp' = aδp + Hδφ + ρ, H = ∫_0^1 Hess V(φ_1+sδφ)ds ≥ −(h_0+ν), |ρ| ≤ Cσ(|δφ|+|δp|).

Here ρ = 4k(u_1−ū)δp + 4kδu p_2. (δφ,δp) never vanishes, because otherwise δu = 0 too and the solutions would coincide.

**2.3 No fast component.** Put X = |δφ|², G = δφ·δp, F = G − βX. Then X' = 2G and

 G' ≥ (1−Cσ)|δp|² + aG − (h_0+ν+Cσ)X.

If F ≥ 0 and X > 0, then |δp|² ≥ G²/X ≥ β²X, and with G = F+βX

 F' = G' − 2βG ≥ (a−2β)F + [β² + (a−2β)β − h_0 − ν − C'σ]X ≥ (a−2β)F + νX,

for σ small. If F ≥ 0 and X = 0, then F = 0 and F' ≥ (1−Cσ)|δp|² > 0. So if F(y') ≥ 0 for some y' ∈ [Y_0,y_1), then F > 0 and F' ≥ (a−2β)F on (y',y_1).
- If y_1 = ∞, then F → ∞, contradicting F ≤ |δφ||δp| ≤ 2σr.
- If y_1 < ∞, then at y_1 G ≥ βr², so |δp| ≥ βr > 2σ, contradicting |δp| ≤ 2σ.

Hence F < 0 on [Y_0,y_1). So X' ≤ 2βX and

(2.1) X(y) ≤ X(Y_0)e^{2β(y−Y_0)} on [Y_0,y_1).

**2.4 The estimate.** Let a⁻ = a − 4kσ > 2β. Then ω(y) ≤ Ce^{−a⁻(y−Y_0)} for y ≥ Y_0, so ∫_{Y_0}^{y_1} ωX ≤ CX(Y_0). Also, for σ small,

 (ωG)' = ω(G' − 4ku_1G) ≥ ω(½|δp|² − CX).

Integrate and use G ≤ βX at the upper end: ½∫_{Y_0}^{y_1}ω|δp|² ≤ C|δ(Y_0)|². Since |Br| ≤ C(|δφ|²+|δp|²) on [Y_0,y_1), we get ∫_{Y_0}^{y_1}ω|Br| ≤ C|δ(Y_0)|².

If y_1 < ∞, then for y ≥ y_1 we have |δφ| ≤ r+2σ(y−y_1), so |Br| ≤ C(1+(y−y_1)²) and ∫_{y_1}^∞ω|Br| ≤ Ce^{−a⁻(y_1−Y_0)}. By (2.1), r² ≤ X(Y_0)e^{2β(y_1−Y_0)}, so

 e^{−a⁻(y_1−Y_0)} ≤ (X(Y_0)/r²)^{a⁻/(2β)} ≤ X(Y_0)/r².

On [0,Y_0], |Br| ≤ C|δ(0)|² ≤ C|δφ_0|². Finally ωD → 0, because ω decays exponentially and D grows at most linearly. By (C),

 |c_2−c_1| ≤ ∫_0^∞ω|Br| ≤ C|δφ_0|².

This is (1.1), and Theorem 1 follows. ∎

---

## 3. Proof of Theorems 2 and 3

**3.1 Theorem 2.** Let φ(y) → q. By 1.1, ∇V(q) = 0. For each pair (q,ū) with ∇V(q) = 0, ū > 0, put a = 4kū, H_q = Hess V(q) and A = [[0,I],[H_q,a]] acting on (δφ,δp). Split ℝ⁴ = E⁰ ⊕ E^u into the spectral subspaces with Re ≤ 0 and Re > 0. Choose γ > 0 below the real parts on E^u, and inner products with

 ⟨Aw,w⟩ ≥ γ|w|² on E^u, ⟨Aw,w⟩ ≤ θ|w|² on E⁰, θ = min(a/8,γ/4).

Let ε > 0 be small. By continuity of Hess V at q there is r = r(q,ū) > 0 such that two solutions with |φ−q|,|p|,|u−ū| ≤ r on [Y_0,∞) satisfy δ' = Aδ+ρ, |ρ| ≤ ε|δ| there, with δ = (δφ,δp) (as in 2.2). The open r-balls around the points (q,ū) cover a subset of ℝ²×(0,∞), so countably many suffice, and every solution as in Theorem 2 eventually stays in one of them. As in 2.1 we may fix the ball, Y_0 and N, and it remains to prove (1.1).

Let n_u, n_0 be the norms of the two components of δ. Then n_u' ≥ γn_u − Cε(n_u+n_0) and n_0' ≤ θn_0 + Cε(n_u+n_0). If n_u ≥ n_0 at some time ≥ Y_0, this persists for ε small, and n_u grows exponentially. This is impossible, since both solutions stay in the ball. So n_u < n_0 for all y ≥ Y_0, n_0' ≤ (a/4)n_0, and |δ(y)|² ≤ Ce^{(a/2)(y−Y_0)}|δ(Y_0)|². Since ω ≤ Ce^{−(3a/4)(y−Y_0)} (r small) and |Br| ≤ C|δ|², (C) gives |c_2−c_1| ≤ C|δφ_0|², which is (1.1). ∎

**3.2 Lemma.** Let φ be bounded and not convergent, and let K be its ω-limit set. Then Hess V ≥ 0 at every point of K.

*Proof.* K is compact, connected and has more than one point. By 1.1, ∇V = 0 and V = V_∞ := −ku_∞² on K. The solution is not constant, so u(y) < u_∞ for all y: if u(y) = u_∞, then p ≡ 0 afterwards, and by uniqueness the solution is constant. For large y, u > 0, hence

(3.1) V(φ(y)) = ½|p|² − ku² > −ku_∞² = V_∞.

Suppose q ∈ K and Hess V(q) has a negative eigenvalue. Take orthonormal coordinates (x,z) centred at q with V_zz(q) < 0. Choose first s, then r small, such that on Q = [−r,r]×[−s,s] we have V_zz < 0 and V_z(x,−s) > 0 > V_z(x,s), and such that K ⊄ Q. Then {V_z = 0} ∩ Q is the graph of a continuous function g with |g| < s, and K∩Q lies in this graph.

By the boundary bumping theorem the component of K∩Q containing q meets ∂Q. It is a connected subset of the graph, and |g| < s, so it contains the graph over [0,r] or over [−r,0], say [0,r]. For x ∈ [0,r]: V(x,g(x)) = V_∞, V_z(x,g(x)) = 0 and V_zz(x,·) < 0. Hence V ≤ V_∞ on [0,r]×[−s,s]. By (3.1), φ(y) is not in this rectangle for large y. But (r/2,g(r/2)) ∈ K is an interior point of it, so φ(y) enters it at arbitrarily late times. Contradiction. ∎

**3.3 Theorem 3.** It suffices to treat solutions with |φ| ≤ N, N ∈ ℕ. Multiply V by a cutoff that is 1 on |φ| ≤ N+1. This changes nothing for these solutions, and now Hess V is bounded and uniformly continuous. If φ converges, use Theorem 2. If not, Lemma 3.2 gives liminf λ_min(Hess V(φ(y))) ≥ 0 > −4k²u_∞², and Theorem 1 applies. ∎

---

## 4. Proof of Theorem 4 (counterexample)

**Idea.** For any function W the potential V = ⅛|∇W|² − kW² has the solutions φ' = ½∇W, u = W. Take W = w_0(x) + λ(x)z². Transversally to the path z = 0 the "fast" exponent is λ = 1+μ and the "slow" one is λ = −μ (units 4ku_∞ = 1). If λ(x) slides slowly from 1+μ to −μ, the fast manifold becomes the slow manifold exactly. So all points of a strand stay good to first order. A tiny ripple of V then makes this strand cross the slow manifold about e^{5T} times. The crossings have evenly spaced values of the deviation of u, and they fill the range that is needed after amplification by about e^{4T} in the next cycle. The ripple has wavelength e^{−5T}. Its amplitude can be a high power of the wavelength, because the fast rate 1+μ is as large as we like. Since T → ∞, all derivatives up to order m stay bounded.

### 4.1 Definition of V

We may assume m ≥ 12 (a potential for a larger m serves a smaller one). Put

 κ = 4k, M = m+1 ≥ 13, μ = 10M.

σ: ℝ→[0,1] is smooth and nondecreasing, equal to 0 for s ≤ 0 and to 1 for s ≥ 1, with σ(1−s) = 1−σ(s); so ∫_0^1σ = ½. X_0 is a large number fixed at the end. For j ≥ 0:

 X_j = X_0+4j, T_j = X_j², η_j = X_j^{−4}, D_j = e^{−5T_j}, A_j = D_j^M,

 k(θ) = θ+2 sin θ, K_j(z) = A_j k(z/D_j).

(The function k(·) always has an argument; the constant k does not.) For x ≥ X_0−1:

 w_0(x) = 1/κ − 2/x, v(x) = ½w_0'(x) = x^{−2}.

For a function λ(x) put W_λ = w_0+λz² and

 𝒱[λ] = ⅛|∇W_λ|² − kW_λ² = ½(v+½λ'z²)² + ½λ²z² − k(w_0+λz²)².

Let X = X_j, ξ = x−X_j ∈ [0,4], and

 λ^s = −μσ(ξ−1), λ^f = (1+μ)(1−σ(ξ−3)).

For x in the j-th cycle [X_j,X_{j+1}] define

- 0 ≤ ξ ≤ 1 (plateau, λ^s = 0): V̂ = 𝒱[0] + q_j, q_j = ½v(x)e_j(x)σ'(ξ)K_j(z), e_j(x) = exp∫_{X_j}^xκw_0/v;
- 1 ≤ ξ ≤ 2: V̂ = 𝒱[λ^s];
- 2 ≤ ξ ≤ 3 (here λ^s = −μ, λ^f = 1+μ): V̂ = (1−σ(ξ−2))𝒱[−μ] + σ(ξ−2)𝒱[1+μ];
- 3 ≤ ξ ≤ 4: V̂ = 𝒱[λ^f].

These pieces fit together smoothly.

*Left part.* Let x_* = X_0−3 and c_* = 1/(2κ). Near x_* let V̂ = V̂(x) = −kc_*²+x−x_*. The solution of (1) with φ(0) = (x_*,0), p(0) = 0, u(0) = c_* has x' > 0 for y > 0 and z = 0. For small y > 0 write u = w_0(x) along it; then w_0' = 2x' > 0. If X_0 is large, w_0 is there less than 1/κ−2/(X_0−1). So w_0 extends to a smooth function on (x_*,∞) with w_0' > 0 that equals 1/κ−2/x for x ≥ X_0−1. Put V̂ = ⅛w_0'²−kw_0² on (x_*,X_0]. This agrees with the linear function near x_*, because of (2). For x < x_* extend V̂(x) smoothly, constant for x ≤ x_*−1.

Finally V(x,z) = ψ(z)V̂(x,z), where ψ is a smooth cutoff, ψ = 1 for |z| ≤ 1 and ψ = 0 for |z| ≥ 2.

**4.2 Derivatives.** Apart from the q_j, V̂ is a polynomial in z of degree 4 whose coefficients are functions of x with all derivatives bounded, uniformly in j. For |z| ≤ 2 and i ≤ m, |K_j^{(i)}(z)| ≤ CA_jD_j^{−m} = CD_j. Each x-derivative of ve_jσ' costs at most CX_j², and e_j ≤ e^{1.1T_j}. So all derivatives of q_j of order ≤ m are at most X_j^Ce^{1.1T_j}e^{−5T_j} → 0. Hence V ∈ C^∞ and all its derivatives of order ≤ m are bounded.

### 4.3 Exact equations relative to W_λ

Let W = W_λ with λ = λ(x), suppose V = 𝒱[λ]+q, let φ = (x,z), x' > 0, and put

 E = x' = p_x, P = p_z − λz, g = u − W, E_W = ½W_x = v+½λ_xz², F = E−E_W, Ψ = κWg+½κg²+2q−2λzP−P².

Then (2) reads E² = E_W²+Ψ, and (1) gives (d/dy written as ')

(4.1) z' = λz+P,
(4.2) P' = (κu−λ)P + κλzg + q_z − λ_xzF,
(4.3) g' = κWg+½κg²+2q+P²+F².

In particular P = g = 0 is invariant when q = 0.

**Strands.** Fix c and take a one-parameter family of solutions, parameter s, all with p(0) = 0 and u(0) = c. The one-form ϑ = du−2p·dφ satisfies d/dy ϑ(∂_s) = 4kuϑ(∂_s) (linearize (C)), and ϑ(∂_s) = 0 at y = 0. Also ϑ vanishes on the flow direction. So on each section x = const, with subscript s for ∂_s at fixed x,

(4.4) g_s = 2Pz_s.

Let R = P_s/z_s. On a section g and P are then functions of z with g_z = 2P, P_z = R, and (2) becomes the scalar equation ∂_xg = 2F(x,z,P,g). Differentiating it twice along the strand gives, with N = λz+P, Y = κλzg+q_z−λP, Z = E_Wλ_xz+Y,

(4.5) R' = (κu−2λ)R − R² + q_zz + e_R,

e_R = κλg − λ_xF + λ_x²z² − Z²/E² + 2RZN/E² − R²N²/E² + 4P(κλz−κuZ/(2E²)) + 2κuPRN/E² + 4P²(κ/2−κ²u²/(4E²)).

(4.1)–(4.3) and (4.5) are exact; `checks/check_two_scalars.py` checks them. The linear equation for (z_s,P_s) shows that z_s does not vanish as long as R stays finite, and then P_s = Rz_s.

**Error bounds.** From now on C denotes constants that depend only on k, m and σ, not on j, c or the solution. X = X_j, T = T_j, η = η_j and so on. Let the state be in the region

 𝓑: |z| ≤ 2η, |P| ≤ η, |g| ≤ η²,

and let |q| ≤ η², |q_z| ≤ η (true for q_j and for q̃ in §4.7). Then Ψ = O(η²), Ψ/v² = O(X^{−4}), so

(4.6) E = x^{−2}(1+O(X^{−4})), κu = 1+O(1/X), |F| ≤ CX²(|g|+|q|+|P|(|z|+|P|)).

So one unit of x takes time T(1+O(1/X)), and for bounded functions λ(x) time integrals are T∫λdx+O(X). In (4.2) and (4.3) this gives

(4.7) P' = (κu−λ)P + q_z + e_P, |e_P| ≤ CX²|z|(|g|+|q|) + CX²η²|P|,
(4.8) g' = (1+O(1/X))g + 2q + O(P²+X⁴q²).

With 𝔫 = |g|+|q|+|q_z|+|P| we have λ_x²z²−Z²/E² = λ_x²z²(1−E_W²/E²) − 2E_Wλ_xzY/E² − Y²/E² = O(X²𝔫). Together with η²X⁴ = X^{−4} this gives

(4.9) |e_R| ≤ CX²𝔫 + CX^{−4}(|R|+R²).

### 4.4 Induction hypothesis

(H_j): For the given c there is a compact parameter interval J_j such that all solutions with s ∈ J_j reach x = X_j. There s ↦ z is increasing from J_j onto [−η_j,η_j], z_s > 0, and

 |g| ≤ G_j := η_jA_j/(10D_j), |P| ≤ b_j := A_j/(20D_j), |R| ≤ r_j := A_j/(10D_j²).

(At X_j, λ = 0 for both references, so (P,g) refers to W = w_0.)

**(H_0) holds for all c in a neighbourhood I of c_*.** For x ≤ X_0, |z| ≤ 1, V depends only on x. For c near c_* there is a unique x_s(c) near x_* with V̂(x_s(c)) = −kc². Start at (x_s(c),z_0), z_0 ∈ [−η_0,η_0], with p = 0, u = c, and take s = z_0. Then z ≡ z_0, P ≡ 0, R ≡ 0, and at x = X_0 g is a smooth function g(c) independent of z_0, with g(c_*) = 0. So |g(c)| ≤ G_0 near c_*.

**Proposition.** If X_0 is large (depending only on k, m, σ), then (H_j) implies (H_{j+1}) with some J_{j+1} ⊂ J_j. The solutions with s ∈ J_{j+1} satisfy |z| ≤ 2η_j, |p_z| ≤ Cη_j, |u−w_0| ≤ Cη_j² on the whole cycle.

**The Proposition implies Theorem 4.** Let c ∈ I and s_* ∈ ∩J_j, which is not empty. This solution passes all cycles. By (4.6) x' ~ x^{−2}, so it exists for all y ≥ 0 and x → ∞. Moreover p_x = E → 0, p_z → 0 and u → 1/κ = 1/(4k) > 0. So p and u are bounded, the solution is good, and I ⊂ S. ∎

The rest of §4 proves the Proposition. Write A,D,… for A_j,D_j,… and a prime on A',D',η',T',G',b',r' for index j+1. "For X large" is understood everywhere.

### 4.5 Exit lemma

Let J = [s_l,s_r], let β(x) > 0 be C¹ and nonincreasing on [x_a,x_b], and let f(x,s) be C¹ as long as |f| ≤ β, with |f(x_a,·)| < β(x_a). Let J_x be the set of s with |f| ≤ β on [x_a,x]. Assume, as long as |f| ≤ β on [x_a,x]: (i) f_s > 0; (ii) if |f| = β at x, then d(|f|−β)/dx > 0 there. Assume that s_l and s_r leave before x_b, through f = −β and f = +β respectively. Then J_{x_b} is a compact interval, and f(x_b,·) maps it increasingly onto [−β(x_b),β(x_b)].

*Proof.* First note that by (ii) a point of J_x has |f| < β before x. Suppose s < ρ < s' with s,s' ∈ J_x, ρ ∉ J_x. Let x_1 < x be the infimum of the exit times of points of [s,s']. Then [s,s'] ⊂ J_{x_1}, and by compactness some ρ_* ∈ [s,s'] has |f(x_1,ρ_*)| = β(x_1). Since f(x_1,·) is strictly increasing on [s,s'] with values in [−β,β], ρ_* is s or s'. By (ii) it leaves right after x_1 < x, a contradiction. So J_x is an interval, and it is compact. By (ii) the sets of points leaving through +β and through −β are open in J. They are disjoint and nonempty, so J_{x_b} ≠ ∅. An end point s_2 of J_{x_b} is an interior point of J. If |f(·,s_2)| < β on all of [x_a,x_b], neighbours of s_2 would also survive; so |f| = β somewhere, and by (ii) only at x_b. By monotonicity the values at the two ends are −β and +β. ∎

(J_{x_b} is not a single point s_2: if, say, f(x_b,s_2) = +β, then f(·,s_2) > −β up to x_b, so points close to s_2 can leave only through +β. But s_l leaves through −β, and the two open sets of leaving points together with {s_2} cannot fill [s_l,s_2]. The case −β is the same.)

### 4.6 Plateau 0 ≤ ξ ≤ 1

Here λ = 0 and W = w_0. Let e = e_j, e_1 = e_j(X+1). Since κw_0/v = x²−2κx, e_1 = e^{T+O(X)} and e ≤ e^{1.1T}. Let a solution of the strand start at X with (z_0,P_0,g_0) and slope R_0. Then

(4.10) z = z_0+O(D²) on the plateau; at ξ = 1:
 g = e_1(g_0+K(z_0)+O(AD)), P = e_1(P_0+½K'(z_0)+O(A)), R = e_1(R_0+½K''(z_0)+O(A/D)).

*Proof.* As long as |P| ≤ 4e^{1.1T}A/D, |g| ≤ e^{1.1T}A/D and |R| ≤ 4e^{1.1T}A/D², we have |z−z_0| ≤ CX²e^{1.1T}D^{M−1} ≤ D². Dividing by e removes the linear growth:

 d(P/e)/dx = ½σ'K'(z)v/E + (κu/E−κw_0/v)P/e,
 d(g/e)/dx = σ'K(z)v/E + κw_0(1/E−1/v)g/e + (½κg²+P²+F²)/(Ee),
 d(R/e)/dx = ½σ'K''(z)v/E + (κu/E−κw_0/v)R/e + (−R²+e_R)/(Ee).

By (4.6), v/E−1, κu/E−κw_0/v and 1/E−1/v are bounded by X^C(|g|+|q|+P²) ≤ X^Ce^{2.2T}A/D. So all correction terms in the first two lines are at most X^Ce^{3.3T}(A/D)² = A·X^Ce^{3.3T}D^{M−2} ≤ AD. In the third line the largest is X^CR²/e ≤ X^Ce^{2.2T}(A/D²)² ≤ A/D; the terms of e_R (here λ = λ_x = 0) contain at least two of the factors q_z, P, and are smaller. Replacing z by z_0 costs O((A/D)D²) = O(AD) in K, O(A) in K', O(A/D) in K''. Since |k| ≤ 2η/D+2 on |z| ≤ 2η and |k'|,|k''| ≤ 3, the assumed bounds hold with room to spare, which closes the argument. ∎

**Choice of the crossing.** The zeros θ_n = 2πn−2π/3 of k' = 1+2cos θ have k''(θ_n) = √3 and k(θ_n) = θ_n−√3. Consider all n with |θ_n| ≤ η/D−10, let z_n = Dθ_n and a_n = g_0(z_n)+Ak(θ_n), where g_0(·) is the strand at X. By (4.4) and (H_j), |g_0(z_{n+1})−g_0(z_n)| ≤ 2b·2πD = 0.1·2πA. So a_{n+1}−a_n lies between 0.9·2πA and 1.1·2πA. Since |g_0| ≤ G = ηA/(10D), a_n is negative for the smallest n and positive for the largest. So there is n with |a_n| ≤ 4A. Fix it, and let J ⊂ J_j be the parameter interval with |z_0−z_n| ≤ 0.3D at X.

For |θ−θ_n| ≤ 0.3, 1.35 ≤ k'' ≤ 2, |k'| ≤ 0.6, and |k'| ≥ 0.4 at the ends. With (4.10) and (H_j) we get at ξ = 1, for s ∈ J:

(4.11) 0.5e_1A/D² ≤ R ≤ 2e_1A/D², |P| ≤ e_1A/D, |g| ≤ 6e_1A, |z| ≤ η+D²; and P ≤ −0.1e_1A/D, P ≥ 0.1e_1A/D at the left and right end of J.

### 4.7 The interval 1 ≤ ξ ≤ 3, reference λ^s

Let P, g, R refer to λ^s. Apply the Exit lemma with f = P and constant threshold

 P_* = e^{−0.45μT} = e^{−4.5MT}.

The exit lemma needs |P| < P_* at ξ = 1. By (4.11), |P| ≤ e_1A/D = e^{(6−5M)T+O(X)} there, and 6−5M < −4.5M because M > 12. "Survivor" means |P| ≤ P_* so far. Let t be the time since ξ = 1. For ξ ∈ [2,3] we have V = 𝒱[−μ]+q̃ with

 q̃ = σ(ξ−2)(𝒱[1+μ]−𝒱[−μ]) = σ(ξ−2)(1+2μ)z²(κ/x−kz²),

so |q̃| ≤ Cz²/X, |q̃_z| ≤ C|z|/X, |q̃_zz| ≤ C/X. For ξ ∈ [1,2], q = 0.

*Bound for z, g.* By (4.1), |z| ≤ 2η for survivors, and since ∫λ^s = −(μ/2)T+O(X) over [1,2], |z| ≤ e^{−0.44μT} for ξ ∈ [2,3]. By (4.8),

 |g| ≤ e^{2.1T}(6e_1A + CT(P_*²+e^{−0.88μT})) ≤ e^{3.3T}A,

because P_*² = e^{−9MT} and e^{−0.88μT} = e^{−8.8MT} are much smaller than A = e^{−5MT}. In particular the state stays in 𝓑. ((4.8) was used under the assumption that the state is in 𝓑; the bounds obtained are strictly inside, so this closes by continuity.)

*(ii) on [1,2].* At |P| = P_*, |P|' ≥ (1−C/X)P_* − CX²ηe^{3.3T}A > 0, since 5M−3.3 > 4.5M.

*Better bound for z.* On [1,2], |P|' ≥ ½|P|−ς with ς = CX²ηe^{3.3T}A. So |P(t')| ≤ e^{−(t−t')/2}P_*+2ς for t' < t, and ∫|P| ≤ 3P_*. Hence |z| ≤ e^{−0.49μT}+3P_* ≤ 4P_* at ξ = 2. On [2,3], |z|' ≤ −μ|z|+P_*, so |z| ≤ 4P_* there too.

*(ii) on [2,3].* At |P| = P_*, |P|' ≥ (1+μ−C/X)P_* − CP_*/X − CX²·4P_*(e^{3.3T}A+P_*²) > 0.

*The ends of J leave before ξ = 2.* Consider the right end. By (4.8), |g| ≤ 6e_1Ae^{t+CX}+e^{CX}TP_*|P| as long as P grows at a rate ≥ 1−C/X. So |e_P| ≤ X^{−1}|P| by (4.7) and (4.11), and P' ≥ (1−λ−C/X)P is consistent. At ξ = 2 this would give P ≥ 0.1e_1(A/D)e^{(1+μ/2)T−CX} ≥ e^{(1−5(M−1)+1+5M)T−CX} = e^{7T−CX} > P_*. So it leaves through +P_*. The left end leaves in the same way through −P_*.

*(i): R stays positive and bounded.* On [1,2] let Λ(t) = ∫(1−λ). By (4.7), (4.8) and (4.11), survivors satisfy |P|+|g| ≤ 𝔫̄(t) := 4e_1(A/D)e^{Λ(t)+CX}. Let δ_0 = 0.01 and

 B(t) = 4D^{−1/2}e_1(A/D)e^{Λ(t)−δ_0t}, 𝔟 = min(B,δ_0/2).

At t = 0, B = 4D^{1/2}e_1A/D² < R by (4.11). We claim R > 𝔟 on [1,2]. If R = B ≤ δ_0/2 at a first time, then by (4.5), (4.9)

 R' ≥ (1−2λ−C/X)B − (1+C/X)B² − CX²e^{CX+δ_0t}D^{1/2}B > (1−λ−δ_0)B = B',

because −λ ≥ 0 and D^{1/2} = e^{−2.5T}. If R = δ_0/2 ≤ B, then R' ≥ (1−C/X)δ_0/2−δ_0²/2−CX²(P_*+e^{3.3T}A) > 0. So the claim holds. At ξ = 2, B ≥ e^{(0.9−5(M−1)+2.5+1+5M−0.01)T−CX} > 1, so R ≥ δ_0/2 there. On [2,3], where λ = −μ and |q̃_zz| ≤ C/X, the bound R ≥ δ_0/2 persists for the same reason. For the upper bound, R' < 0 at R = 5μ, because (2+2μ)5μ < ½(5μ)². So 0 < R ≤ 5μ for survivors. Therefore z_s stays positive and P_s = Rz_s > 0, which is (i).

The Exit lemma gives a compact interval J¹ ⊂ J on which, at ξ = 3, P increases from −P_* to P_*.

*State at ξ = 3 in the reference λ^f.* Now let superscripts s,f denote the references −μ and 1+μ on [2,3]:

 P^f = P^s−(1+2μ)z, g^f = g^s−(1+2μ)z², R^f = R^s−(1+2μ).

Relative to 1+μ we have V = 𝒱[1+μ]−(1−σ(ξ−2))(1+2μ)z²(κ/x−kz²), so (4.7) gives P^f' = −(μ+O(1/X))P^f+O(|z|/X)+tiny, with |z| ≤ 4P_* and |P^f| ≤ CP_* at ξ = 2. So at ξ = 3

(4.12) |P^f| ≤ (C/X)P_*, |z| ≤ 4P_*, |g^f| ≤ e^{3.3T}A+CP_*² ≤ 2e^{3.3T}A.

Since z = (P^s−P^f)/(1+2μ), at the right end of J¹ z ≥ P_*/(2+4μ), and at the left end z ≤ −P_*/(2+4μ). Also R^s solves R' = (1+2μ)R−R²+O(1/X) with values in [δ_0/2,5μ] during a time ≥ T/2, so R^s = 1+2μ+O(1/X) at ξ = 3, and

(4.13) |R^f| ≤ C/X at ξ = 3.

### 4.8 The interval 3 ≤ ξ ≤ 4, reference λ = λ^f

Here q = 0, λ ≥ (1+μ)/2 on the first half, and ∫λ = ½(1+μ)T+O(X). Since μ ≥ 130, for every x in this interval

(4.14) ∫_{ξ=3}^{x}(1.1−λ)dt ≤ 0 and ∫_{ξ=3}^{x}(1.1−2λ)dt ≤ 0 (the integrands increase, so the integrals are largest at the two ends; the excess 0.1 absorbs all errors O(1/X) in the rates),

and over the whole interval ∫(1−λ) = −½(μ−1)T+O(X), ∫(1−2λ) = −μT+O(X).

Apply the Exit lemma on J¹ with f = z and β(x) = η'(5−ξ), which decreases from 2η' to η'. At ξ = 3, |z| ≤ 4P_* < β.

*Bounds for g and P.* From (4.7), (4.8), (4.12), (4.14), as long as |z| ≤ β: |P| ≤ CP_*+e^{5.6T}A, so P²-terms contribute less than A to g, and with t the time since ξ = 3

(4.15) |g| ≤ 3e^{3.3T+t+CX}A ≤ e^{4.5T}A.

Solving (4.7) by variation of constants,

(4.16) |P| ≤ CP_*exp(∫(1−λ)+CX) + CX²ηT·3e^{3.3T+t+CX}A,

since the source at time t' is amplified by at most e^{(t−t')+CX}. At ξ = 4 the first term is ≤ e^{(−4.5M−5M+1)T} ≤ A, so |P| ≤ e^{4.5T}A at ξ = 4. (The rough bound for |P| used above is consistent with this.)

*(ii).* At |z| = β: d(|z|−β)/dt ≥ λβ−|P|+η'E ≥ ½η'X^{−2}−CP_*−e^{5.6T}A > 0. The term η'E is needed because λ vanishes near ξ = 4.

*The ends of J¹ leave.* At the right end of J¹ put ϱ = |P|/z. By (4.12) ϱ ≤ C/X at ξ = 3, and by (4.1), (4.7), as long as ϱ ≤ 0.05,

 ϱ' ≤ (1−2λ+C/X+ϱ)ϱ+CX²e^{4.5T}A.

By (4.14), ϱ ≤ C/X on the whole interval. So z' ≥ (λ−C/X)z, and at ξ = 4 we would have z ≥ (P_*/(2+4μ))e^{½(1+μ)T−CX} ≥ e^{(5M−4.5M)T−CX} > 1. So this end leaves through +β, and the left end through −β.

*(i) and the slope.* By (4.5), (4.9), as long as |R| ≤ 0.02,

 |R|' ≤ (1−2λ+C/X+2|R|)|R|+CX²(|g|+|P|).

By (4.13) and (4.14), |R| ≤ C/X on the whole interval. So z_s > 0, which is (i). At ξ = 4 the initial value contributes at most e^{−μT+0.1T} = e^{(−10M+0.1)T}. The part of |g|+|P| coming from P_* contributes at most P_*exp(∫_3^x(1−λ)+∫_x^4(1−2λ)+0.1T) ≤ P_*exp(∫_3^4(1−λ)+0.1T) ≤ A for each x. The rest contributes at most e^{4.5T+1.1T}A. Together

(4.17) |R| ≤ e^{5.7T}A at ξ = 4.

**Conclusion.** The Exit lemma gives a compact interval J_{j+1} ⊂ J¹ on which, at x = X_{j+1}, z increases from −η' to η', with z_s > 0. It remains to compare with G', b', r'. Since T' = T+8X+16,

 A'/D' = e^{−5(M−1)T'} ≥ e^{5T−CX}A, A'/D'² = e^{−5(M−2)T'} ≥ e^{10T−CX}A.

By (4.15)–(4.17), for X large,

 |g| ≤ e^{4.5T}A ≤ X^{−5}A'/D' ≤ G', |P| ≤ e^{4.5T}A ≤ b', |R| ≤ e^{5.7T}A ≤ r'.

At X_{j+1} both λ^f and the next λ^s vanish, so the reference is the same. This is (H_{j+1}). The bounds for z, p_z, u during the cycle were shown on the way (𝓑, and P_* ≪ η). The proof of the Proposition, and of Theorem 4, is complete. ∎

### 4.9 Sharpness of Theorem 1

Here 4ku_∞ = 1, so 4k²u_∞² = ¼. (For the linearized equation the exponents across the path are λ and 1−λ. They meet at λ = ½, which is where V_zz = −¼.) Along these solutions V_xx and V_xz tend to 0, and V_zz = λ²−κw_0λ+λ_xv+o(1) → λ²−λ outside the blending zones, where V_zz → μ(1+μ). As λ runs through [−μ,1+μ], the minimum of λ²−λ is −¼, at λ = ½. So liminf λ_min(Hess V(φ(y))) = −¼ = −4k²u_∞².

### 4.10 Remarks

- Two histories do not have to be separated by a fixed distance. In cycle j they start at distance about e^{−5T_j} on the same strand, so uniform continuity on a fixed scale does not see them. A ripple of V of wavelength e^{−5T} and amplitude e^{−5MT} is enough.
- About e^{5T} histories are created per cycle, while exp∫4ku grows only by about e^{4T}. So there are enough.
- Slow passages do not hurt; the long time T is what makes the ripple smooth.
- For bounded φ this is impossible: a ridge with h < 0 that is met again and again would carry an arc of critical points at height V_∞, and V(φ(y)) > V_∞ keeps the path away from it (Lemma 3.2).

## 5. Relation to the other files
- `one_scalar_and_convergent.md`, for N = 2: Theorem 2 needs only V ∈ C² instead of C^∞, and Theorem 3 needs neither analyticity nor totally disconnected critical points. For N ≥ 3 they are not replaced.
- Why the two halves fit: in Theorem 4 V_zz must go down to −4k²u_∞² infinitely often. If φ is bounded, Lemma 3.2 forbids any negative direction of Hess V on the limit set.
- `smooth_potentials.md`: if all derivatives of V are bounded at once, S has measure zero for every N. In Theorem 4 the size of Hess V grows with m, like m²; that file shows that it must grow.
