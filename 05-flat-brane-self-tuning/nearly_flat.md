# Theorem H: with a smooth potential, a small curvature needs as much tuning as in the simplest model

**Status.** Paper proofs by Claude. Theorems H, H″ and H‴ were read line by line by an AI system of another developer (GPT, OpenAI): "correct after repairs", no counterexample, no further assumption and no change of the exponent. The repairs are made. The proposition on finite smoothness was read by Gemini (Google), which took the steps of Theorem H as given and checked the exponents also with a program: correct after small repairs, which are made. Theorem H± (slices of either sign, added later) was read by Gemini ("correct") and by a separate session of Claude ("correct after repairs" of two constants, which are made); both took the proof of Theorem H as given, and only Gemini commented on its last sentence (two sides, curved field space). **No human has refereed any of it. Not in Lean.**
**Credit.** The relation d(c + h²I/k) = (2I/k)d(h²) for regular solutions, which (7) contains, and the example for δ = 0 come from a literature search made in a separate session of Claude. That the condition (2) can be replaced by an identity off the constraint is an idea from the first reading of `smooth_potentials.md`.
**Novelty.** The same search found neither the statement (for U = c) nor a counterexample. The general brane function, H″, H‴ and the proposition were not searched for separately. The method is that of Yomdin and Gromov, as in `smooth_potentials.md`.

## Setting

k > 0 and V ∈ C^∞(ℝ^N) with all derivatives of order ≥ 2 bounded. U ∈ C^∞(ℝ^N×ℝ) with ∂_cU > 0; ∇U is the gradient in φ. (The usual case is U = T(φ) + c f(φ), f > 0.) The metric is a(y)²g₄ + dy², g₄ de Sitter with Hubble rate h ≥ 0 (flat for h = 0), a(0) = 1, u = −a′/(ka), and on y ≥ 0

(1) φ′ = p,  p′ = 4kup + ∇V(φ),  u′ = 2|p|² + h²/(ka²),
(2) ½|p|² − V(φ) + h²/(ka²) = ku²  (preserved by (1)),
(3) u(0) = U(φ(0),c),  p(0) = ½∇U(φ(0),c).

A solution is **regular** if a → 0 along it and u·a stays bounded. (For h > 0 a smooth horizon has kua = −a′ → h. For h = 0 a solution with u bounded and lim u > 0 is regular.) For R ≥ 1 and h₀ > 0 let S(h₀,R) be the set of c ∈ [−R,R] that have a regular solution with 0 ≤ h ≤ h₀, |φ(0)| ≤ R and u(0) ≥ 1/R.

**Theorem H.** For every R ≥ 1 and δ > 0 there is C = C(V,U,N,k,R,δ) such that |S(h₀,R)| ≤ C·h₀^{2−δ} for 0 < h₀ ≤ 1. (|·| is Lebesgue outer measure.)

**Theorem H″** (no reflection symmetry) and **Theorem H‴** (curved field space) are stated and proved at the end.

The solution runs up to its endpoint, which may lie at finite y (a horizon). |P|, |g| and lengths in field space are Euclidean; for the state Z, for cubes and in Step 8 we use the maximum norm.

Since |S| ≤ 2R, it is enough to treat h₀ ≤ h_*, with h_* > 0 depending on the same data. "Small h₀" means this. C denotes constants that depend only on V, U, N, k, R and on the parameters fixed in Step 6, never on h₀, on the solution or on n. M₀ = sup|Hess V|, Hess V ≤ M₊ with M₊ ≥ 0, and C_V is such that |∇V| ≤ C_V(1+|φ|), |V| ≤ C_V(1+|φ|)².

**Idea.** One does not have to follow the solution to the horizon. Stop where a² = h₀. There a⁴ = h₀² is already as small as the bound we want, while the curvature term h²/(ka²) ≤ h₀/k is still small, so up to there the solution is close to a flat one. The time needed is of order log(1/h₀). The solutions are counted by the method of Yomdin and Gromov. The constraint (2) is one equation E = 0 for the parameters; we do not solve it, but replace it by |E| ≤ 3h₀² on a set that is cut out by polynomials.

## Proof

**Step 1. New time and an identity.** u is nondecreasing, so u ≥ 1/R. Use s = ∫₀^y u as time. Then a = e^{−ks}, and as a → 0 a regular solution exists for all s ≥ 0, also if its endpoint is at finite y. Put P = p/u, ℓ = log u, μ = h², β = (μ/k)e^{2ks−2ℓ} (= h²/(ka²u²)), g = e^{−2ℓ}∇V(φ). Then

(4) φ_s = P,  P_s = (4k − 2|P|² − β)P + g,  ℓ_s = 2|P|² + β,
(5) ½|P|² − e^{−2ℓ}V(φ) + β = k,
(6) (uP)_s = 4kuP + ug,  g_s = −2ℓ_s g + e^{−2ℓ}Hess V(φ)P.

*Identity off the constraint.* Now let μ be any real number, β = (μ/k)e^{2ks−2ℓ}, and consider solutions of (4) that need not satisfy (5). Put b = (μ/k)e^{2ks}, u = e^ℓ, p = uP and
E = ½|p|² − V(φ) − ku² + b.
Then E_s = 0, and (5) means E = 0. Let I(s) = ∫₀^s e^{−2ks′−ℓ(s′)}ds′ and J(s) = ∫₀^s e^{−4ks′−ℓ(s′)}ds′. For a C¹ family of solutions of (4) that start at s = 0 with u = U(φ₀,c), p = ½∇U(φ₀,c), with φ₀, c and μ varying, and for fixed s,
(7) ∂_cU(φ₀,c)dc = (1/k)(I dμ − μ dI) + e^{−4ks}u(dℓ − 2P·dφ) − 2J dE.
*Proof.* In terms of p and u, (4) is φ_s = p/u, p_s = 4kp + ∇V/u, u_s = (2|p|² + b)/u, and b_s = 2kb. So E_s = 4k|p|² − 2k(2|p|² + b) + 2kb = 0. Put ϑ = du − 2p·dφ = u(dℓ − 2P·dφ). Then
ϑ_s = d((2|p|² + b)/u) − 2(4kp + ∇V/u)·dφ − 2p·d(p/u) = (2p·dp − 2∇V·dφ + db)/u − b du/u² − 8kp·dφ.
With dE = p·dp − ∇V·dφ − 2ku du + db this is ϑ_s = 4kϑ + 2dE/u − (db + b dℓ)/u. Since e^{−4ks}(db + b dℓ)/u = (1/k)e^{−2ks−ℓ}(dμ + μ dℓ), and dI = −∫e^{−2ks′−ℓ}dℓ ds′,
e^{−4ks}ϑ(s) − ϑ(0) = 2J dE − (1/k)(I dμ − μ dI).
At s = 0, ϑ = ∇U·dφ₀ + ∂_cU dc − ∇U·dφ₀ = ∂_cU dc. ∎ (Checked by finite differences: `checks/check_H_offconstraint.py`.)

*The final time.* S = (1/2k)log(1/h₀), so e^{−4kS} = h₀², e^{2kS} = 1/h₀. For 0 ≤ s ≤ S, 0 ≤ μ ≤ h₀² and u ≥ 1/R:
(8) 0 ≤ β ≤ R²h₀/k,  ∫₀^S β ds ≤ R²h₀/(2k²).

From here to Step 5 we consider one solution of (1)–(3), with (2) and μ ≥ 0, with |c| ≤ R, |φ(0)| ≤ R, u(0) ≥ 1/R, 0 ≤ h ≤ h₀, for 0 ≤ s ≤ S. Note e^{−ℓ} ≤ R, and u(0), |P(0)| ≤ C.

**Step 2. Quiet intervals.** *For every τ > 0 there are η_τ > 0 and C_τ such that: if J ⊂ [0,S] is an interval of length τ, η ≤ η_τ, ∫_J|P|² ≤ η and ∫_Jβ ≤ η, then |P| + |g| ≤ C_τ√η on J.*
*Proof.* We may take J closed. Let G = max_J|g|. On J, ∫ℓ_s ≤ 3η and ∫|P| ≤ (τη)^{1/2}. By (6), |g(s) − g(s′)| ≤ 6ηG + R²M₀(τη)^{1/2} on J. There are s₁ in the first and s₂ in the last third of J with |P(s_i)|² ≤ 3η/τ. Put w = u/u(s₁), so |w − 1| ≤ Cη. By (6), ∫_{s₁}^{s₂}wg = [wP]_{s₁}^{s₂} − 4k∫_{s₁}^{s₂}wP = O(√η). The left side is (s₂ − s₁)g(s₁) + O(ηG + √η), and s₂ − s₁ ≥ τ/3. So |g(s₁)| ≤ C(ηG + √η), hence G ≤ C(ηG + √η), and G ≤ C√η for small η. Now (wP)_s = 4kwP + wg is linear, |P(s₁)| ≤ C√η, so |P| ≤ C√η on J. ∎

**Step 3. |P| and |g| are bounded.** *There are constants G₁, C₁ with |g| ≤ 2G₁ and |P| ≤ C₁ on [0,S], for small h₀. (Regularity is not used.)*
*Proof.* Let M′ = R²M₀; if M₀ = 0, take any M′ > 0. By (6) and ℓ_s ≥ 2|P|², where g ≠ 0,
(9) |g|_s ≤ −4|P|²|g| + M′|P|.
Maximizing over |P|, (|g|²)_s ≤ M′²/8. Fix G₁ ≥ R²C_V(1+R) ≥ |g(0)|, G₁ ≥ M′, so large that η := (M′/4G₁)² ≤ η₁ and C₁^{(2)}√η < G₁, where η₁, C₁^{(2)} are the constants of Step 2 for τ = 1. Let h₀ be so small that ∫₀^Sβ ≤ η. Suppose |g| > 2G₁ somewhere. Let s₂ be the first time with |g| = 2G₁ and s₁ < s₂ the last time before it with |g| = G₁. Then 3G₁² ≤ (s₂ − s₁)M′²/8, so s₂ − s₁ ≥ 1. On J = [s₂ − 1,s₂] we have G₁ ≤ |g| ≤ 2G₁. Divide (9) by |g| and integrate: 0 ≤ log(|g(s₂)|/|g(s₂−1)|) ≤ −4D_J + (M′/G₁)D_J^{1/2}, D_J = ∫_J|P|². So D_J ≤ η. By Step 2, |g| < G₁ on J. Contradiction. So |g| ≤ 2G₁. Then |P|_s ≤ (4k − 2|P|²)|P| + 2G₁ and |P(0)| ≤ C give |P| ≤ C₁. ∎

**Step 4. Regular solutions: u is not much larger than |φ|.** *For a regular solution, u ≤ C(1+|φ|) on [0,S], for small h₀.*
*Proof.* Let B = max(1,k^{−1/2}), X = (B+|φ|)²e^{−2ℓ}, and 0 < κ < k^{3/2}/C_V. *Trap:* suppose that at some s₁ ≥ 0
|P|² ≥ k, X ≤ κ, β ≤ k.
We claim |P|² ≥ k for all s ≥ s₁. As long as |P|² ≥ k: X_s ≤ X(2|P|/B − 4|P|²) ≤ 0 almost everywhere (|φ| is Lipschitz with |φ|_s ≤ |P|), because |P| ≥ √k ≥ 1/B; β_s = 2β(k − 2|P|² − β) ≤ 0; and |g| ≤ C_V(1+|φ|)e^{−2ℓ} ≤ C_VX ≤ C_Vκ. If |P|² = k at such a time, then (|P|²)_s = 2|P|²(4k − 2|P|² − β) + 2P·g ≥ 2k² − 2√k·C_Vκ > 0. So |P|² cannot fall below k. This proves the claim. Then ℓ_s ≥ 2k for s ≥ s₁, and ua = e^{ℓ−ks} → ∞. So the solution is not regular.
Hence for a regular solution and s ∈ [0,S], h₀ so small that β ≤ k/4 there: either X > κ, that is u < κ^{−1/2}(B+|φ|), or |P|² < k, and then by (5) −e^{−2ℓ}V = k − ½|P|² − β ≥ k/4, so u² ≤ (4/k)C_V(1+|φ|)². ∎

**Step 5. The total motion is small.** *For a regular solution, D := ∫₀^S|P|²ds ≤ C log(2+S) and u ≤ C(1+S) on [0,S].*
*Proof.* By Step 3, |φ| ≤ R + C₁S on [0,S]. So u ≤ C(1+S) by Step 4, and 2D ≤ ℓ(S) − ℓ(0) ≤ log(CR(1+S)). ∎

**Step 6. Choice of parameters.** State Z = (φ,P,ℓ,ν) ∈ ℝ^D, D = 2N+2, with ν = μ/h₀² ∈ [0,1], ν_s = 0, β = (νh₀²/k)e^{2ks−2ℓ}. Let l = N+2 and
Λ_* = ½(4k + (16k² + 4R²M₊)^{1/2}).
Note Λ_* ≥ 4k. Put ζ = kδ/2 (we may assume δ ≤ 1). Choose in this order: r ≥ 2 with lΛ_*/r < ζ; q ≥ 1; ε; m₀; η; and last h₀ small. C_r is the constant of the Lemma in Step 8.
Let s_j = jq, n = ⌊S/q⌋. Let Φ_j be the solution map of (4) from s_{j−1} to s_j. Call the step j of a solution *fast* if ∫_{s_{j−1}}^{s_j}|P|² > η, otherwise *slow*. By Step 5 a regular solution has at most m_f ≤ C log(2+S) fast steps. In slow steps |P| + |g| ≤ C_q√η by Step 2.

*All steps.* Let Z*(s) be a regular solution as above and |Z − Z*(s_{j−1})| ≤ 2ε (maximum norm). On the set where |P| ≤ C₁+1, |g| ≤ 2G₁+1, ℓ ≥ −log R − 1, |ν| ≤ 2, 0 ≤ s ≤ S, the right side of (4) has partial derivatives in Z of orders 1, …, r bounded by a constant. (Those of g are e^{−2ℓ} times derivatives of V of order ≥ 2, or multiples of g; β is small.) If |Z − Z*(s)| ≤ ρ ≤ 1, then g(Z) = e^{−2(ℓ−ℓ*)}g* + e^{−2ℓ}(∇V(φ) − ∇V(φ*)) differs from g* by at most Cρ. So there is ρ₀ > 0, the same for all Z* and s, such that the ball of radius ρ₀ about Z*(s) lies in this set. By Gronwall's inequality a solution of (4) that starts within 2ε of Z*(s_{j−1}) stays within 2εe^{Cq} of Z* during the step, as long as this is ≤ ρ₀. So for ε small, depending on q, it stays in the set, |ℓ − ℓ*| ≤ 1, and the partial derivatives of Φ_j of orders 1, …, r are at most K′ = K′(q,r) there. The same bound K′ holds for the solution maps of (4) from s_{j−1} to any time s ∈ [s_{j−1},s_j]. (5) is not used here.
*Slow steps.* If also η and h₀ are small, depending on q and ε, the linearization of (4) along the solution from Z is δφ_s = δP, δP_s = 4kδP + Hδφ, δℓ_s = 0, δν_s = 0 up to an error O(C_q(ε + √η + h₀)), where H = e^{−2ℓ*}Hess V(φ*) at the time s_{j−1}. Here H ≤ R²M₊ and |H| ≤ R²M₀. As in the flat case the blocks [[0,1],[λ,4k]] with −R²M₀ ≤ λ ≤ R²M₊ give ‖DΦ_j(Z)‖ ≤ K_q := C₀(1+q)e^{Λ_*q}, with C₀ independent of q. *Proof.* For a block A put B = A − 2k·Id. Then B² = w²·Id with w² = 4k² + λ, so e^{tA} = e^{2kt}[cosh(wt)·Id + w^{−1}sinh(wt)·B], and |w^{−1}sinh(wt)| ≤ te^{t·Re w}, also for imaginary w and for w = 0. B is bounded and 2k + Re w ≤ Λ_*. So the frozen flow is bounded by M(1+t)e^{Λ_*t}, with M independent of q. With an error ρ in the matrix, Gronwall's inequality gives M(1+q)e^{Λ_*q}·exp(M(1+q)qρ). Put C₀ = 2M first, choose q, and then make ε, η, h₀ so small that the last factor is ≤ 2. ∎
Fix q so large that
(10) C_rK_q^{l/r} ≤ e^{ζq}.
Fix ε ≤ ¼ so small that the statements above hold (for slow steps with η, h₀ to be chosen) and ε^{i−1} times the partial derivatives of Φ_j of order i, 2 ≤ i ≤ r, are ≤ K_q. Fix m₀ with 5^{(2N+1)/m₀} ≤ e^{ζq/2}. Fix η so small that in m₀ successive slow steps φ and ℓ change by at most ε/8, and that |P| ≤ ε/16 in slow steps.

**Step 7. Histories.** *The regular solutions of the theorem are covered by at most Ce^{ζS} sets such that any two members of one set satisfy |Z(s_j) − Z̃(s_j)| < ε/2 for 0 ≤ j ≤ n and have the same fast steps.*
*Proof.* Record: the cube of side ε/8 of ν; the set of fast steps; and the cube of side ε/8 of (φ,P,ℓ) at s_j for j = 0, for all multiples j of m₀, and at both ends of each fast step. There are at most 1 + n/m₀ + 2m_f recorded times, and at most (n+1)^{m_f} sets of fast steps. The first cube is one of C. Between two successive recorded times there is either one fast step, where Z moves by at most C (Step 3), so the next cube is one of C; or at most m₀ slow steps, and it is one of 5^{2N+1}. The number of records is at most C·(n+1)^{m_f}·C^{m_f}·5^{(2N+1)(n/m₀+1+2m_f)} ≤ C·e^{ζqn/2}·e^{C log²(2+S)} ≤ Ce^{ζS}. If the records agree, then at every s_j the difference is at most ε/8 (cube) + 2·ε/8 (motion since the last recorded time). ∎

**Step 8. The tool.** For a C^r map f on (0,1)^l let |f|_r be the largest supremum of the partial derivatives of orders 1, …, r of the components.
*Lemma.* Let τ : (0,1)^l → ℝ^D be C^r with |τ|_r ≤ 1, and T_j : (−2,2)^D → ℝ^D, 1 ≤ j ≤ n, be C^r with |T_j|_r ≤ K_j, K_j ≥ 1. Put T^j = T_j∘…∘T_1. There are at most C_r∏_{j≤n}(C_rK_j^{l/r}) maps ψ : (0,1)^l → (0,1)^l of class C^r with
(a) f_j = T^j∘τ∘ψ is defined with values in (−2,2)^D for 0 ≤ j ≤ n, and |f_n|_r ≤ 1;
(b) the images of the ψ cover {t : T^j∘τ(t) is defined and lies in (−1,1)^D for 0 ≤ j ≤ n};
(c) the first partial derivatives of every f_j, 0 ≤ j ≤ n, are at most 1 in absolute value.
C_r depends only on r, l, D.
The proof uses the following theorem. *Theorem (Yomdin, Gromov; in this form Theorem 1 of Binyamini and Novikov, arXiv:2009.02082).* Let X ⊂ [0,1]^n be a semialgebraic set of dimension l, given by polynomial equations and strict inequalities with sum of degrees β. (It need not be closed.) There are at most C(n,l,r,β) maps (0,1)^l → X of class C^r whose images cover X and whose partial derivatives of orders ≤ r are at most r!.
*Proof of the Lemma.* Write E_n for the set in (b), and use induction on n. For an integer m the cube (0,1)^l is covered by (2m−1)^l open cubes of side 1/m contained in it. If |f|_r ≤ M, then on such a cube any two values of f differ by less than lM/m.
n = 0: take m = l, and keep the cubes that meet E_0. There τ has values in (−2,2)^D. (c) is clear.
From n to n+1: let ψ belong to n, f = f_n, H = T_{n+1}∘f. By the chain rule |H|_r ≤ c_1K, K = K_{n+1}. (Constants c_i depend on r, l, D only.) Let κ > 0 and m = ⌈(c_1K/κ)^{1/r}⌉, and let a be the affine map onto one of the (2m−1)^l cubes of side 1/m. The partial derivatives of order r of H∘a are at most κ. Let P be the Taylor polynomial of H∘a of degree r−1 at the centre and R = H∘a − P. All partial derivatives of R of orders 0, …, r are at most c_2κ; for order r this is so because those of P vanish. Fix κ with c_2κ ≤ ¼. The set X = {(t,P(t)) : t ∈ (0,1)^l, |P(t)| < 3/2} (if it is empty, there is nothing to cover for this a) is semialgebraic of dimension l, of a complexity bounded in terms of r, l, D. Rescale the second factor to (0,1)^D and apply the theorem. We get at most c_3 maps χ of class C^r into (0,1)^l (into the open cube, because X lies over it) with |χ|_r ≤ r!, |P∘χ|_r ≤ 3r!, whose images cover {|P| < 3/2}. Then |H∘a∘χ|_r ≤ |P∘χ|_r + |R∘χ|_r ≤ c_4. Let m′ ≥ max(2lc_4, l·r!) be an integer and b the affine map onto one of the (2m′−1)^l cubes of side 1/m′. For ψ′ = ψ∘a∘χ∘b we have f_{n+1} = H∘a∘χ∘b, |f_{n+1}|_r ≤ 1, and any two values of f_{n+1} differ by less than ½. Keep ψ′ only if its image meets E_{n+1}. Then f_{n+1} has values in (−3/2,3/2)^D. For j ≤ n the values are among those of the old f_j. This is (a).
(c): for j = n+1 this is in (a). For j ≤ n the new f_j is the old f_j composed with a∘χ∘b, whose first partial derivatives are at most (1/m)·r!·(1/m′) ≤ 1/l.
(b): a point of E_{n+1} is ψ(a(t)) for some a and t, and |H(a(t))| < 1, so |P(t)| < 5/4. So t is in the image of some χ, and then of some χ∘b.
The number of maps grows by a factor of at most (2m)^lc_3(2m′)^l ≤ C_rK^{l/r}. ∎

**Step 9. Conclusion.** The starting points are given by t = (φ₀,c,ν) ∈ ℝ^{N+2}, with Z(0) = (φ₀, ∇U/(2U), log U, ν) at (φ₀,c). The set |φ₀| ≤ R, |c| ≤ R, 0 ≤ ν ≤ 1, U ≥ 1/R is compact and does not depend on h₀. So it is covered by L₀ open cubes Q_i = α_i((0,1)^l), α_i affine, L₀ independent of h₀, on which |φ₀|, |c| ≤ R+1, |ν| ≤ 2, U ≥ 1/(2R) and |ε^{−1}Z(0)∘α_i|_r ≤ 1.
Fix a set of Step 7 with a member Z*, and a cube Q_i. Put
T_j(v) = ε^{−1}[Φ_j(Z*(s_{j−1}) + εv) − Z*(s_j)],  τ(t) = ε^{−1}[Z(0)∘α_i(t) − Z*(0)].
By Step 6, |T_j|_r ≤ K_q for slow and ≤ K′ for fast steps. The starting points in Q_i of members of the set lie in the set (b). So they are covered by the images of at most
C_r(C_rK_q^{l/r})^n(C_rK′^{l/r})^{m_f} ≤ Ce^{ζS}(2+S)^C
maps γ = α_i∘ψ. Take one of them.

*(i) Bounds on γ.* All solutions of (4) that start in the image of γ, regular or not, with (5) or not, are within 2ε of Z*(s_j) at every s_j, j ≤ n. By Step 6 they stay within distance 1 of Z* on [0,s_n]. So there ℓ ≥ −log R − 1, hence I, J ≤ C, and |P| ≤ C, u ≤ C(1+S), |φ| ≤ C(1+S). Regard Z(s) as a function on (0,1)^l through γ. By (a) the partial derivatives of Z(s_n) of orders 1, …, r are at most ε. By (c) the first partial derivatives of Z(s_j), 0 ≤ j ≤ n, are at most ε, and so by Step 6 those of Z(s) are at most C for all s ∈ [0,s_n]. Therefore the first partial derivatives of I(s_n) and J(s_n) are at most C. Those of φ₀, ν, ℓ(0) are at most ε, and since U(φ₀,c) = e^{ℓ(0)} and ∂_cU is bounded below on Q_i, those of c are at most C.

*(ii) The constraint.* Let G : (0,1)^l → ℝ be the value of E at time s_n, which is also the value at time 0:
G = e^{2ℓ}(½|P|² − k) − V(φ) + (νh₀²/k)e^{2ks_n}, taken at Z(s_n).
As e^{2ℓ} ≤ C(1+S)², |∇V(φ)| ≤ C(1+S), the higher derivatives of V are bounded and h₀²e^{2ks_n} ≤ h₀, (i) gives that the partial derivatives of G of orders 1, …, r are at most C(1+S)². The points of γ that belong to regular solutions of the theorem lie in {G = 0}.
For an integer m cover (0,1)^l by (2m−1)^l open cubes of side 1/m contained in it, and let a be the affine map of (0,1)^l onto one of them. Let g̃ be the Taylor polynomial of G∘a of degree r−1 at the centre. Then |G∘a − g̃| ≤ C(1+S)²m^{−r} ≤ h₀² if m = ⌈(C(1+S)²h₀^{−2})^{1/r}⌉. Put
Y = {t ∈ (0,1)^l : |g̃(t)| < 2h₀²}.
Then {G∘a = 0} ⊂ Y, and |G∘a| ≤ 3h₀² on Y. Y is open and semialgebraic, given by polynomial inequalities whose number and degrees depend only on l and r. By the theorem quoted in Step 8, with r = 1 there, Y is covered by the images of at most C(l,r) C¹ maps χ : (0,1)^l → Y with first partial derivatives at most 1. (If Y is empty, nothing is needed.)
The number of cubes is (2m−1)^l ≤ C(1+S)^{2l/r}h₀^{−2l/r}, and h₀^{−2l/r} = e^{4klS/r} ≤ e^{ζS}, because Λ_* ≥ 4k and lΛ_*/r < ζ.

*(iii) c on one piece.* Take two points of the image of γ∘a∘χ (for the same a and χ) and join their preimages by a segment in (0,1)^l. χ maps it to a path of bounded length in Y. So along the image path |E| ≤ 3h₀², and by (i) the variations of φ₀, c, ν, φ(s_n), ℓ(s_n), I and J are at most C. The same holds for w = 1/∂_cU(φ₀,c). For P(s_n) and u(s_n) we use only |P| ≤ C and u ≤ C(1+S). By (7) at s = s_n, the change of c is the integral along the path of
(w/k)(I dμ − μ dI) + w e^{−4ks_n}u(dℓ − 2P·dφ) − 2wJ dE.
As μ = νh₀² and |μ| ≤ 2h₀², the first term gives at most Ch₀². As e^{−4ks_n} ≤ e^{4kq}h₀², the second gives at most Ch₀²(1+S). In the third we integrate by parts: ∫wJ dE = [wJE] − ∫E d(wJ), at most Ch₀². So c varies by at most Ch₀²(1+S) on the image of γ∘a∘χ.

*(iv) Count.* Altogether
|S(h₀,R)| ≤ Ce^{ζS}·L₀·Ce^{ζS}(2+S)^C·C(1+S)^{2l/r}e^{ζS}·Ch₀²(1+S) ≤ Ch₀²e^{4ζS} = Ch₀^{2−4ζ/(2k)} = Ch₀^{2−δ}. ∎

## Theorem H″: no reflection symmetry

Let the two sides of the brane have their own potentials V₊, V₋ as above, and let y grow away from the brane on each side. The two sides have the same k, h, a(0) = 1 and φ(0) = φ₀, each satisfies (1) and (2) with its own potential, and (3) is replaced by the two junction conditions
(3″) u₊(0) + u₋(0) = 2U(φ₀,c),  p₊(0) + p₋(0) = ∇U(φ₀,c).
(With V₊ = V₋ and equal sides this is (3).) Let S″(h₀,R) be the set of c ∈ [−R,R] for which there are 0 ≤ h ≤ h₀, |φ₀| ≤ R and solutions that are regular on both sides, with u_±(0) ≥ 1/R.

**Theorem H″.** For every R ≥ 1 and δ > 0 there is C, independent of h₀, with |S″(h₀,R)| ≤ C·h₀^{2−δ} for 0 < h₀ ≤ 1.

*Proof.* We list what changes. The initial values are bounded: u_±(0) ≤ 2U − 1/R ≤ C, and then |p_±(0)| ≤ C by (2). So Steps 2 to 5 hold on each side. The state is Z = (φ₊,P₊,ℓ₊,φ₋,P₋,ℓ₋,ν) ∈ ℝ^{4N+3}, with the same time s on both sides (a = e^{−ks} on each). A step is slow if it is slow on both sides; there are at most 2m_f fast steps. In Step 6 the linearization is block diagonal in (φ₊,P₊,ℓ₊), (φ₋,P₋,ℓ₋), ν, except for the column of ν, which is (h₀²/k)e^{2ks−2ℓ_±}(0,−P_±,1) = O(h₀) and goes into the error. So the bounds hold with the larger M₊ and M₀. In Step 7 replace 2N+1 by 4N+2, also in the choice of m₀.
The parameters are t = (φ₀, p₊(0), u₊(0), c, ν), l = 2N+3, with p₋(0) = ∇U − p₊(0) and u₋(0) = 2U − u₊(0). They lie in a fixed compact set (|φ₀|, |c| ≤ R, 0 ≤ ν ≤ 1, |p₊(0)| ≤ C, u_±(0) ≥ 1/R), independent of h₀, and the cubes Q_i are taken with u_±(0) ≥ 1/(2R). They are smooth functions of Z(0): φ₀, p₊(0) and u₊(0) directly, and c from U(φ₀,c) = ½(u₊(0) + u₋(0)). So (i) holds.
There are two constraints, E₊ = 0 and E₋ = 0. In (ii) take Taylor polynomials g̃₊, g̃₋ and Y = {|g̃₊| < 2h₀², |g̃₋| < 2h₀²}. Its complexity is again bounded in terms of l and r.
On each side the proof of (7) gives ϑ_±(0) = (1/k)(I_± dμ − μ dI_±) + e^{−4ks}u_±(dℓ_± − 2P_±·dφ_±) − 2J_± dE_±, with ϑ_± = du_± − 2p_±·dφ_±. By (3″), ϑ₊(0) + ϑ₋(0) = 2dU − 2∇U·dφ₀ = 2∂_cU dc. So 2∂_cU dc is the sum of the two right sides, and (iii) and (iv) go through with w = 1/(2∂_cU). ∎

## Theorem H‴: curved field space

Let the scalars take values in a complete Riemannian manifold (M,G) of dimension N and of *bounded geometry*: the injectivity radius is bounded below by a positive number, and the curvature tensor and each of its covariant derivatives are bounded. If M is not connected, take the component of o. (Examples: compact manifolds, and all globally symmetric spaces such as SL(n,ℝ)/SO(n), which occur in supergravity.) Let V ∈ C^∞(M) have bounded covariant derivatives of every order ≥ 2, and U ∈ C^∞(M×ℝ), ∂_cU > 0. In (1) read φ′ = p, D_yp = 4kup + grad V, with D the covariant derivative along φ and |p| the norm of G. Fix a point o ∈ M and replace |φ(0)| ≤ R by d(o,φ(0)) ≤ R.

**Theorem H‴.** With these changes Theorems H and H″ remain true.

*Proof.* We list what changes, for one side.
*Steps 1 to 5.* (4), (5), (6) hold with D_s in place of ∂_s for the vectors P and g = e^{−2ℓ}grad V. In a frame that is parallel along the solution, D_s is the ordinary derivative. So Steps 2 and 3 hold as they stand. In Steps 4 and 5 read d(o,φ) for |φ|: along the solution it changes by at most ∫|P|ds, and |∇V| ≤ C_V(1+d(o,·)), |V| ≤ C_V(1+d(o,·))², by integration along geodesics from o. (7) holds with P·dφ = G(P,dφ). For the proof put ϑ = du − 2G(p,dφ). For a family of solutions D_s(dφ) = D_d(φ_s), as D has no torsion. Only this first-order rule is used, so the curvature does not enter, and the computation is the same.
*Charts.* There is r₀ > 0 such that around every x ∈ M and for every orthonormal frame at x, normal coordinates exist on the ball of radius r₀, and in them all derivatives of G_ij, G^{ij} and of the Christoffel symbols Γ, and the partial derivatives of order ≥ 1 of the changes between such charts with nearby centres, are bounded independently of x; moreover ½ ≤ G ≤ 2, and G = Id, Γ = 0 at x. (This is a standard property of bounded geometry; see Schick, arXiv:math/0001108, Theorem 2.5, Propositions 2.6 and 3.3.) In such a chart the partial derivatives of V of order ≥ 1 are at most C(1 + |∇V(x)|).
*Step 6.* Along a reference solution Z* take the chart X_j around φ*(s_j), with frames that are parallel along φ*. In X_j the state is Z = (φ,P,ℓ,ν) with the components P^i, and P^i_s = (4k − 2|P|² − β)P^i + e^{−2ℓ}G^{im}∂_mV − Γ^i_{mn}P^mP^n. Near Z* the factor e^{−2ℓ}(1+|∇V|) is bounded by Step 3, so the right side has bounded partial derivatives of orders 1, …, r. Cut the step into C(q) pieces so short that the reference solution moves by at most r₀/8 in each, and use on each piece the chart around the reference point at its beginning. By Gronwall's inequality on the pieces, and as each change of charts enlarges distances by a bounded factor, for ε small, depending on q, all solutions that start within 2ε of Z*(s_{j−1}) stay in the same charts. So on this whole neighbourhood Φ_j, read from X_{j−1} to X_j, is a composition of C(q) flow maps in single charts and changes of charts, and its derivatives of orders 1, …, r are at most some K′(q,r). In a slow step the motion is at most (qη)^{1/2}, so the step stays in X_{j−1}, and the change to X_j has first derivative Id + O_q(ε + √η) in (φ,P): at the reference point because the frame is parallel along a curve of length at most (qη)^{1/2}, near it because the second derivatives of the change of charts are bounded and |P| = O_q(ε + √η). In the linearization all new terms contain a factor P, or e^{−2ℓ}∇V, which are O_q(ε + √η). The main term e^{−2ℓ}G^{im}(∇²V)_{mn} differs from its value at the start of the reference step by O_q(ε + √η + h₀), as the third covariant derivatives of V are bounded. That value is H = e^{−2ℓ*}(∇²V)(φ*) at the time s_{j−1}, the covariant Hessian in an orthonormal frame, a symmetric matrix with H ≤ R²M₊, |H| ≤ R²M₀. So the frozen system is the same as before, and ‖DΦ_j‖ ≤ K_q.
*Step 7.* Let ε′ = ε/C with C independent of ε, q and h₀ (it may depend on N, C₁ and the geometry). Choose a maximal set of points x_a ∈ M with mutual distances ≥ ε′, a normal chart around each, and number them. As cell of φ record the first a with d(φ,x_a) < ε′; as cells of P and ℓ take half-open cubes of side ε′, for P in that chart. For ε′ small there are at most 14^N points x_b within 3ε′ of a given x_a: the balls of radius ε′/2 about them are disjoint, lie in the ball of radius 7ε′/2 about x_a, and volumes in normal coordinates are distorted by at most 2^{±N/2}. The number of x_b within a fixed distance of x_a is at most C. If η and h₀ are small, then in m₀ successive slow steps φ and ℓ change by less than ε′, and |P| ≤ ε′ at the end of a slow step. So after such a block there are at most c′_N = 14^N·5^{N+1} possible cells. This number depends on N only, and m₀ is chosen with (c′_N)^{1/m₀} ≤ e^{ζq/2}. The rest is unchanged. If two records agree, the two states differ by less than ε/2 in the chart X_j of either solution: at recorded times by the cells and the bound on |P| (a change of charts turns a difference ≤ Cε′ into one ≤ C′ε′), at the other times because φ and ℓ have moved by less than ε′ since and |P| ≤ ε′ for both. For two sides c′_N is replaced by its square.
*Step 9.* *Starting points.* Cover the compact set of starting parameters, d(o,φ₀) ≤ R etc., by finitely many boxes in fixed charts, and these by open cubes Q_i so small that the φ₀ in one cube have mutual distances less than r₀/8. For each set of Step 7 keep only the cubes that contain a starting point of a member. For ε small the φ₀ of such a cube lie within r₀/2 of φ*(0). So the whole cube can be read in X₀, and τ is defined on it. The derivatives of Z(0), read in X₀, are bounded uniformly in Z* before rescaling, by the bounds on changes of charts. So the size of the cubes can be fixed in advance, independently of h₀ and of Z*, such that |ε^{−1}Z(0)∘α_i|_r ≤ 1. The T_j are read in the charts X_j.
*(i)* The first derivatives at a time between s_{j−1} and s_j are bounded by those at s_{j−1} and one partial flow map of Step 6. *(ii)* Here G = e^{2ℓ}(½G_{im}(φ)P^iP^m − k) − V(φ) + (νh₀²/k)e^{2ks_n} in the chart X_n (G_{im} is the metric). The partial derivatives of V of orders 1, …, r in X_n are at most C(1+S), so the derivatives of G of orders 1, …, r are again at most C(1+S)². *(iii)* uses dφ₀, dφ and P in single charts, where the metric is bounded. ∎

## Theorem H±: small curvature of either sign

Theorem H treats de Sitter slices, 0 ≤ h ≤ h₀. Now let the slices of the brane be de Sitter, flat or anti-de Sitter. Write μ ∈ ℝ for the curvature: μ = h² ≥ 0 for de Sitter with Hubble rate h, μ = −1/L² < 0 for anti-de Sitter of radius L. (The four-dimensional cosmological constant is 3μ.) With a(0) = 1, u = −a′/(ka),
(1) φ′ = p,  p′ = 4kup + ∇V(φ),  u′ = 2|p|² + μ/(ka²),  (2) ½|p|² − V(φ) + μ/(ka²) = ku²,
(3) u(0) = U(φ(0),c),  p(0) = ½∇U(φ(0),c).
V and U as in Theorem H. For μ ≥ 0 "regular" is as there. For μ < 0 call a solution **regular** if it is smooth either for all y ≥ 0, or up to and including a point y₁ with a′(y₁) = 0 (there a has a minimum and begins to grow). No condition is put on what happens beyond y₁, and none on the Planck mass. So the set below is as large as possible.

For R ≥ 1, h₀ > 0 let S^±(h₀,R) be the set of c ∈ [−R,R] that have a regular solution with |μ| ≤ h₀², |φ(0)| ≤ R, u(0) ≥ 1/R.

**Theorem H±.** For every R ≥ 1 and δ > 0 there is C, independent of h₀, with |S^±(h₀,R)| ≤ C·h₀^{2−δ} for 0 < h₀ ≤ 1. The same holds without reflection symmetry (as in Theorem H″, with solutions that are regular and have u_±(0) ≥ 1/R on both sides) and for a curved field space of bounded geometry (as in Theorem H‴).

**Proof.** Only μ < 0 is new. We go through the proof of Theorem H, with S = (1/2k)log(1/h₀), β = (μ/k)e^{2ks−2ℓ} ≤ 0, h₀ small, and list what changes.

*Step 1.* The time s = ∫u dy needs u > 0. On [0,S], as long as u ≥ 1/(2R): |β| ≤ 4R²h₀/k and ∫|β|ds ≤ 2R²h₀/k². As ℓ_s = 2|P|² + β ≥ −|β|, ℓ ≥ −log R − 2R²h₀/k² > −log(2R). So u ≥ 1/(2R) persists, as long as the solution exists, up to s = S. In particular a′ < 0 there, so a regular solution with a point y₁ has not reached it. If y → ∞, then s → ∞. So a regular solution exists for 0 ≤ s ≤ S. Identity (7) was proved for every real μ. (8) becomes |β| ≤ 4R²h₀/k, ∫₀^S|β|ds ≤ 2R²h₀/k².

*Step 2.* Assume ∫_J|β| ≤ η. Then ∫_J|ℓ_s| ≤ 3η, and the proof is unchanged, with e^{−ℓ} ≤ 2R.

*Step 3.* In (9) there is the additional term 2|β||g|. Put γ(s) = |g(s)|exp(−2∫₀^s|β|). For small h₀, ½|g| ≤ γ ≤ |g| and γ_s ≤ −4|P|²γ + M′|P|, so the argument, with M′ = 4R²M₀ and the constants η, G₁ that belong to it, applies to γ. It gives γ ≤ 2G₁, so |g| ≤ 4G₁. (|P|_s ≤ (4k + |β| − 2|P|²)|P| + |g|.)

*Step 4. Trap:* suppose |P|² ≥ k, X = (B+|φ|)²e^{−2ℓ} ≤ κ, |β| ≤ k/4 at some s₁ ≤ S. We claim that |P|² ≥ k from then on. As long as this holds, X_s ≤ X(2|P|/B − 4|P|² + 2|β|) ≤ X(−2|P|² + k/2) ≤ 0, because 1/B ≤ √k ≤ |P|; |β|_s = 2|β|(k − 2|P|² + |β|) ≤ 0; and |g| ≤ C_Vκ. If |P|² = k, then (|P|²)_s = 2|P|²(4k − 2|P|² + |β|) + 2P·g ≥ 4k² − 2√k·C_Vκ > 0. So the claim holds as long as the solution exists. Then ℓ_s ≥ 2k − k/4 ≥ k, that is u′ ≥ ku². So u increases and becomes infinite at a finite y. There is no point with a′ = 0 and the solution is not smooth for all y. So it is not regular.
Hence for a regular solution and s ≤ S, either X > κ or |P|² < k. In the second case −e^{−2ℓ}V = k − ½|P|² + |β| ≥ k/2. In both cases u ≤ C(1+|φ|).

*Step 5.* 2D = ℓ(S) − ℓ(0) + ∫|β| ≤ C log(2+S).

*Steps 6 to 9.* ν = μ/h₀² ranges over [−1,1] instead of [0,1]. The set on which the right side of (4) is differentiated is ℓ ≥ −log(2R) − 1, |ν| ≤ 2. In (8) and in Step 6 read ∫|β| for ∫β. The lower bound of ℓ for neighbouring solutions comes from their closeness to the reference solution, not from monotonicity of u. The sign of ν is not used in these steps.

*Two sides, curved field space.* The changes above concern each side separately, and only scalar quantities. ∎

*Remarks.* (1) The exponent 2 cannot be improved here either: for V constant and negative, kc² = |V| + μ/k. (2) The tensions for which the four-dimensional curvature is small, of either sign, form a set of length at most C·h₀^{2−δ}. Nothing about localization of gravity is used. (3) The same changes apply to Theorem H\* and Theorem J′ of `sums_of_exponentials.md` (there Steps 4 and 5 are replaced by u ≤ M) and to the proposition on finite smoothness below.

## Finite smoothness: the loss in the exponent is of order 1/r

Let r ≥ 2, V ∈ C^{r+1}(ℝ^N) with bounded derivatives of orders 2, …, r+1, U ∈ C^{r+1}, ∂_cU > 0. Λ_* = ½(4k + (16k² + 4R²M₊)^{1/2}) ≥ 4k, where M₊ ≥ 0 is an upper bound of Hess V.

**Proposition (finite smoothness).** For every δ′ > 0 there is C, independent of h₀ ∈ (0,1], with
(a) |S(h₀,R)| ≤ C·h₀^{2 − κ − δ′}, κ = (N+2)(Λ_* + 4k)/(2kr);
(b) for U = c: the same with κ = (N+1)Λ_*/(2kr).
(c) For U = c, every r ≥ 2 with r+1 > N, every δ′ > 0 and every M₊ > 0 there are V as above and R, C > 0 with |S(h₀,R)| ≥ C^{−1}·h₀^{2 − 2N/(r+1) + δ′} for all small h₀.

So for U = c and small M₊ the best exponent lies between 2 − 2(N+1)/r − (small) and 2 − 2N/(r+1). For fixed N the loss is of order 1/r, and this order cannot be improved.

*Proof of (a), (b).* The proof of Theorem H uses V only through its derivatives of orders 1, …, r+1 (Step 6: the right side of (4) has bounded derivatives of orders 1, …, r; the freezing of the Hessian uses the third derivatives, so r ≥ 2) and U through orders ≤ r+1 (the C^r norm of the starting points). There r was chosen large at the end; now it is given. Choose any ζ > 0. The construction in Steps 6 to 9 works for every q ≥ 1 (ε, m₀, η and the bound on h₀ are chosen after q; the only lower bound on q there is (10)). As K_q = C₀(1+q)e^{Λ_*q}, for q large C_rK_q^{l/r} ≤ e^{(lΛ_*/r + ζ)q}, in place of (10). The other choices are the same. The factors are: histories Ce^{ζS}; maps γ: Ce^{(lΛ_*/r + ζ)S} times a power of 2+S; in (a) subcubes: C(1+S)^{2l/r}e^{4klS/r}; the variation of c on a piece: Ch₀²(1+S). The product is at most Ch₀²e^{(l(Λ_* + 4k)/r + 3ζ)S}, l = N+2, with S = (1/2k)log(1/h₀). This is for small h₀; for the other h₀ use |S(h₀,R)| ≤ 2R and enlarge C. In (b) solve (2) at y = 0 for c: kc² = νh₀²/k − V(φ₀), and use the parameters (φ₀,ν) only, l = N+1. Then E = 0 for all starting points, the last term in (7) is absent, and no subcubes are needed in Step 9. ∎

*Proof of (c).* Yomdin, Math. Ann. 264 (1983), Theorem 1.5: every bounded set A ⊂ ℝ of entropy dimension < N/(r+1) lies in the set of critical values of a C^{r+1} function on a closed ball of ℝ^N. Take for A a self-similar Cantor set of dimension d with max(0, N/(r+1) − δ′/2) < d < N/(r+1), which is less than 1. It needs at least C^{−1}ε^{−d} intervals of length ε. Extend the function to a C^{r+1} function f of compact support on ℝ^N (Whitney). Put V = −v − ηf, with η > 0 small, so that Hess V ≤ M₊, and v so large that V < 0. For a critical point φ₀ of f and 0 ≤ h ≤ h₀, φ = φ₀ is a regular solution with kc² = v + ηf(φ₀) + h²/k. So the set of the numbers kc², c ∈ S(h₀,R), contains the union of the intervals [v + ηx, v + ηx + h₀²/k], x ∈ A. Its measure is at least a constant times h₀² times the number of intervals of length h₀² needed to cover ηA, that is ≥ C^{−1}h₀^{2−2d}. On the relevant range c ↦ kc² has bounded derivative. ∎

*Remarks.* (1) h₀ → 0 in (b): S(0,R) has measure zero if r > ((N+1)/4k)Λ_* = ½(N+1)(1 + (1 + R²M₊/(4k²))^{1/2}). Theorem G has N in place of N+1, because it does not need the direction ν. (2) The gap between N+1 and N in (b), (c) comes from ν. Along ν the flow does not expand in slow steps, so it may be possible to remove it; we have not tried. (3) For large M₊ the bound in (b) is weaker, and we do not know whether the exponent really depends on M₊. For h = 0 the examples of Theorem 4 of `two_scalars.md`, which need large Hessians for large r, show that some dependence is to be expected.

## Remarks

- **What it says.** In the model of Randall and Sundrum an error δc in the tension gives a curvature h² of order δc. So the tensions with curvature ≤ h₀² form a set of length about h₀². Theorem H says: with any number of scalars, a potential as above, any smooth coupling to the brane, and with or without reflection symmetry, the length is at most h₀^{2−δ}. Adding scalars does not make a small curvature more likely, up to an arbitrarily small loss in the exponent. The constant C depends on V and U, and we have no value for it.
- **The exponent 2 cannot be improved.** For U = c and V constant and negative (or at a critical point of V with V < 0) the constant solutions give an interval of length √(c_*² + h₀²/k²) − c_* ≈ h₀²/(2k²c_*).
- **δ = 0 is false.** N = 1, U = c, V = −v − f, f smooth and nondecreasing with critical points φ_j → φ_∞ and f(φ_j) = 2^{−j}. The constant solutions give kc² = v + 2^{−j} + h²/k, so there are about log(1/h₀²) disjoint intervals of length about h₀².
- **Smoothness is needed.** For constant solutions the question is about the entropy of the set of critical values: Yomdin, Math. Ann. 264 (1983) 495–515, Theorem 1.3 (entropy dimension of the critical values of a C^k function on a ball in ℝ^n at most n/k) and Theorem 1.5 (every bounded set of smaller entropy dimension occurs). Read in the original by an AI system.
- **The flat case.** h₀ → 0 gives that S(0,R) has measure zero. So Theorem H contains Theorem G′ for potentials with bounded derivatives and solutions with u(0) > 0, with a shorter proof, because no induction over the zeros of G is needed.
- **Bounded φ.** For any V ∈ C^∞ the theorems hold for the regular solutions with |φ| ≤ R up to the horizon (cut V off outside |φ| ≤ R + 1).
- **Not covered:** V with growing derivatives, field spaces without bounded geometry, anything that depends on time. More than one brane is treated in `parallel_branes.md`.

## A small numerical test (evidence, not proof)

`checks/check_H_numeric.py`: one scalar, U = c, V = −1 − 0.3cos φ. All regular solutions with h > 0 are found by integrating outwards from the horizon; every zero of φ′ is a possible position of the brane. |c-length| is the length of the set of c with h ≤ h₀.

| h₀ | k = 0.02: length/h₀² | constant solutions alone | k = 0.2: length/h₀² | constant solutions alone |
|---|---|---|---|---|
| 10⁻¹ | 325 | 325 | 11.42 | 11.42 |
| 10⁻² | 578 | 366 | 11.58 | 11.58 |
| 10⁻³ | 883 | 366 | 11.58 | 11.58 |
| 3·10⁻⁴ | 1033 | 366 | 11.58 | 11.58 |

For k = 0.2 no moving regular solution was found on the grid. For k = 0.02 the scalar oscillates about the maximum of V, up to 11 families of moving solutions appear, and the ratio grows slowly, roughly like log(1/h₀), as the theorem allows. For k = 0.02, |P| and |g| stay below 0.07 and 0.01, as in Step 3. The range of h₀ is short and N = 1, so this does not test the counting of pieces.
