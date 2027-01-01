# Every positive integer is the number of groups of some odd order: a solution of Kourovka Problem 15.99

**Authors:** Takumi Ishii

**Version A (31 December 2026).** This version is released together with a Lean 4 formalization of the original statement of the problem. It was produced with AI systems and has not yet been reviewed by a human referee.

## Abstract

Let f(n) be the number of isomorphism classes of groups of order n. Problem 15.99 of the Kourovka Notebook (W. J. Shi) asks whether f(n) = k has a solution for every positive integer k. We answer it affirmatively, and the argument gives more: for every k ≥ 1 there is an **odd** n with f(n) = k. The proof combines explicit group-counting formulas for orders of the shape A·R₁⁴R₂⁴R₃⁴ (A squarefree, with five "actor" primes) with three ranges of k: a constructive weighted-forest computation and two prime ladders for k ≤ 1.1·10¹¹, a certified finite bridge up to 2·10²⁴, and a circle-method theorem for a five-prime linear equation for all larger k. The original statement of Problem 15.99, with no restriction that n be odd, is accepted by Lean 4.35.0 in a pinned build (`takumi-SDVT/math-physics-proofs@f9409df4a82f`); its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`, so neither `sorry` nor `native_decide` is used. The stronger statement that n can be taken odd is also accepted, as `Kourovka1599.oddOrder_closed_candidate`, in the same build and with the same three axioms. Besides Mathlib, the formal proof uses B. Mehta's PrimeCert library for primality certificates in the R4 range [PC], a vendored Lean classification of groups of order p³ (Li Xiang's p3group) and two external Lean developments: a formalization of Helfgott's explicit estimates for the ternary Goldbach problem (calr3/ternary-goldbach) and lsernau/grh-lean, which contains a formal proof of the generalized Riemann hypothesis for Dirichlet L-functions. GRH is not an additional axiom of the final declaration. Section 7 explains exactly what the kernel check covers, and how the argument also stands with only Platt's finite GRH computation and the explicit bound of Bennett–Martin–O'Bryant–Rechnitzer in place of the GRH formalization.

## Status of verification (Version A)

| Part | Mathematical argument | Machine check |
|---|---|---|
| Group-counting formulas (R2/R3, F5, R8) | §§2–3 | Lean kernel, from the definition of f(n) as the number of isomorphism classes of group tables on {0,…,n−1} |
| Low range k ≤ 1 621 131 (R8) | §4.1 | Lean kernel (`R8Production.covered`, with `R8Soundness.coverage_of_arithmetic`) |
| 1 621 132 ≤ k ≤ 71 036 606 203 (R4, R7) | §4.2 | Lean kernel (prime certificates via PrimeCert) |
| 71 036 188 131 ≤ k < 2·10²⁴ (finite bridge) | §5 | Lean kernel (`Bridge.closedBridgeOffers`, with `bridge_extended_from_offers`) |
| k ≥ 2·10²⁴ (five-prime representation) | §6 | Lean kernel (`r12_analytic_unconditional`), using the two external Lean developments listed above as imported theorems, not as axioms |
| Join of all ranges | §7.1 | Lean kernel (`original_closed_candidate` and `oddOrder_closed_candidate`, `takumi-SDVT/math-physics-proofs@f9409df4a82f`) |

**What the kernel check means.** The formal statement is `∀ k > 0, ∃ n > 0, gnu n = k`, where `gnu n` is the cardinality of the quotient of group structures on `Fin n` (given by an explicit multiplication, identity and inverse satisfying the left group axioms) by isomorphism. The definition is checked against known values: the development also proves `gnu (p^3) = 5` for every prime p (`gnu_prime_cube` in `Kourovka/P3Count.lean`). The final run (Lean 4.35.0, 31 December 2026, 32 s, exit code 0, empty standard error) printed exactly:

```
original_closed_candidate : OriginalStatement
'Kourovka1599.original_closed_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The first line is the output of `#check (original_closed_candidate : ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ gnu n = k)`, so the checked type is the expanded original statement.

A second run in the same environment (31 December 2026, 409 s, exit code 0, empty standard error) checked the stronger statement that n can be taken odd, `#check (oddOrder_closed_candidate : ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ Odd n ∧ gnu n = k)`, and printed exactly:

```
oddOrder_closed_candidate : OddOrderStatement
'Kourovka1599.oddOrder_closed_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**What it does not mean.** A Lean proof is only as trustworthy as (i) the fidelity of the formal statement, (ii) the Lean kernel and Mathlib, and (iii) the imported external developments. In particular, the analytic part uses `New.grh` from lsernau/grh-lean (commit 72fead1), a formal proof of GRH for Dirichlet L-functions. Readers who do not wish to rely on it should read §7.3, which gives the conditional formal theorem and the classical human-readable route through Platt's verification and BMOR. The whole development was checked by the kernel once, as it was compiled; an independent replay of the kernel check with `leanchecker` has so far been carried out only for the analytic part (`R12AnalyticUpstreamV2`, both in the ordinary mode and with `--fresh`). No human referee has checked the paper yet.

**AI disclosure.** The mathematics, the programs and the Lean code were produced by AI systems (ChatGPT-based agents, Claude, Google Gemini and xAI Grok) working for the author, with cross-checks between independently written implementations. Takumi Ishii chose the problem, directed the work and decided what to release. The research itself was carried out by AI systems: ChatGPT-based agents (OpenAI) produced the constructions, the group-count formulas, the computations and certificates, the analytic estimates and most of the Lean formalization; Claude (Anthropic) reviewed these parts, wrote some of the independent re-checks and Lean lemmas (for example `GnuCount.lean` and `P3Count.lean`), and assembled this manuscript. Google Gemini was used for numerical cross-checks and wrote an early independent implementation of the R8 search (its source was later lost; see §4.1). Grok was used for independent re-checks of parts of the work, including a review of the formal statement. No human, including the author, has yet checked the mathematics in detail. The AI systems are not listed as authors, since they cannot take responsibility for the work.

## 1. Introduction

### 1.1. The problem

For a positive integer n let f(n) denote the number of isomorphism classes of groups of order n (OEIS A000001; the set of values is studied in OEIS A046057). Problem 15.99 of the Kourovka Notebook [KN, 21st issue, arXiv:1401.0300v52, 14 Dec 2026] reads:

> **15.99.** Let f(n) be the number of isomorphism classes of finite groups of order n. Is it true that the equation f(n) = k has a solution for any positive integer k? The answer is affirmative for all k ⩽ 1000 (G. M. Wei, Southeast Asian Bull. Math., 22, no. 1 (1998), 93–102). — *W. J. Shi*

In v52 the problem is not marked as solved. Related work: Conway, Dietrich and O'Brien state surjectivity as a conjecture [CDO, §8, Conjecture 8.1] and report that R. K. Dennis established it, with squarefree n, for all k up to 10 000 000; they also relate the number of groups of squarefree order to independent sets in forests [CDO, §9, Theorem 9.1, Corollary 9.2]. Blackburn, Neumann and Venkataraman extend this to a weighted recurrence for cube-free orders [BNV, §21.6], and §4.1 uses that recurrence with terminal roots of exponent up to 4. Dietrich and Jefferies [DJ] give formulas for the number of groups of cube-free order, and Kanungo [Ka] records surjectivity as a conjecture. A literature search up to 31 December 2026 found no claimed solution; the problem is listed as open, with a formal statement and no proof, in the formal-conjectures collection (google-deepmind/formal-conjectures, pull request 11637, December 2026).

*Remark.* The online collection “Left to Solve” lists the problem with a formal statement linked to OEIS A046057, and an entry there was accepted as a disproof on 8 Dec 2026. That entry rests on a formal definition of isomorphism under which any two groups of the same order count as isomorphic (the relation is satisfied by the identity map), so it is not a counterexample to Problem 15.99 as stated in [KN].

### 1.2. Main result

> **Theorem 1.** For every integer k ≥ 1 there is an odd integer n ≥ 1 with f(n) = k.

The proof has four parts, each producing an interval of values k. All endpoints below are inclusive integers.

| Part | Range of k | Orders used | Section |
|---|---|---|---|
| R8 (weighted rooted forests) | [1, 1 621 131] | products of prime powers q^d, d ≤ 4, arranged in a forest | §4.1 |
| R4 and R7 (prime ladders for the three-kernel formulas R2/R3) | [1 621 132, 113 341 017 633] | p q t r⁴ s³ u³ | §4.2 |
| Finite bridge for the five-actor formula F5 | [71 036 188 131, 2 040 005 559 820 223 545 014 963] | A R₁⁴R₂⁴R₃⁴ | §5 |
| Analytic tail for F5 | [2·10²⁴, ∞) | A R₁⁴R₂⁴R₃⁴ | §6 |

The F5 formula (Theorem 3.1) says that for suitable odd primes p₁,…,p₅ > 19 with p₁ = 4a₁+1, p₂ = 6a₂+1, p₃ = 12a₃+1, p₄ = 12a₄+1, p₅ = 4a₅+1 there is an odd n with

  f(n) = 9410 + 323a₁ + 76a₂ + 38a₃ + 136a₄ + 68a₅.

Both the bridge and the tail are statements that every k in their range is a value of this linear form with admissible primes. The bridge does it by an explicit certified search; the tail by a weighted circle-method count of solutions of

  969p₁ + 152p₂ + 38p₃ + 136p₄ + 204p₅ = 12(k − 9410) + 1499

in primes with the required congruences and with p_i ∤ p_j − 1 for i ≠ j.

### 1.3. What the proof depends on

We list every input that is not proved in this paper.

**Group theory (standard).** Sylow's theorems; the Schur–Zassenhaus theorem with conjugacy of complements when the normal subgroup is solvable [Con, Thm B.1]; Burnside's basis theorem (the kernel of Aut(P) → GL(P/Φ(P)) is a p-group) [Hul, Thm IV.34]; Maschke's theorem.

**Group theory (classification and counts from the literature).** The classification of groups of order p³ and p⁴ (f(p³) = 5, f(p⁴) = 15 for odd p) and the counts of groups of order p³q and p⁴q of Eick–Moede [EM, Theorems 1–4, 6, 10, 14], with the specializations recorded in §2.4; Eick [Ei, Theorems 2, 11, 13] and Dietrich–Eick–Pan [DEP, Theorem 2.1(b), Proposition 3.6] for the classification of extensions by orbits of Aut(K) × Aut(A); the automorphism group of the Heisenberg group of order s³ [NZ, Prop. 3.1]. The way these counts combine for several actor primes acting on several kernels (Lemmas 2.3–2.4, §§2.5–2.7 and 3.2–3.3) is new and is proved here. The recurrence for weighted forests in §4.1 is, for vertex exponents 1 and 2, the weighted recurrence of Blackburn, Neumann and Venkataraman [BNV, §21.6] in another notation; we prove it in the form we use. We also allow roots of exponent 3 or 4 (weights 5 and 15) as terminal roots, which do not occur in [BNV, §21.6]; we do not claim that this extension is new.

**Analytic number theory (explicit, published).**
- [TG] calr3/ternary-goldbach, commit 2301f04178cba29cd64c60633b0798bb71319612: Lean formalizations of Helfgott's estimates [He] (arXiv v2). We use them **in the form proved there, with the constants of [TG], not those printed in [He]**; [TG, `HYPOTHESES.md`] lists errors in [He] and the corrected constants. Specifically:
 - *Major arcs* (`prop_9_3_2`, the replacement of [He, Prop. 9.3.2]): for primitive χ of conductor q, the twisted sum with b(t) = t²e^{−t²/2} for x ≥ 1, assuming GRH for L(s, χ) up to height T₀ ≥ max(10π|δ|, 50), with the explicit error term `err932N` of [TG] (proved by counting zeros with Jensen's formula in windows, with weaker constants than [He]).
 - *Minor arcs* (`theorem_3_1_1`, the corrected [He, Thm. 3.1.1]): for x ≥ 2.16·10²⁰ and 2α = a/q + δ/x with (a, q) = 1, q ≤ Q = (3/4)x^{2/3}, |δ/x| ≤ 1/(qQ), put δ₀ = max(2, |δ|/4); if q ≤ x^{1/3}/6, then |S_{η₂}(α, x)| ≤ (R_{x,δ₀q} log δ₀q + 0.8764)/√(δ₀ φ(q))·x + 2.526x/√(δ₀q) + 2x/(δ₀q)·L_{δ₀q,q} + 3.8x^{5/6}, with R_{x,t} and L_{t,q} = (q/φ(q))((13/4) log t + 7.82) + 13.66 log t + 37.55 as in [He, (3.3)]; if x^{1/3}/6 < q, then |S_{η₂}(α, x)| ≤ 0.276x^{5/6}(log x)^{3/2} + 1234x^{2/3} log x. [He] prints 0.5 in place of 0.8764 (an arithmetic slip in [He, §6.4], together with the corrected form of [He, (5.36)]).
 - *Large sieve on major arcs* (`cor_12_2_5`, the corrected [He, Cor. 12.2.5]): for prime-supported (a_n) vanishing for n ≤ √x, Q₀ ≥ 10⁵, δ₀ ≥ 2, (20000Q₀)² ≤ x/(2δ₀) and 2Q₀ ≤ (2Q)^{0.6} with Q = √(x/(2δ₀)), ∫_{𝔐_{δ₀,Q₀}} |S(α)|² dα ≤ (log 2Q₀ + 2)/(log 2Q + c_E)·Σ|a_n|², c_E = 1.33258…. [He] has c₊ = 1.36 in place of 2.
 Their hypotheses in [TG] are: for `prop_9_3_2`, GRH for the given L(s, χ) up to the height T₀ (`GRHUpTo`), which we take from the finite verification [Pl]; for `theorem_3_1_1`, the finite verification [Pl] (`PlattGRH`) and Ramaré's explicit bound for Σμ(n)/n (`RamareMoebius`), the second of which [TG] derives from the first (`ramareMoebius_of_plattGRH`); for `cor_12_2_5`, `PlattGRH`. So all three rest on [Pl] and on nothing else that we use. All our certificates (Appendix A) use these [TG] constants: the minor-arc programs use 0.8764 and 2.526, and the large-range program uses the constant 2 and c_E = 1.33258; none uses 0.5 or 1.36.
- [BMOR] Bennett, Martin, O'Bryant and Rechnitzer, Thm. 1.1 with (1.10)–(1.11): for q = 12 and gcd(a,12) = 1, |ψ(x;12,a) − x/4| < x/(840 log x) for all x ≥ 8·10⁹.
- [RS] Rosser–Schoenfeld explicit bounds for θ, ψ and n/φ(n) [RS, Thm. 15].
- The bound |Σ_{n≤x} μ(n)/n| ≤ 0.03/log x for x ≥ 11815, which [TG] derives from [Pl] (`ramareMoebius_of_plattGRH`).

**Elementary number theory.** Dirichlet's theorem on primes in arithmetic progressions and the Chinese remainder theorem, used only qualitatively to choose auxiliary primes.

**Computation.** The finite parts (§§4–6) use exact integer computation and outward-rounded interval arithmetic. Primality in the finite bridge is certified by Pocklington certificates checked independently of the generator. Primality in R4 and R7 uses deterministic Miller–Rabin tests in their proven ranges [Ja]; in R4 it was also cross-checked by a segmented sieve, and both ladders were recomputed independently with other bases (§4.2). The programs, their outputs and SHA-256 digests are listed in Appendix B.

### 1.4. Conventions

All logarithms are natural. For a prime v and an integer R coprime to v, ord_v(R) is the multiplicative order of R mod v. "Actor" primes are the primes dividing the squarefree part A of the order; "kernel" primes are those appearing to the fourth (or third) power.

## 2. Counting groups with a normal Hall kernel

### 2.1. The shape of the orders

All orders used in §§3–6 have the form n = A·K with A squarefree ("actor part") and K = R₁^{e₁}⋯R_m^{e_m} ("kernel part"), e_j ≤ 4. The actor primes are chosen first; then the kernel primes are chosen in increasing order, each larger than the product of all prime powers chosen before it, actors included (so R_j > A·R₁^{e₁}⋯R_{j−1}^{e_{j−1}}), with prescribed multiplicative orders ord_v(R_j) for the actor primes v and for the earlier kernel primes. Such choices exist: each prescribed order d divides v − 1, so there is a residue of exact order d mod v (for an order "larger than 4", take a primitive root); the moduli are distinct primes, so the conditions combine by the Chinese remainder theorem into one reduced residue class, and Dirichlet's theorem supplies a prime in it that is as large as required.

### 2.2. Exhaustion: every group of order n is K ⋊ C_A

**Lemma 2.1.** Let G have order n as in §2.1, and suppose (i) the actor primes satisfy a ∤ b − 1 for all distinct actors a, b, and (ii) ord_{R_i}(R_j) > e_j for all i < j. Then G has a normal Hall subgroup K₀ = P₁ × ⋯ × P_m of order K, with P_j the unique Sylow R_j-subgroup, and G ≅ K₀ ⋊ C_A.

*Proof.* We use (F1) of §2.5 in the following form: for a group P of order R^e with k = dim P/Φ(P) ≤ e, the kernel of Aut(P) → GL_k(F_R) is an R-group, and |GL_k(F_R)| = R^{k(k−1)/2} ∏_{h≤k}(R^h − 1); so a prime w ≠ R divides |Aut(P)| only if w | R^h − 1 for some h ≤ e. Consequently, for i < j: R_j does not divide |Aut(P)| for any group P of order R_i^{e_i} (since R_j > R_i^{e_i} > R_i^h − 1), and R_i does not divide |Aut(P)| for any group P of order R_j^{e_j}, by (ii). Hence no element of order R_j acts nontrivially on a group of order R_i^{e_i}, and no R_i-group acts nontrivially on a group of order R_j^{e_j}.

We prove by induction on m that every group G of order A·R₁^{e₁}⋯R_m^{e_m} as in §2.1 has normal Sylow subgroups P₁, …, P_m. For m = 0 there is nothing to prove. For m ≥ 1, R_m exceeds n/R_m^{e_m}, so the number of Sylow R_m-subgroups, which divides n/R_m^{e_m} and is ≡ 1 (mod R_m), is 1: P_m ⊲ G. By Schur–Zassenhaus, G = P_m ⋊ L with L ≅ G/P_m, a group of order A·R₁^{e₁}⋯R_{m−1}^{e_{m−1}} of the same kind. By induction, each P_i (i < m) is a normal Sylow subgroup of L. By the first paragraph, P_i acts trivially on P_m by conjugation, i.e. P_i centralizes P_m. So both L and P_m normalize P_i, and P_i ⊲ G. Normal subgroups of coprime orders commute elementwise ([P_i, P_j] ≤ P_i ∩ P_j = 1), so K₀ = P₁ × ⋯ × P_m is a normal subgroup of order K and index A, coprime to K. By Schur–Zassenhaus, G = K₀ ⋊ H with |H| = A.

Finally H is cyclic. Let a be the smallest prime divisor of |H| and B a Sylow a-subgroup (of order a). N_H(B)/C_H(B) embeds into Aut(B) ≅ C_{a−1}, and its order divides |H|, which has no prime divisor < a; so B is central in N_H(B), and Burnside's normal complement theorem gives H = M ⋊ B with M normal of order |H|/a. By induction M is cyclic, so |Aut(M)| = ∏_{b | |M|} (b − 1), which is prime to a by (i). So B acts trivially on M and H ≅ M × B is cyclic. ∎

In the Lean formalization the Sylow step is replaced by a direct count, which needs the additional congruence conditions R₂^a R₃^b ≢ 1 (mod R₁) and R₁^a R₃^b ≢ 1 (mod R₂) for 0 ≤ a, b ≤ 4, (a, b) ≠ (0, 0). They can be imposed when R₃ is chosen: for b = 0 they hold already (ord_{R₁}(R₂) > 4, and 1 < R₁^a < R₂ for 1 ≤ a ≤ 4); for 1 ≤ b ≤ 4 and each a, the congruence R₃^b ≡ R_j^{−a} excludes at most b residues of R₃ modulo R_i, so at most 5·(1+2+3+4) = 50 residues in all, which leaves residues with the required order conditions since R₁, R₂ are large. The proof above does not need these conditions.

### 2.3. Isomorphism classes as orbits

**Lemma 2.2.** Let K be a finite group, H a finite group of order coprime to |K|, and suppose that K or H is solvable. Two semidirect products K ⋊_ρ H and K ⋊_{ρ'} H are isomorphic iff there are α ∈ Aut(K) and β ∈ Aut(H) with ρ'(β(x)) = α ρ(x) α⁻¹ for all x ∈ H. Consequently, under the hypotheses of Lemma 2.1 (where H = C_A), f(n) is the number of orbits of Aut(K) × Aut(C_A) on Hom(C_A, Aut(K)), summed over the isomorphism types of K.

*Proof.* In G = K ⋊ H, every subgroup of order |K| equals K (its image in G/K ≅ H has order dividing gcd(|K|, |H|) = 1), so an isomorphism carries K to K and the complement H to a complement of K. Complements of K are conjugate by the Schur–Zassenhaus theorem, since K or G/K ≅ H is solvable; so after composing with an inner automorphism the isomorphism carries H to H. Its restrictions α to K and β to H satisfy ρ'(β(x)) = α ρ(x) α⁻¹ (compare the conjugation action of the image of x on K). Conversely, given α and β, the map (k, x) ↦ (α(k), β(x)) is an isomorphism. For the consequence: by Lemma 2.1 every group of order n is K₀ ⋊ C_A with K₀ of order K and C_A cyclic (solvable); the isomorphism type of K₀ is an invariant of G, so groups with non-isomorphic kernels are not identified. ∎

When K = P₁ × ⋯ × P_m with characteristic factors P_j (each P_j is the unique Sylow R_j-subgroup), Aut(K) = ∏ Aut(P_j), so the orbit relation is conjugation **independently** at each kernel together with **one common** precomposition by Aut(C_A). One must not quotient by actor automorphisms separately at each kernel.

### 2.4. Local counts from the literature

For a kernel prime ℓ and an actor prime x with ℓ > x > 3 and d = ord_x(ℓ), [EM, Theorems 1–4] give:

- f(ℓ³) = 5 and, for odd ℓ, f(ℓ⁴) = 15;
- the number of non-nilpotent groups of order ℓ³x with normal Sylow ℓ-subgroup is 2 if d = 2 and 1 if d = 3; hence f(ℓ³x) = 7 (d = 2) and 6 (d = 3);
- the number of non-nilpotent groups of order ℓ⁴x with normal Sylow ℓ-subgroup is (x + 21 + 2·[4 | x−1])/4 if d = 2 and 1 if d = 3 or 4; hence f(ℓ⁴x) = 15 + (x+23)/4 if d = 2 and x ≡ 1 (mod 4), and 16 if d ∈ {3, 4};
- no action exists if d > e (e = 3 or 4); d = 2 iff x | ℓ+1, d = 3 iff x | ℓ²+ℓ+1, d = 4 iff x | ℓ²+1.

The reverse action (of ℓ on x) is excluded because ℓ > x. These counts agree with `NumberGroupsP3Q` and `NumberGroupsP4Q` of the GAP package SOTGrps [SOT] (we compared the source, commit 580b3180, not a new GAP run).

### 2.5. Local structure at one kernel

Throughout this subsection ℓ > 3 is a prime, P is an ℓ-group of order ℓ^e with e ≤ 4, V = P/Φ(P) is its Frattini quotient (an F_ℓ-space of dimension k, the rank of P), and the actors are primes v ∉ {2, 3, ℓ} with d = d_v := ord_v(ℓ) ≥ 2. For an actor v we write H_d = ⟨ℓ mod v⟩ ≤ F_v^×, the subgroup of order d. We recall two facts.

- (F1) [Burnside basis theorem] The kernel of Aut(P) → GL(V) is an ℓ-group. Hence a subgroup Q ≤ Aut(P) of order v maps isomorphically into GL(V), and Q = 1 if Q acts trivially on V.
- (F2) The irreducible F_ℓ[C_v]-modules are the trivial module and modules of dimension exactly d: a generator acts with eigenvalues ζ, ζ^ℓ, …, ζ^{ℓ^{d−1}} for a primitive v-th root of unity ζ ∈ F_{ℓ^d}, and End of such a module is the field F_{ℓ^d}. Two injective homomorphisms C_v → GL_d(F_ℓ) with irreducible image are conjugate iff they have the same characteristic polynomial on a generator, i.e. iff their eigenvalue sets ζ^{ℓ^i} and ζ'^{ℓ^i} coincide. All modules are semisimple (Maschke).

**Lemma 2.3 (local structure).** Let Q ≤ Aut(P) have order v.

(a) *(Rank.)* If Q ≠ 1 then d ≤ k ≤ e, and every nontrivial composition factor of V under Q has dimension d. In particular there is no nontrivial action if d > e.

(b) *(Forced types.)* Suppose Q ≠ 1.
 (i) If e = 4 and d = 4, then P is elementary abelian and V is irreducible.
 (ii) If e ∈ {3, 4} and d = 3, then P is elementary abelian and V = W ⊕ C_V(Q) with W irreducible of dimension 3 and dim C_V(Q) = e − 3.
 (iii) If e = 3 and d = 2, then either P is elementary abelian and V = W ⊕ C_V(Q) with W irreducible of dimension 2 and dim C_V(Q) = 1, or P is the Heisenberg group H(ℓ) of order ℓ³ and exponent ℓ, and V = P/Z(P) is irreducible.

(c) *(One actor.)* In each case of (b), consider the set of Aut(P)-conjugacy classes of injective homomorphisms φ: C_v → Aut(P) of the given type (P fixed). The group Aut(C_v) ≅ F_v^× acts on it by precomposition; this action is transitive with stabilizer H_d.

(d) *(Several actors on one kernel.)* Let distinct actors v₁, …, v_m act on P through pairwise commuting nontrivial subgroups Q_j ≤ Aut(P) of orders v_j, with degrees d_j = ord_{v_j}(ℓ).
 (i) If some d_i = 3, then every d_j = 3. If some d_i = 4 (so e = 4), then every d_j ∈ {2, 4}.
 (ii) If some d_i ∈ {3, 4}, let d = d_i. Then P is elementary abelian, all Q_j act on the d-dimensional block W of (b) through the field F = End_{Q_i}(W) ≅ F_{ℓ^d}, and trivially on C_V(Q_i). The set of Aut(P)-classes of such joint homomorphisms C_{v₁} × ⋯ × C_{v_m} → Aut(P) (with the given degrees) is a transitive set for F_{v₁}^× × ⋯ × F_{v_m}^× acting by precomposition, with stabilizer the cyclic subgroup D = ⟨(ℓ mod v₁, …, ℓ mod v_m)⟩ of order lcm(d₁, …, d_m) = d. Its projection to each coordinate j with d_j = d is injective, with image H_d.

*Proof.* (a) By (F1), Q embeds into GL(V) and acts nontrivially on V, so V has a nontrivial composition factor, of dimension d by (F2); hence d ≤ k ≤ e.

(b) (i) By (a), k = 4 = e, so Φ(P) = 1 and V = P is irreducible of dimension 4.

(ii) By (a), k ≥ 3. If k = e, P is elementary and V = W ⊕ C_V(Q) by (F2) and Maschke (the complement of the 3-dimensional factor has dimension ≤ 1, hence is trivial since d ≥ 2). It remains to exclude e = 4, k = 3. Then |Φ(P)| = ℓ, so Φ(P) is central and Q acts trivially on it (an automorphism of order v of C_ℓ would need v | ℓ − 1, i.e. d = 1). The 3-dimensional V is irreducible with eigenvalues ζ, ζ^ℓ, ζ^{ℓ²}. Since [P, P] ≤ Φ(P) is central of exponent ℓ, the commutator map induces a Q-equivariant bilinear alternating map V × V → Φ(P), i.e. a Q-map Λ²V → Φ(P). The eigenvalues of a generator on Λ²V are ζ^{1+ℓ}, ζ^{ℓ+ℓ²}, ζ^{1+ℓ²}. None is 1: from ℓ² + ℓ + 1 ≡ 0 (mod v), ℓ ≡ −1 would give 1 ≡ 0, and 1 + ℓ² ≡ −ℓ ≢ 0. So Λ²V has no trivial quotient, the map is zero, and P is abelian. Then x ↦ x^ℓ is an endomorphism of P with image P^ℓ = Φ(P) whose kernel contains Φ(P) (which has exponent ℓ), so it induces a Q-equivariant surjection V → Φ(P) onto a trivial module. As V has no trivial quotient, Φ(P) = 1, a contradiction.

(iii) By (a), k ≥ 2. If k = 3, P is elementary and V = W ⊕ C_V(Q) as before. If k = 2, then |Φ(P)| = ℓ, Φ(P) is central with trivial Q-action, and V is irreducible of dimension 2. If P were abelian, the ℓ-th power map would give, as in (ii), a Q-surjection V → Φ(P) ≠ 1 onto a trivial module, which is impossible. So P is nonabelian of class 2 with [P, P] = Φ(P) of order ℓ. For ℓ odd, (xy)^ℓ = x^ℓ y^ℓ [y, x]^{ℓ(ℓ−1)/2} = x^ℓ y^ℓ, so x ↦ x^ℓ is a homomorphism P → Φ(P) that is trivial on Φ(P); it induces a Q-map V → Φ(P), which is zero for the same reason. Hence P has exponent ℓ, and P ≅ H(ℓ), with Z(P) = Φ(P).

(c) *Elementary cases.* Here Aut(P) = GL(V). The type fixes the dimensions and multiplicities in V = W ⊕ C_V(Q): one nontrivial irreducible constituent W of dimension d (occurring once) and a trivial part of dimension e − d; it does not fix the isomorphism class of W, of which there are (v − 1)/d. By (F2), GL(V)-conjugacy classes of injective homomorphisms φ of this type correspond bijectively to the sets {ζ^{ℓ^i}} of eigenvalues of φ(x) on W for a fixed generator x, i.e., after fixing ζ, to the cosets of H_d in F_v^× (the exponent set of φ). Precomposition with x ↦ x^c multiplies the exponent set by c. So F_v^× acts on the classes by multiplication on F_v^×/H_d: transitively, with stabilizer H_d.
*Heisenberg case.* Let π: Aut(H(ℓ)) → GL(P/Z(P)) = GL₂(F_ℓ) be the natural map; it is surjective with kernel N an ℓ-group [NZ, Prop. 3.1]. We show that φ ↦ π∘φ induces a bijection between Aut(P)-classes of injective homomorphisms φ: C_v → Aut(P) and GL₂(F_ℓ)-classes of injective homomorphisms ψ: C_v → GL₂(F_ℓ); it commutes with precomposition by Aut(C_v), and π∘φ is injective with irreducible image (Q acts on V without fixed vectors), so the elementary argument with W = V then gives the claim.
Surjectivity: given ψ, the group π⁻¹(ψ(C_v)) has the normal ℓ-subgroup N of index v, so it has a complement B of order v (Schur–Zassenhaus); π maps B isomorphically onto ψ(C_v), and φ = (π|_B)⁻¹ ∘ ψ satisfies π∘φ = ψ.
Injectivity: suppose π∘φ and π∘φ' are conjugate as homomorphisms, say π∘φ' = ḡ(π∘φ)ḡ⁻¹. Lifting ḡ to g ∈ Aut(P) and replacing φ by gφg⁻¹, we may assume π∘φ = π∘φ' =: ψ. Then φ(C_v) and φ'(C_v) are complements of N in π⁻¹(ψ(C_v)), hence conjugate by some n ∈ N (Schur–Zassenhaus; N is solvable). The homomorphisms nφn⁻¹ and φ' map into the same complement and have the same composite ψ with π, since π(n) = 1; as π is injective on that complement, nφn⁻¹ = φ'. (Conjugacy of the images as subgroups would not suffice: for ℓ = 19, v = 5, the homomorphisms with generator images g and g² have the same image but different exponent sets.)

(d) (i) Suppose d_i = 3. By (b)(ii) P is elementary and V = W ⊕ T with W = [V, Q_i] irreducible of dimension 3 and T = C_V(Q_i) of dimension ≤ 1. Each Q_j commutes with Q_i, so it preserves W and T; it acts trivially on T (dim T ≤ 1 and d_j ≥ 2), hence faithfully on W, with image in the centralizer of Q_i in GL(W), which is F_{ℓ³}^× by Schur's lemma and (F2). So v_j | ℓ³ − 1 = (ℓ − 1)(ℓ² + ℓ + 1). As v_j ∤ ℓ − 1, ord_{v_j}(ℓ) = 3. If d_i = 4, then by (b)(i) V is irreducible for Q_i, and similarly each Q_j lies in F_{ℓ⁴}^×, so d_j | 4 and d_j ∈ {2, 4}.
(ii) The first two statements were just shown. Fix a subfield F ≅ F_{ℓ^d} of End(W), and let ρ be a joint homomorphism. Since ρ(C_{v_i}) is irreducible on W, the F_ℓ-algebra it generates is a field with d-dimensional module W, hence is conjugate to F (Skolem–Noether, all such subfields are conjugate in End(W)); conjugating, all ρ(C_{v_j}) lie in F^× (they commute with ρ(C_{v_i})). Thus ρ is described by a tuple (γ₁, …, γ_m) with γ_j ∈ F^× of exact order v_j (the image of a fixed generator x_j), acting on W by multiplication, and trivially on T. Two such tuples give conjugate homomorphisms iff they are related by a field automorphism of F: a conjugating element of GL(W) maps F (the algebra generated by γ_i) to the algebra generated by γ'_i, which is again F, and so induces an automorphism of F; conversely every automorphism of F is induced by conjugation (Skolem–Noether); and the conjugating element may be taken block-diagonal on W ⊕ T. The automorphisms of F are the powers of Frobenius γ ↦ γ^ℓ. The set of tuples is a torsor under ∏ F_{v_j}^× acting by γ_j ↦ γ_j^{c_j}, and Frobenius acts as the element (ℓ mod v_j)_j of this group. Hence the classes form a transitive set with stabilizer D = ⟨(ℓ mod v_j)_j⟩, which is cyclic of order lcm(d_j) = d. If d_j = d, the projection of D to coordinate j has order d = |D|, hence is injective, with image H_d. ∎

### 2.6. Counting orbits on products

Let n = A·K be as in Lemma 2.1, K = P₁ × ⋯ × P_m, and let 𝒲 = Aut(C_A) = ∏_v F_v^× (product over the actor primes). For each kernel P_j let X_j be the disjoint union, over the isomorphism types of P_j, of the sets of Aut(P_j)-classes of homomorphisms C_A → Aut(P_j). By Lemma 2.2, since Hom(C_A, ∏ Aut(P_j)) = ∏ Hom(C_A, Aut(P_j)) and the actions of ∏ Aut(P_j) and 𝒲 commute,

  f(n) = |(X₁ × ⋯ × X_m)/𝒲|,

with 𝒲 acting diagonally. A point x ∈ X_j has a *support* S(x), the set of actors acting nontrivially; the factors F_w^× with w ∉ S(x) fix x. Every 𝒲-orbit O ⊆ X_j is 𝒲/St(O) for its stabilizer St(O) (𝒲 is abelian), and St(O) = D(O) × ∏_{w ∉ S} F_w^× with D(O) ≤ ∏_{w∈S} F_w^× the stabilizer of x inside the factors of S = S(O).

**Lemma 2.4 (orbit count on products).** For 𝒲-orbits O_j ⊆ X_j (j = 1, …, m), the number of 𝒲-orbits on O₁ × ⋯ × O_m is

  N(O₁, …, O_m) = |𝒲|^{m−1}·|∩_j St(O_j)| / ∏_j |St(O_j)|.

(a) If every actor lies in at most one of the supports S(O_j), then N = 1.
(b) If exactly one actor v lies in more than one support, namely in exactly two supports S(O_a), S(O_b), every other actor in at most one, and the projections of D(O_a) and D(O_b) to the v-coordinate are injective with images H_{d_a} and H_{d_b}, then N = (v − 1)/lcm(d_a, d_b).

Hence f(n) = Σ N(O₁, …, O_m) over all tuples of 𝒲-orbits.

*Proof.* For an abelian group acting on a product of transitive sets 𝒲/S_j, all points have stabilizer ∩ S_j, so the number of orbits is ∏|𝒲/S_j| / |𝒲/∩S_j|, which is the displayed formula. Write μ_w for the number of supports containing w. Then |𝒲|^{m−1}/∏|St(O_j)| = ∏_w (w − 1)^{μ_w − 1} / ∏_j |D(O_j)|, and ∩ St(O_j) = ∏_{μ_w = 0} F_w^× × I with I = {y ∈ ∏_{μ_w ≥ 1} F_w^× : y restricted to S(O_j) lies in D(O_j) for all j}. Actors with μ_w = 0 contribute (w − 1)^{−1}(w − 1) = 1. In case (a) the supports are disjoint, I = ∏ D(O_j) and N = 1. In case (b), I = I_{ab} × ∏_{j ≠ a, b} D(O_j) with I_{ab} = {(y, z) ∈ D(O_a) × D(O_b) : y_v = z_v} ≅ H_{d_a} ∩ H_{d_b} = H_{gcd(d_a, d_b)} by injectivity, so N = (v − 1)·gcd(d_a, d_b)/(d_a d_b) = (v − 1)/lcm(d_a, d_b). ∎

The orbits O with a given support and their groups D(O) are described by Lemma 2.3 in the following cases only: an empty support gives one orbit (a point) per isomorphism type of P_j; a single actor of a degree d covered by Lemma 2.3(b) (that is, (e, d) = (4, 4), (4, 3), (3, 3) or (3, 2)) gives the orbits of Lemma 2.3(c), one per type in (b), each with D(O) = H_d; and several actors in one block, at least one of degree 3 or 4, give one orbit with D(O) the cyclic group D of Lemma 2.3(d)(ii). The remaining case used below, a single actor with (e, d) = (4, 2), is not classified here; for it we only use the number of orbits, from §2.4. (Several actors all of degree 2 do not occur in this paper.)

### 2.7. The three-kernel formulas R2 and R3


Let p, q, t > 17 be distinct primes with p, t ≡ 1 (mod 3), q ≡ 1 (mod 4) and a ∤ b − 1 for distinct a, b ∈ {p, q, t}. Choose kernel primes r, s, u (in this order, each larger than the product of all earlier prime powers) with the actor orders below (— means an order larger than the kernel dimension), and all inter-kernel orders > 4. Put n = p q t r⁴ s³ u³.

| R2 | r⁴ | s³ | u³ |
|---|---:|---:|---:|
| p | 3 | 2 | — |
| q | 4 | — | 2 |
| t | — | 3 | 3 |

| R3 | r⁴ | s³ | u³ |
|---|---:|---:|---:|
| p | 3 | — | 3 |
| q | 4 | 2 | — |
| t | — | 3 | 2 |

**Proposition 2.5.** For R2, f(n) = G_odd := 1039 + 16(p−1)/6 + 16(q−1)/4 + 17(t−1)/3. For R3 (with fresh kernel primes), f(n) = G_even := G_odd − 9.

*Proof.* By Lemma 2.1 every group of order n is (P_r × P_s × P_u) ⋊ C_A, and by Lemma 2.4, f(n) = Σ N(O_r, O_s, O_u) over triples of 𝒲-orbits. The degrees of the actors at each kernel are read off from the table; an entry — means ord_v(ℓ) > e, so that actor acts trivially there (Lemma 2.3(a)), and the kernel primes act trivially on each other (Lemma 2.1).

*Orbits at the kernel of order r⁴ (R2: p of degree 3, q of degree 4).* Empty support: f(r⁴) = 15 points (r odd; §2.4). Support {p}: P is elementary, one orbit, D = H₃ (Lemma 2.3(b)(ii), (c)). Support {q}: P is elementary, one orbit, D = H₄ (Lemma 2.3(b)(i), (c)). Support {p, q} is impossible (Lemma 2.3(d)(i)). Total 17 orbits.

*Orbits at a kernel of order ℓ³ (ℓ = s or u), with one actor of degree 2 and one of degree 3.* Empty support: f(ℓ³) = 5 points (§2.4). Degree-2 actor alone: two orbits, one on the elementary abelian group and one on H(ℓ), each with D = H₂ (Lemma 2.3(b)(iii), (c)). Degree-3 actor alone: one orbit on the elementary group, D = H₃. Both together: impossible (Lemma 2.3(d)(i)). Total 8 orbits.

The same counts hold for R3 with the actors permuted as in its table. In every triple, each D(O) with nonempty support is H_d for the single actor present, so the projection condition of Lemma 2.4(b) holds.

*R2.* An actor is *shared* in a triple if it lies in two supports. p is shared iff O_r has support {p} (1 orbit) and O_s has support {p} (2 orbits), with O_u arbitrary (8): 16 triples, each with N = (p − 1)/lcm(3, 2) = (p − 1)/6. q is shared iff O_r = {q} (1) and O_u = {q} (2), O_s arbitrary (8): 16 triples, N = (q − 1)/4. t is shared iff O_s = {t} and O_u = {t} (1 each), O_r arbitrary (17): 17 triples, N = (t − 1)/3. Two actors are never shared at once (p and q would both need O_r; p and t both O_s; q and t both O_u). All other 17·8·8 − 49 = 1039 triples have N = 1 by Lemma 2.4(a). Hence f(n) = 1039 + 16(p−1)/6 + 16(q−1)/4 + 17(t−1)/3.

*R3.* p (degree 3 at r and at u) is shared in 1·1·8 = 8 triples with N = (p − 1)/3; q (degree 4 at r, 2 at s) in 1·2·8 = 16 triples with N = (q − 1)/4; t (degree 3 at s, 2 at u) in 17·1·2 = 34 triples with N = (t − 1)/6; again never two at once. Hence f(n) = (1088 − 58) + 8(p−1)/3 + 16(q−1)/4 + 34(t−1)/6 = 1030 + 16(p−1)/6 + 16(q−1)/4 + 17(t−1)/3 = G_odd − 9. ∎

G_odd is odd and G_even is even, so the two formulas together reach both parities.

## 3. The five-actor formula F5

### 3.1. Construction

Let p₁, …, p₅ > 19 be distinct primes with p_i ∤ p_j − 1 for i ≠ j and

  p₁ = 4a₁+1, p₂ = 6a₂+1, p₃ = 12a₃+1, p₄ = 12a₄+1, p₅ = 4a₅+1.

Choose an auxiliary prime u > max_i p_i with u ≡ 1 (mod 3) and u ≡ 2 (mod p_i) for all i (a reduced residue class, so u exists by Dirichlet's theorem). Then the actor order A = u·p₁⋯p₅ is squarefree and has no cross-divisibility, so every group of order A is cyclic (Lemma 2.1).

Choose primes R₁ > A, R₂ > A R₁⁴, R₃ > A R₁⁴R₂⁴ with the multiplicative orders ord_v(R_j) in the table (— means order > 4) and with ord_{R_i}(R_j) > 4 for i < j. Every prescribed order divides v − 1, so the conditions define reduced residue classes (§2.1). Put n = A R₁⁴R₂⁴R₃⁴, which is odd.

| actor | R₁ | R₂ | R₃ |
|---|---:|---:|---:|
| p₁ | 2 | — | — |
| p₂ | 3 | 3 | — |
| p₃ | 3 | 4 | — |
| p₄ | 4 | — | 3 |
| p₅ | 4 | — | 4 |
| u | — | — | 3 |

By Lemma 2.1, every group of order n is (P₁ × P₂ × P₃) ⋊ C_A with |P_j| = R_j⁴, and by Lemma 2.2 isomorphism classes are orbits of ∏ Aut(P_j) × Aut(C_A).

### 3.2. Local orbits at the three kernels

We apply Lemma 2.3 with ℓ = R_j and the degrees of the table; the actors satisfy v ∉ {2, 3, ℓ} and all p_i, u > 19.

**Lemma 3.1.** The 𝒲-orbits at the three kernels, with their supports S and stabilizer parts D, are as follows.

- At R₁ (degrees p₁: 2, p₂: 3, p₃: 3, p₄: 4, p₅: 4):
 - S = ∅: 15 orbits (the groups of order R₁⁴).
 - S = {p₁}: a₁ + 6 orbits (their groups D are not needed, since p₁ occurs at no other kernel).
 - S a nonempty subset of {p₂, p₃}: one orbit each (3 supports), D cyclic of order 3, projecting injectively to each coordinate of S.
 - S = S' ∪ T with S' a nonempty subset of {p₄, p₅} and T ⊆ {p₁}: one orbit each (6 supports), D cyclic of order 4, projecting injectively to each coordinate of S' (the degree-4 actors in S; the projection to p₁, when p₁ ∈ S, has a kernel of order 2).
 - No other support occurs.
- At R₂ (degrees p₂: 3, p₃: 4): S = ∅ (15 orbits), {p₂} (one, D = H₃), {p₃} (one, D = H₄).
- At R₃ (degrees p₄: 3, p₅: 4, u: 3): S = ∅ (15 orbits), {u}, {p₄}, {u, p₄}, {p₅} (one orbit each; D = H₃, H₃, the cyclic group of order 3 projecting injectively to u and to p₄, H₄).

*Proof.* Supports. By Lemma 2.3(d)(i), a support containing an actor of degree 3 contains only actors of degree 3, and one containing an actor of degree 4 contains only actors of degree 2 or 4. At R₁ this leaves ∅, {p₁}, the nonempty subsets of {p₂, p₃}, and the sets S' ∪ T listed (11 supports); at R₂ it excludes {p₂, p₃}; at R₃ it leaves ∅, {u}, {p₄}, {u, p₄}, {p₅} (u and p₄ have degree 3, p₅ has degree 4). Actors marked — act trivially (Lemma 2.3(a)).

Orbits. For a support containing an actor of degree 3 or 4, P is elementary abelian and Lemma 2.3(c) (one actor) or (d)(ii) (several) gives exactly one orbit, with the stated D; for S' ∪ {p₁} the group D = ⟨(R₁ mod v)_{v∈S}⟩ has order lcm(2, 4) = 4 and still projects injectively to the degree-4 actors. For S = {p₁} at R₁, the 𝒲-orbits with this support are in bijection with the isomorphism classes of groups P ⋊ C_{p₁} of order R₁⁴p₁ with a nontrivial action (Lemma 2.2 applied to the order R₁⁴p₁, whose Sylow R₁-subgroup is normal since R₁ > p₁), i.e. with the non-nilpotent groups of order R₁⁴p₁ with normal Sylow R₁-subgroup. For R₁ > p₁ > 3, ord_{p₁}(R₁) = 2 and p₁ ≡ 1 (mod 4), there are (p₁ + 21 + 2)/4 = a₁ + 6 of them [EM] (§2.4). ∎

For orientation only (not used below): a₁ + 2 of these classes lie on the elementary kernel (one with a single 2-dimensional block and a₁ + 1 with two such blocks) and hence, by difference with the total from [EM], 4 on non-elementary kernels; the total agrees with `NumberGroupsP4Q` of [SOT].

### 3.3. Supports and the polynomial

**Theorem 3.2 (F5).** f(n) = 9410 + 323a₁ + 76a₂ + 38a₃ + 136a₄ + 68a₅.

*Proof.* By Lemma 2.4, f(n) = Σ N(O₁, O₂, O₃) over triples of 𝒲-orbits at R₁, R₂, R₃. By Lemma 3.1 there are 17 orbits at R₂ and 19 at R₃. The actor p₁ occurs only at R₁ and u only at R₃. The shared actors are p₂ and p₃ (at R₁ and R₂) and p₄ and p₅ (at R₁ and R₃). In a triple at most one actor is shared: a support at R₂ contains at most one of p₂, p₃, and a support at R₃ at most one of p₄, p₅, while a support at R₁ cannot contain an actor of {p₂, p₃} together with one of {p₄, p₅}. In every case where an actor v is shared, both D's project injectively to v (Lemma 3.1), so Lemma 2.4(b) gives N = (v − 1)/lcm, which is

 p₂ (degrees 3, 3): (p₂ − 1)/3 = 2a₂;  p₃ (3, 4): (p₃ − 1)/12 = a₃;  p₄ (4, 3): (p₄ − 1)/12 = a₄;  p₅ (4, 4): (p₅ − 1)/4 = a₅,

and N = 1 for all other triples (Lemma 2.4(a)). Summing by the orbit O₁ at R₁:

| O₁ at R₁ | number of such O₁ | sum of N over (O₂, O₃) |
|---|---:|---|
| S = ∅ | 15 | 17·19 |
| S = {p₁} | a₁ + 6 | 17·19 |
| S = {p₂} | 1 | 19·(15 + 1 + 2a₂) |
| S = {p₃} | 1 | 19·(15 + 1 + a₃) |
| S = {p₂, p₃} | 1 | 19·(15 + 2a₂ + a₃) |
| S ∩ {p₄, p₅} = {p₄} | 2 | 17·(15 + 1 + 1 + 2a₄) |
| S ∩ {p₄, p₅} = {p₅} | 2 | 17·(15 + 1 + 1 + 1 + a₅) |
| S ∩ {p₄, p₅} = {p₄, p₅} | 2 | 17·(15 + 1 + 2a₄ + a₅) |

(The factor 2 counts p₁ ∈ S or not; p₁ is private, so it does not change N.) For example, if S = {p₂} at R₁, then at R₂ the 15 empty orbits and {p₃} give N = 1 and {p₂} gives 2a₂, while every orbit at R₃ gives 1. If S ∩ {p₄, p₅} = {p₄}, the orbits at R₃ are ∅ (15), {u}, {p₅} (N = 1) and {p₄}, {u, p₄} (N = a₄ each). Adding the rows:

 15·323 + (a₁ + 6)·323 + 19·(47 + 4a₂ + 2a₃) + 34·(51 + 4a₄ + 2a₅)
 = 4845 + 1938 + 893 + 1734 + 323a₁ + 76a₂ + 38a₃ + 136a₄ + 68a₅,

and 4845 + 1938 + 893 + 1734 = 9410. ∎

The support enumeration and the polynomial were also checked by three programs (an orbit count via Smith normal forms, a separate enumeration, and a Burnside-lemma count on examples; Appendix B). The Lean statement is `Kourovka.A8.F5KernelChoice.f5_statement`; the proof above does not use it.

## 4. Small values

### 4.1. R8: weighted rooted forests, k ∈ [1, 1 621 131]

Take a finite rooted forest, edges directed from child to parent. Give each vertex an exponent d: d ∈ {1, 2} at non-root vertices, d ∈ {1, 2, 3, 4} at roots. Assign to the vertices distinct primes q > 17 with q ≡ 1 (mod 12), in a topological order, each larger than the product of all prime powers assigned before it. When q is assigned, impose for every earlier prime p:

- if p is a child of q: ord_p(q) = d_q and v_p(q^{d_q} − 1) = 1;
- otherwise: q ≡ 2 (mod p).

These conditions can be met by choosing one admissible reduced residue class modulo the product of 12, the p² for children and the p for the other earlier primes (d_q | p − 1 gives a residue of exact order d_q mod p; the derivative of x^{d_q} − 1 is nonzero mod p, so exactly one lift mod p² is excluded by the valuation condition), and Dirichlet's theorem gives q. Let n be the product of the prime powers q^{d_q}.

Write T(q) for the subtree with root q, ch(q) for the children of q, and n(F) for the order attached to a forest F. The largest prime of a forest is a root, since a parent is assigned after its children. Removing a root q from F leaves the forest F − q whose trees are the other trees of F and the subtrees T(p), p ∈ ch(q); the vertices p ∈ ch(q) become roots, their exponents d_p ≤ 2 are allowed for roots, and all congruence conditions are unchanged, so F − q is again an admissible forest. We use Burnside's basis theorem in the form (F1) of §2.5, which holds for all automorphisms (no restriction on their orders): the kernel of Aut(P) → GL(P/Φ(P)) is an ℓ-group. Consequently, if ℓ ≠ v are primes and v divides |Aut(P)| for a group P of order ℓ^e, then v | ℓ^h − 1 for some h with 1 ≤ h ≤ k = dim P/Φ(P) ≤ e (because |GL_k(F_ℓ)| = ℓ^{k(k−1)/2} ∏_{h≤k}(ℓ^h − 1)), and an automorphism of order v induces an automorphism of order v of P/Φ(P). We use (F2) of §2.5 only for degrees d ≥ 2.

**Lemma 4.1 (structure).** Let F be an admissible forest and G a group of order n(F).
(a) *(Who can act.)* Let p ≠ q be vertices with p < q. A group of order q^{d_q} has an automorphism of order p only if p ∈ ch(q), and then only if it is elementary abelian; in that case the p-part of |Aut(C_q^{d_q})| is p, and a subgroup of order p acts irreducibly on F_q^{d_q}. A group of order p^{d_p} has no automorphism of order q.
(b) *(Decomposition.)* G ≅ ∏_T G_T over the trees T of F, with |G_T| = n(T). For a tree T with root q and children p₁, …, p_m, G_T = P_q ⋊_ρ H with P_q of order q^{d_q}, H = G₁ × ⋯ × G_m, |G_i| = n(T(p_i)), and ρ(G_i) of order 1 or p_i.
(c) *(Which children can act.)* In the situation of (b), if ρ(G_i) ≠ 1 then the root Sylow subgroup P_{p_i} of G_i is *free*, i.e. G_i = P_{p_i} × G'_i with G'_i of order n(T(p_i))/p_i^{d_{p_i}}; and ρ|G_i factors through a surjection G_i → C_{p_i} that is trivial on G'_i.
(d) *(Transitivity.)* If P is C_p, C_{p²} or C_p × C_p, then Aut(P) acts transitively on the nonzero homomorphisms P → C_p. Hence, for a free G_i as in (c) with d_{p_i} ≤ 2, Aut(G_i) acts transitively on the surjections G_i → C_{p_i} that are trivial on G'_i.

*Proof.* (a) Let P be a group of order q^{d_q} with an automorphism of order p, and k = dim P/Φ(P). Then p | q^h − 1 for some 1 ≤ h ≤ k ≤ d_q ≤ 4. If p ∉ ch(q), then q ≡ 2 (mod p), so q^h − 1 ≡ 2^h − 1 ∈ {1, 3, 7, 15} (mod p), which is impossible for p > 17. If p ∈ ch(q), then ord_p(q) = d_q divides h, so h = k = d_q: Φ(P) = 1 and P is elementary abelian of order q^{d_q}. The p-part of |GL_{d_q}(F_q)| is the p-part of q^{d_q} − 1 (only the factor with h = d_q is divisible by p), which is p by the valuation condition. Let Q be a subgroup of order p of GL_{d_q}(F_q). If d_q = 1, Q acts on the line F_q nontrivially, hence irreducibly. If d_q ≥ 2, the module F_q^{d_q} is semisimple (Maschke) and has a nontrivial irreducible constituent, whose dimension is d_q by (F2) since ord_p(q) = d_q; so this constituent is the whole space, and Q acts irreducibly. Finally q > p^{d_p} ≥ p^h > p^h − 1 for h ≤ d_p, so q ∤ p^h − 1, and no group of order p^{d_p} has an automorphism of order q.

(b) Induction on the number of vertices. Let q be the largest prime of F; it is the root of a tree T₀. Since q exceeds the product of all other prime powers in n(F), the number of Sylow q-subgroups, which divides n(F)/q^{d_q} and is ≡ 1 (mod q), is 1. By Schur–Zassenhaus, G = P_q ⋊ H with |H| = n(F − q). By induction, H ≅ ∏_{T ≠ T₀} G_T × ∏_i G_i over the trees of F − q, where G_i is a group of order n(T(p_i)). These factors have pairwise coprime orders. For a factor X of H, every prime r dividing |ρ(X)| gives an automorphism of order r of P_q, so r ∈ ch(q) by (a). No child of q divides |G_T| for T ≠ T₀, so ρ(G_T) = 1; the only child of q dividing |G_i| is p_i, so ρ(G_i) is a p_i-group, of order ≤ p_i by (a). Hence G = (P_q ⋊ ∏ G_i) × ∏_{T ≠ T₀} G_T.

(c) Suppose ρ(G_i) ≠ 1. By (b) applied to T(p_i), G_i = P_{p_i} ⋊_σ H_i. Suppose σ ≠ 1. Then some element x ∈ H_i acts on P_{p_i} by an automorphism u of prime order p_j (a child of p_i), and by (a) P_{p_i} is elementary abelian and u acts irreducibly and nontrivially, so ker(u − 1) = 0 and (u − 1)P_{p_i} = P_{p_i}. Writing P_{p_i} additively, with x y x⁻¹ = u(y), the commutator x y x⁻¹ y⁻¹ equals (u − 1)y, so P_{p_i} = [x, P_{p_i}] ≤ [G_i, G_i]. Then every homomorphism G_i → C_{p_i} kills P_{p_i}, and so is trivial, since G_i/P_{p_i} has order prime to p_i. As ρ(G_i) is a nontrivial p_i-group of order ≤ p_i, ρ|G_i would be such a homomorphism (onto ρ(G_i) ≅ C_{p_i}); so σ = 1, and G_i = P_{p_i} × H_i with G'_i = H_i. The surjection G_i → ρ(G_i) kills H_i (order prime to p_i).

(d) For C_p and C_{p²}, the nonzero homomorphisms to C_p are x ↦ cx (mod p) with c ∈ F_p^×, and the units of Z/p² map onto F_p^×. For C_p × C_p they are the nonzero linear functionals, permuted transitively by GL₂(F_p). The second statement follows since Aut(P_{p_i}) × Aut(G'_i) ≤ Aut(G_i). ∎

**Proposition 4.2 (the recurrence).** For a tree T let B(T) be the number of isomorphism classes of groups of order n(T), and A(T) the number of those classes in which the root Sylow subgroup is free. If T has root q of exponent d_q with weight w = f(q^{d_q}) and children p₁, …, p_m with subtrees T_i, and every child has d_{p_i} ≤ 2, then

  A(T) = w·F,  B(T) = (w − 1)F + G,  where F = ∏ B(T_i), G = ∏ (B(T_i) + A(T_i)).

For a forest, the number of groups is the product of B(T) over its trees. For vertex exponents at most 2 this is the recurrence of [BNV, §21.6] in another notation.

*Proof.* The forest statement is Lemma 4.1(b), since a direct product of groups of coprime orders determines its factors up to isomorphism (they are its normal Hall subgroups). For a tree, by Lemma 4.1(b), G_T = P_q ⋊_ρ H with P_q a normal Hall subgroup and H = ∏ G_i. By Lemma 2.2 (with K = P_q, which is solvable, and the complement H, which need not be cyclic), the isomorphism classes of such groups are the orbits of Aut(P_q) × Aut(H) on Hom(H, Aut(P_q)), summed over the isomorphism types of P_q and of H. The G_i are characteristic in H (normal Hall subgroups), so Aut(H) = ∏ Aut(G_i), and the isomorphism types of H are the tuples of isomorphism types of the G_i. A homomorphism ρ is a tuple (ρ_i) with ρ_i = ρ|G_i; let S = {i : ρ_i ≠ 1}, which is invariant under the group action.

If S = ∅: there are w types of P_q and ∏ B(T_i) choices of H, one orbit each, giving w·F classes. These are exactly the classes with free root, so A(T) = wF.

If S ≠ ∅: by Lemma 4.1(a), P_q ≅ F_q^{d_q} (one type), Aut(P_q) = GL_{d_q}(F_q), and each Q_i = ρ(G_i), i ∈ S, is a subgroup of order p_i acting irreducibly; by Lemma 4.1(c), G_i is free-rooted for i ∈ S. We claim there is exactly one orbit for each choice of S and of the types of the G_i (free-rooted for i ∈ S). Fix i₀ ∈ S. By Schur's lemma and (F2), the centralizer of Q_{i₀} in GL_{d_q}(F_q) is a torus 𝕋 ≅ F_{q^{d_q}}^×, the multiplicative group of a subfield of the endomorphism ring isomorphic to F_{q^{d_q}}; all such subfields are conjugate (Skolem–Noether), so after conjugation 𝕋 is a fixed torus 𝕋₀. Since H is a direct product, the Q_i commute with Q_{i₀}, so they lie in 𝕋₀, and as 𝕋₀ is cyclic, Q_i is its unique subgroup of order p_i. Thus after conjugation the images (Q_i)_{i∈S} are fixed. Each ρ_i (i ∈ S) is then a surjection G_i → Q_i ≅ C_{p_i} trivial on G'_i, and by Lemma 4.1(d) Aut(G_i) moves it to any other such surjection. So there is at most one orbit. There is at least one: identify P_q = F_q^{d_q} with the additive group of the field F_{q^{d_q}}; since p_i | q^{d_q} − 1, the multiplicative group of this field has a unique subgroup μ_{p_i} of order p_i. For i ∈ S, map the free factor P_{p_i} of G_i onto μ_{p_i} (Lemma 4.1(d) gives a surjection P_{p_i} → C_{p_i}) and G'_i trivially; for i ∉ S, map G_i trivially. These maps take values in the commutative group of multiplication operators, so together they define a homomorphism H → Aut(P_q) whose active set is exactly S. So the orbit exists and is unique. The number of classes with active set S is ∏_{i∈S} A(T_i) · ∏_{i∉S} B(T_i), and summing over S ≠ ∅ gives ∏(A(T_i) + B(T_i)) − ∏ B(T_i) = G − F. Hence B(T) = wF + G − F. ∎

The weights are w = f(q^d) = 1, 2, 5, 15 for d = 1, 2, 3, 4 (q odd). Writing a tree by the pair (B, B + A), the empty forest is (1, 1), disjoint union multiplies coordinates, and a new root of weight w over a child forest (F, G) gives

  T_w(F, G) = ((w−1)F + G, (2w−1)F + G).

Only roots of exponent d ≤ 2 (w ∈ {1, 2}) are used as children, because Lemma 4.1(d) needs d_{p_i} ≤ 2 (for groups of order p³ or p⁴, such as C_{p²} × C_p, the automorphism group need not be transitive on nonzero homomorphisms to C_p). A root of weight 5 or 15 is therefore *terminal*: it contributes the value (w − 1)F + G and is never used as a child. Arithmetically independent forests (disjoint unions) multiply their counts.

**Computation.** A positive-witness search (not an exhaustive one) starts from (1, 1), applies T₁, T₂, multiplies by 18 side states, records every terminal value, keeps at most 12 first coordinates per second coordinate G ≤ 2N (N = 1 621 131), and closes the recorded values under products. All but 21 values in [1, N] are reached; these 21 are reached by combining retained states with side states from an enlarged list (G ≤ 256) and a terminal output (w−1)Ff + Gg. Every repair is a literal integer equation in the log. Counters of the original run: 31 733 913 retained states, 61 246 317 skipped insertions, 18 side states, 156 repair states, 21 residual values, 0 missing after repair. An independently written implementation reproduces all counters and repairs. A third, simpler search was written by a ChatGPT-based agent as part of a referee check (`supplement/R8-check.cpp`, SHA-256 fb1c5b5e77d3e3429b568353550d57fba1e4b6f746d19e491a0a07105640693a, Appendix B). It keeps at most 16 first coordinates per second coordinate G ≤ N, applies T₁ and T₂, multiplies by every retained state with second coordinate between 2 and 256 as a side state, records the terminal values (w − 1)F + G for all four weights, and closes under products. It was compiled and run by a separate Claude session (not the one that wrote this text) and reaches every value in [1, N] with no repairs (25 415 446 states, 3 020 side states, 0 missing; a few seconds). Since every transition only combines states that represent admissible forests, truncation can only lose witnesses, never create a false one. Example: the state (1642, 2109) is reached from (1,1) by T₁, ×(1,2), ×(1,2), T₁, ×(2,3), ×(2,3), T₂, T₁, T₂, ×(1,2), T₁, and a terminal root of weight 15 gives 14·1642 + 2109 = 25 097.

### 4.2. R4 and R7: prime ladders, k ∈ [1 621 132, 113 341 017 633]

Use R2 and R3 (Proposition 2.5) with p = 6a + 1 and q = 4b + 1 in [X, 1.5X], and put R = a + b. For R in an interval [U, V], a *seed* is an ordered pair of primes (p, q) in [X, 1.5X] with a + b = R.

**Lemma 4.3.** Let X > 17, and suppose that every R ∈ [U, V] has more than three seeds. Then for every R ∈ [U, V] and every prime t ≡ 1 (mod 3) with 1.5X < t ≤ P < X² + 1 there is a seed (p, q) of R such that p, q, t are distinct and no one of them divides another's predecessor.

*Proof.* Distinct odd primes p, q ∈ [X, 1.5X] satisfy p ∤ q − 1 (if p | q − 1 then 2p | q − 1, but 2p > q − 1). The prime t > 1.5X divides neither predecessor. Since t − 1 < X², at most one prime r ≥ X divides t − 1; for fixed R, at most one seed has p = r and at most one has q = r (a + b = R determines the other coordinate), and at most one seed has p = q (then 3a = 2b, so a = 2R/5). So at most three seeds of R are spoiled, and any remaining one has p, q, t distinct primes > 17 with no cross-divisibility; moreover p ≡ 1 (mod 3) and q ≡ 1 (mod 4) by construction and t ≡ 1 (mod 3) by hypothesis, as Proposition 2.5 requires. (The congruence on t is a hypothesis: a prime t in the range need not satisfy it, e.g. t = 150 011 ≡ 2 (mod 3) for R4. The chains below use only t ≡ 1 (mod 6).) ∎

For t ≡ 6c + 1 (mod 48), c = 0, …, 7, choose a chain of primes in that progression. For each t, R2 realizes every term of the progression 1039 + 16R + 17(t−1)/3, R ∈ [U, V], all in the residue class 15 + 2c (mod 16). Consecutive chain primes at distance ≤ 48h shift the start by ≤ 17h steps of 16, so if 17h ≤ V − U + 1 there is no gap. With [L_c, H_c] the extreme endpoints of chain c, R2 covers the odd classes and R3 (shift −9) the even classes, and the common interval

  [max_c L_c − 15, min_c H_c + 6]

is covered (an odd k there satisfies L_c − 16 < k < H_c + 16 in its class; similarly for k + 9 when k is even).

**R4.** X = 10⁵, [U, V] = [48 000, 56 000], P = 10⁹, h = 470. The minimum seed count is 216. Eight chains with 358 436 primes, maximum gap 22 560, max L_c = 1 621 147, min H_c = 5 667 560 487, giving [1 621 132, 5 667 560 493].

**R7.** X = 10⁶, [U, V] = [480 000, 560 000], P = 2·10¹⁰, h = 4700. The seed histogram computed directly and by NTT agree in all 80 001 entries (minimum 1629, at R = 480 008). Eight chains with 710 091 rows, maximum gap 225 600, max L_c = 16 182 399, min H_c = 113 341 017 627, giving [16 182 384, 113 341 017 633]. The chain file (9 547 014 bytes) has SHA-256 1fcf0081ff3ccb01d6ce7cfb0bccd2ce04b1a394eda1fac019cb7995700c9e7b.

Primality in R4 (all primes below 10⁹) is decided by the strong probable-prime test to the bases 2, 7, 61, which has no pseudoprime below 4 759 123 141 [Ja], and cross-checked by a segmented sieve of Eratosthenes. Primality in R7 (all primes below 2·10¹⁰) is decided by the strong test to the first seven prime bases 2, 3, 5, 7, 11, 13, 17, which has no pseudoprime below 341 550 071 728 321 [Ja], with 128-bit modular products. (The bases 2, 7, 61 may not be reused for R7: 4 759 123 141 = 48 781 · 97 561 is ≡ 1 (mod 6) and lies in the R7 range.) Both audits were re-run in a separate environment with identical outputs, and an independent recomputation with the bases 2, 3, 5, 7, 11 (no pseudoprime below 2 152 302 898 747 [Ja]) reproduced all sixteen chain endpoints and row counts.

The intervals join: 1 621 131 + 1 = 1 621 132, and 16 182 384 ≤ 5 667 560 493, so [1, 113 341 017 633] is covered.

## 5. The finite bridge, k ∈ [71 036 188 131, 2 040 005 559 820 223 545 014 963]

### 5.1. Reduction and the seed

Write y = k − 9410 and R = 2a₂ + a₃. By Theorem 3.2 it suffices to write

  y = 38R + 323a₁ + 136a₄ + 68a₅

with admissible primes. Fix X = 3·10⁸, U = 1.47·10⁸, V = 2.13·10⁸, and take p₂ = 6a₂+1 ∈ [X, 1.69X] and p₃ = 12a₃+1 ∈ [1.70X, 1.99X]. These ranges are disjoint and their ratio is below 2, so p₂ ≠ p₃ and neither divides the other's predecessor. For fixed R distinct base pairs share no prime. The seed count (number of base pairs for each R) is a convolution of the indicator arrays of admissible a₂, a₃ after an index shift: here a₂ ∈ [50 000 000, 84 499 999] and a₃ ∈ [42 500 000, 49 749 999], the indicator of a₂ is placed at index 2(a₂ − 50 000 000) and that of a₃ at index a₃ − 42 500 000, and the number of base pairs with 2a₂ + a₃ = R is the coefficient at index R − 142 500 000 of the product. (With the plain indices one would count a₂ + a₃ instead.) The largest index sum is 76 249 997 and every coefficient is at most 7 250 000, so a cyclic convolution of length above 76 249 997 modulo any prime above 7 250 000 gives the counts exactly. An exact integer NTT shows that **every** R ∈ [U, V] has at least 44 956 base pairs (minimum at R = 147 003 607). The output, 66 000 001 little-endian u32 values (264 000 004 bytes), has SHA-256 635fb5c4b08f71d7042c4f9d7045a5f2bd0f6a2fb5093f650aa49ac6a4f23854, and was reproduced by a second implementation with a different modulus and by an independent sieve-plus-FFT computation.

### 5.2. Later actors and robust clusters

The later actors p₁, p₄, p₅ are taken in [2X, P_i] with P₁ = 2·10¹², P₄ = 6.8·10¹⁷, P₅ = 1.2·10²³ (all < X³). After they are fixed, at most 5 base primes can divide one of their predecessors (P₁ < X², P₄, P₅ < X³), and no later actor divides a base predecessor or equals a base prime. Since base pairs at fixed R are disjoint, at most 5 of the ≥ 44 956 pairs are spoiled.

Each later actor is chosen from a *cluster*: a set of distinct primes in one arithmetic progression, of diameter < X, inside [2X, P_i]. Against one already fixed actor q ≥ 2X, at most one member equals q, at most one is ≡ 1 (mod q) (cluster width), and at most two divide q − 1 (three distinct primes ≥ 2X have product > X³). So at most B = 4 members are forbidden. Choose backwards: p₅ from a nonempty cluster, p₄ from a cluster of ≥ 5 avoiding p₅, p₁ from a cluster of ≥ 9 avoiding both, then the base pair.

**Lemma 5.1 (robust propagation).** Let c > 0. Suppose the earlier stages cover all integers in a residue class r mod 38 throughout [L, H]. Let the new actor p = ma + 1 range over a cluster on which c·a mod 38 is constant, equal to s. Then every integer z ≡ r + s (mod 38) in the band [L + c·max(a), H + c·min(a)] satisfies L ≤ z − c·a ≤ H and z − c·a ≡ r (mod 38) for every member a of the cluster, so z has a predecessor for every member.

A *lane* is a sequence of clusters with the same earlier class r and the same shift s, ordered so that min(a) and max(a) are both nondecreasing. If consecutive clusters of a lane satisfy c(max(a_next) − min(a_old)) ≤ H − L − 76, consecutive bands overlap by at least 76 > 38, so after rounding the endpoints to the class r + s the union of the bands of the lane contains every integer of that class from the first left end to the last right end. Across lanes with the same target class, the common range runs from the largest first left end to the smallest last right end. ∎

The ordering is needed only for this inequality; for an arbitrary sequence of clusters the inequality bounds only the difference between the old right end and the new left end, and does not make the bands overlap. The checkers of §5.3 do not rely on the ordering: they round every band to its class and merge all bands as exact integer intervals.

The construction starts from 38R, which covers class 0 mod 38 on [38U, 38V].

| stage | actor | coefficient c | lanes | cluster size | classes mod 38 |
|---|---|---:|---|---:|---:|
| 1 | p₁ = 4a₁+1 | 323 | p₁ ≡ 1, 5 (mod 8) | 9 | 2 |
| 2 | p₄ = 12a₄+1 | 136 | a₄ mod 19 ∈ {0,1,2,3,4} | 5 | 10 |
| 3 | p₅ = 4a₅+1 | 68 | a₅ mod 19 ∈ {0,1,10,11} | 1 | 38 |

Stage 1 gives classes 0 and 19 (323a₁ ≡ 0 or 19 mod 38 by parity). Stage 2 adds five even shifts. Stage 3 completes all classes: mod 19, 136/68 = 2 and 2·{0,…,4} + {0,1,10,11} contains every residue mod 19; the 19-shift of stage 1 supplies the other parity.

### 5.3. The certificate

The production run (26 December 2026) uses the parameters above. It consists of 1397 gzip chunks (171 352 278 bytes) in 11 lanes, with 3 410 948 primes, each with a recursive Pocklington certificate (20 206 025 proof nodes in total).

| stage | lower bound on y | upper bound on y | prime witnesses |
|---|---:|---:|---:|
| 1 | 54 036 062 985 | 161 506 493 353 797 | 1 158 786 |
| 2 | 60 836 151 385 | 7 706 771 649 447 389 981 | 1 193 350 |
| 3 | 71 036 178 721 | 2 040 005 559 820 223 545 005 553 | 1 058 812 |

Two independently written checkers verified the complete output: the original checker (JavaScript, SHA-256 04ea7236…3843353) and an independently authored checker (Python, SHA-256 260d0cde…fdc8), which recomputes the seed, checks every Pocklington node, the cluster geometry (progression membership, bounds, diameter, cardinality), every band overlap, the residue propagation and both endpoints. Both report PASS with the same final range. Adding 9410 gives k ∈ [71 036 188 131, 2 040 005 559 820 223 545 014 963].

The checker does not trust the generator: every prime is certified by its Pocklington tree, and every overlap is recomputed from the certified primes.

**Integrity of the data.** Each lane is a directory with a `config.json` (X, m, c, M, the residue r, the cap P_i and the cluster size) and chunks `chunk_00000000.jsonl.gz`, `chunk_00000001.jsonl.gz`, …, numbered consecutively from 0. The first line of each chunk is a header with its index, the SHA-256 of `config.json`, and the SHA-256 of the raw bytes of the previous chunk (64 zeros for chunk 0); each further line is one cluster, a list of primes with their Pocklington certificates. Both checkers verify the numbering and every header. Hence the SHA-256 of the last chunk of a lane authenticates every chunk of that lane, and the eleven final digests in Appendix B authenticate the whole certificate. The SHA-256 of all 1397 chunks (171 352 278 bytes in total) are listed in `manifests/f5-input-chunks-SHA256SUMS.txt` of the published bundle.

**Re-running the check.** With the run directory `RUN` (holding `global_config.json` and `stage1/lane1`, …, `stage3/lane45`), the commands are `node ladder_verify.js RUN` and `python3 -I verify_ladder_indep.py RUN --pocklington` (Python 3 with NumPy; the second recomputes the seed from scratch unless `--seed-file` is given). On 8 CPU cores the two checks took about 3 minutes and 2.5 minutes. Both print the verdict, the number of certified primes and the final interval of y + 9410.

Independently of the certificate files, a referee check (by a ChatGPT-based agent) built its own clusters with the same parameters, proved its primes with the strong test to the first twelve prime bases (no pseudoprime below 3.18·10²³ [SW]), and reproduced the same three stage intervals, 1 426 236 clusters and 3 410 948 primes. This confirms the numerical covering; it does not confirm that the certificate files are byte-for-byte those of the production run.

## 6. The analytic tail, k ≥ 2·10²⁴

### 6.1. Statement

**Theorem 6.1.** For every integer k ≥ 2·10²⁴, with N = 12(k − 9410) + 1499, there are distinct primes p₁, …, p₅ > 19 with p₁ ≡ p₅ ≡ 1 (mod 4), p₂ ≡ 1 (mod 6), p₃ ≡ p₄ ≡ 1 (mod 12), p_i ∤ p_j − 1 for i ≠ j, and

  969p₁ + 152p₂ + 38p₃ + 136p₄ + 204p₅ = N.

Writing p_i = m_i a_i + 1 with m = (4, 6, 12, 12, 4), the equation becomes 12(323a₁ + 76a₂ + 38a₃ + 136a₄ + 68a₅) + 1499 = N, since 969 + 152 + 38 + 136 + 204 = 1499 and 969·4 = 12·323, 152·6 = 12·76, 38·12 = 12·38, 136·12 = 12·136, 204·4 = 12·68. So Theorem 3.2 gives f(n) = k for an odd n. This is a five-variable linear problem with fixed coefficients, solved by the circle method; it is not Goldbach's conjecture, and it uses zeros of L-functions only within the finite verification [Pl].

### 6.2. Outline of the proof

The full proof is Appendix A; here we give its structure. Put c = (969, 152, 38, 136, 204), w = (0.12, 0.07, 0.25, 0.25, 0.07) and X_i = w_iN/c_i. Weight the variables by smooth functions η_i (η_i = s := b ∗_M h₂ for i = 1, 2, 5, where h₂ is the weight called η₂ in §1.3, and η_i = b, b(t) = t²e^{−t²/2}, for i = 3, 4) and put S_i(β) = Σ_{n ≡ 1 (mod m_i)} Λ(n)η_i(n/X_i)e(nβ). The weighted number of solutions is W(N) = ∫₀¹ e(−Nα)∏S_i(c_iα) dα. We show that W(N) minus the weight of the inadmissible tuples is positive. The steps, with the constants of the certificates, are:

| step | estimate | source | program | appendix |
|---|---|---|---|---|
| main term | 𝔖 > 0.09264, J > 1.54; M = 0.09264·1.54·L₁⁵∏X_i/N | exact local factors; real-space lower bound for J | `r12_major_lean_sums.py`, `j_lower_certificate.py` | A.1 |
| major arcs | on 11 566 560 arcs \|α − A/Q\| ≤ 30/N, normalized errors ≤ (6.0, 8.8, 2.50, 3.40, 8.6)·10⁻⁶; product error < 0.006072M, missing series < 6·10⁻⁷M | [TG, `prop_9_3_2`] with T₀ = 500, conductors ≤ 36 720 | `r12_major_lean_bound.py`, `r12_major_lean_sums.py` | A.2 |
| L² factors | ∫\|S_j\|² ≤ (X_jB₂/4)(log X_j + 0.4) for j = 3, 4; major-arc part ≥ 6.6, 6.2; minor/M ≤ Kε₁ε₂ε₅√((log X₃ + 0.4 − 6.6)(log X₄ + 0.4 − 6.2)), K < 213.221 | Parseval and [BMOR, Thm. 1.1] | `r12_major_lean_sums.py` | A.3 |
| pointwise bounds | the small-q and large-q bounds; Tool-1 cap 0.032 | [TG, `theorem_3_1_1`] (constant 0.8764), [TG, `prop_9_3_2`] with T₀ = 10⁸/d | `r12_major_lean_bound.py` | A.4 |
| minor arcs, 2·10²⁴ ≤ k ≤ 3·10³⁵ | minor/M < 0.962411 | A.3 and A.4 on an interval mesh | `r12_finite_interval_lean_certificate.py` | A.5 |
| minor arcs, k ≥ 2·10³⁵ | minor/M < 0.918569682 + 0.056449558 < 0.975020 | [TG, `cor_12_2_5`] (constant 2), a monotone envelope in the approximation height | `r12_large_range_cor1225.py`, `r12_envelope_derivatives.py` | A.6 |
| bad tuples | < 4·10⁻⁵M; Fourier tails < 10⁻¹²M | elementary bounds | `r12_bad_certificate.py` | A.7 |

All non-minor errors are < 0.012M, and 1 − 0.962411 − 0.012 > 0, 1 − 0.975020 − 0.012 > 0, so the weighted count of admissible tuples, W(N) minus the weight of the bad tuples, is positive (A.8). The programs use exact rational arithmetic or outward-rounded interval arithmetic; the driver `run_all_final.py` runs all seven and checks their final inequalities (Appendix B).

The proof avoids two pitfalls that are easy to fall into here. First, the minor-arc bounds use the corrected constants of [TG] (0.8764 and 2), not those printed in [He] (§1.3). Second, in the infinite range the approximation height is controlled simultaneously at every scale X_iv of the Mellin average (the function r(α) of A.6), instead of fixing one Dirichlet approximation at scale X_i.

### 6.3. The finite GRH input

Only zeros of L-functions of conductor ≤ 4·10⁵ up to heights covered by Platt's verification are used, in the following places: the major arcs (T₀ = 500, conductor ≤ 36 720), the Tool-1 cap (T₀ = 10⁸/d for primitive conductor d), and, through [TG], the bound of Ramaré for Σμ(n)/n and the explicit bounds for ψ(x) and for Σ_{n≤x, n not prime} Λ(n) that [TG] derives from [Pl]. The L² bound of step 3 uses [BMOR] rather than zeros, and this is the reason the argument needs no zeros above Platt's heights (see §7.3).

## 7. Proof of Theorem 1, and the formalization

### 7.1. Joining the ranges

By §4, every k ∈ [1, 113 341 017 633] is a value f(n) with n odd. By §5 and Theorem 3.2, so is every k ∈ [71 036 188 131, 2 040 005 559 820 223 545 014 963]; this overlaps the previous range (71 036 188 131 ≤ 113 341 017 634) and reaches beyond 2·10²⁴ − 1. By §6 and Theorem 3.2, so is every k ≥ 2·10²⁴. All orders constructed are odd. This proves Theorem 1. ∎

### 7.2. The Lean formalization

The formal statement (`Kourovka1599.OriginalStatement`) is

  ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ gnu n = k,

where `GroupTable n` is a multiplication, identity and inversion on `Fin n` satisfying the left group axioms, `IsIso` is a bijection preserving the multiplication, and `gnu n = Nat.card (GroupClasses n)` for the quotient by `IsIso`. As a check of the definition, `gnu (p ^ 3) = 5` is proved for every prime p (`P3Count.lean`, using the classification of groups of order p³ by Li Xiang, vendored under Apache 2.0).

The formal proof follows the paper, with these differences:
- Two theorems are exported: `original_closed_candidate : OriginalStatement`, the statement of the problem, and `oddOrder_closed_candidate : OddOrderStatement`, which also asks that n be odd. The second is the same case split as `original_of_actual_ranges` without its last step `oddOrder_implies_original`; both use exactly the same imported results.
- The low ranges are formalized with the trimmed intervals [1, 1 621 131] (R8), [1 621 132, 16 214 113] (R4) and [16 182 384, 71 036 606 203] (R7); they still overlap each other and the bridge.
- In Lemma 2.1 the Sylow-normality step uses a direct count, which needs the extra congruences of §2.2.
- The analytic part uses six interfaces (major arcs, the nonprime part of ψ, ψ itself, the pointwise minor-arc bound, the totient input and the large sieve), each instantiated by a theorem of [TG].

The assembled theorem `Kourovka1599.original_closed_candidate : OriginalStatement` is checked by the Lean kernel at `takumi-SDVT/math-physics-proofs@f9409df4a82f` with Lean 4.35.0 and Mathlib 56a00585. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, no custom axioms, no `native_decide`. The analytic part enters as `r12_analytic_unconditional : Kourovka1599.AnalyticStatement` (module `R12AnalyticUpstreamV2`), which feeds the six interfaces of §7.2 with theorems of [TG] and [GRH] through adapter modules; on its own it also uses only these three axioms. The GRH formalization enters as the imported theorem `New.grh`, so GRH is not an additional axiom of the final declaration. The transcript of the final run is given in the status section at the start of the paper.

### 7.3. GRH, Platt, and BMOR

[TG] states its estimates under the hypothesis `PlattGRH`, which is the finite verification [Pl]. In the Lean proof there is one place where the formal interface quantifies over all heights T₀: the weighted L² bound (step 3 of §6.2), which the formalization derives from [TG, `prop_9_3_2`] with T₀ = 300·max(1, (log X + 0.347)/54). For q = 12, Platt's height 10⁸/12 ≈ 8.33·10⁶ covers this exactly when log X ≤ 1 499 999. For larger X the formalization uses zeros above Platt's height, which it obtains from the GRH formalization [GRH].

The human-readable proof in this paper does not need this: step 3 uses [BMOR, Thm 1.1] instead, and every other use of zeros stays within [Pl] (§6.3). So the mathematical argument of §6 depends on [Pl] and [BMOR] and not on GRH. BMOR's own proof uses [Pl] together with explicit zero-free regions (Kadiri, McCurley) and zero-counting estimates (Trudgian); it is therefore an additional published input, not a consequence of [Pl].

A formal version with exactly these inputs would state `PlattGRH → BMOR12 → OriginalStatement`, where `BMOR12` is the single inequality |ψ(u; 12, 1) − u/4| ≤ u/(840 log u) for u ≥ 8·10⁹. It requires replacing the formal L² lemma by the partial-summation argument of Appendix A.3 and restricting the major-arc interface to T₀ ≤ 500 and conductor ≤ 36 720; this has not been done yet.

## References

Entries marked † were checked against the original source for this version (BMOR, KN by us; Pl, He, TG, GRH, CDO, DJ, Ka through a literature check whose key points were re-read in the sources); the others are taken from the project's citation ledger and still need a final check (see `CHECKLIST.md`).

- [BMOR]† M. A. Bennett, G. Martin, K. O'Bryant, A. Rechnitzer, *Explicit bounds for primes in arithmetic progressions*, Illinois J. Math. 62 (2018), 427–532, arXiv:1802.00085 (Theorem 1.1, (1.10), (1.11)).
- [BNV] S. R. Blackburn, P. M. Neumann, G. Venkataraman, *Enumeration of Finite Groups*, Cambridge Tracts in Mathematics 173, Cambridge University Press, 2007, DOI 10.1017/CBO9780511542756 (§21.6).
- [CDO] J. H. Conway, H. Dietrich, E. A. O'Brien, *Counting groups: gnus, moas and other exotica*, Math. Intelligencer 30 (2008), no. 2, 6–15, DOI 10.1007/BF02985731 (§8, Conjecture 8.1; §9, Theorem 9.1, Corollary 9.2).
- [Con] K. Conrad, *Subgroup series I*, expository notes, Theorem B.1 (Schur–Zassenhaus).
- [DEP] H. Dietrich, B. Eick, X. Pan, *Groups whose orders factorise into at most four primes*, J. Symbolic Comput. 108 (2022), 23–40, DOI 10.1016/j.jsc.2021.04.005.
- [DJ] H. Dietrich, D. Jefferies, *The number of groups of cubefree order*, arXiv:2608.18815 (2026).
- [Ei] B. Eick, *Enumeration of groups whose order factorises in at most 4 primes*, arXiv:1702.02616 (Theorems 1, 2, 6(a), 8, 11, 13; Remark 5).
- [EM] B. Eick, T. Moede, *The enumeration of groups of order pⁿq for n ≤ 5*, J. Algebra 507 (2018), 571–591, DOI 10.1016/j.jalgebra.2018.03.005 (Theorems 1–4, 6, 10, 14; Lemma 9).
- [GRH] L. Sernau (repository), *grh-lean*, compact edition (`grh-compact`), commit 72fead102f663d5c7a407964a13dc0cf9d977207, https://github.com/lsernau/grh-lean. According to its README, the proof is Levent Alpöge's, with Claude, and the Lean text of the compact edition was written by Claude; it has passed machine checks only and has not been read through by a mathematician.
- [He] H. A. Helfgott, *The ternary Goldbach problem*, arXiv:1501.05438v2 (2015) (Prop. 9.3.2, Thm. 3.1.1, Cor. 12.2.5, Cor. 7.1.3, Thm. 7.1.4, Prop. 7.1.5, (2.21), (2.22), (14.7)). [TG] follows this version and corrects some of its constants (§1.3).
- [Hul] A. Hulpke, *Notes on Computational Group Theory*, Theorem IV.34 (Burnside basis theorem).
- [Ja] G. Jaeschke, *On strong pseudoprimes to several bases*, Math. Comp. 61 (1993), 915–926.
- [SW] J. Sorenson and J. Webster, *Strong pseudoprimes to twelve prime bases*, Math. Comp. 86 (2017), 985–1003.
- [Ka] S. Kanungo, *Classifying groups of certain orders*, arXiv:2606.25230v1 (2026).
- [KN]† E. I. Khukhro, V. D. Mazurov (eds.), *Unsolved Problems in Group Theory. The Kourovka Notebook*, No. 21, arXiv:1401.0300v52 (14 Dec 2026), Problem 15.99 (W. J. Shi).
- [NZ] K. Nejabati Zenouz, *Skew braces and Hopf–Galois structures of Heisenberg type*, J. Algebra (2019), DOI 10.1016/j.jalgebra.2019.01.012, arXiv:1804.01360 (Proposition 3.1).
- [Pl] D. J. Platt, *Numerical computations concerning the GRH*, Math. Comp. 85 (2016), 3009–3027, arXiv:1305.3087 (Theorem 7.1 of the arXiv version; Theorem 9.1 in the author's accepted manuscript).
- [RS] J. B. Rosser, L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94 (Theorem 15).
- [SOT] GAP package SOTGrps, commit 580b3180dd5f1b211da3f778c52038998c489911, `gap/p3q.gi`, `gap/p4q.gi`.
- [TG] calr3/ternary-goldbach, commit 2301f04178cba29cd64c60633b0798bb71319612, https://github.com/calr3/ternary-goldbach (`TernaryGoldbach/MajorArcs/Prop932.lean`, `MinorArcs/PointwiseBound.lean`, `MinorArcs/LargeSieveProof.lean`, `HYPOTHESES.md`), Apache License 2.0.
- [Wei] G. M. Wei, Southeast Asian Bull. Math. 22, no. 1 (1998), 93–102 (cited as in [K, Problem 15.99]).
- [PC] B. Mehta, *PrimeCert* (kernel-checked primality certificates in Lean 4), commit 5c55752a2fcdf49b8d67f93484414d5f79231295, https://github.com/b-mehta/PrimeCert, MIT License.
- [P3] Li Xiang, *p3group* (Lean 4 classification of groups of order p³), commit 822647a71aedace398cb886eb9a6b7993096e53b, https://github.com/lixiang90/p3group, Apache License 2.0; described in arXiv 2606.26141. One line of `P3Group/AbelianCase.lean` is changed for the pinned Mathlib.
## Appendix A. The analytic estimates in detail

This appendix gives the proof of Theorem 6.1 step by step. Every constant is the one used in the certificate programs of Appendix B (directory `R12b/FINAL/`); nothing here changes a constant. For each estimate we say what it is derived from and which program checks the numerical part. The earlier compressed text of this proof is the file `R12b/FINAL/R12b-consolidated-proof.md` (Appendix B.2); this appendix replaces it as the reference. Items that a referee should check with particular care are collected in A.9.

### A.0. Notation and the weighted count

Throughout, k ≥ 2·10²⁴ and N = 12(k − 9410) + 1499, so N ≥ N_min := 12(2·10²⁴ − 9410) + 1499. We write

 c = (c₁, …, c₅) = (969, 152, 38, 136, 204), m = (m₁, …, m₅) = (4, 6, 12, 12, 4), w = (0.12, 0.07, 0.25, 0.25, 0.07),

X_i = w_i N/c_i, e(t) = exp(2πit), and Λ for the von Mangoldt function. Note Σ w_i = 0.76.

*Weights.* b(t) = t² e^{−t²/2} for t > 0 and b(t) = 0 for t ≤ 0. h₂ = (2·1_{[1/2,1]}) ∗_M (2·1_{[1/2,1]}), where (f ∗_M g)(t) = ∫ f(u) g(t/u) du/u; explicitly h₂(t) = 4 max(log 2 − |log 2t|, 0), supported on [1/4, 1], with ∫h₂ = 1 and max h₂ = 4 log 2. (This is the weight written η₂ in [TG] and in §1.3; we call it h₂ here because η₂ below denotes the weight of the second variable, which is s.) s = b ∗_M h₂. Then

 L₁ := ∫ b = ∫ s = √(π/2) = 1.25331…, B₂ := ∫ b² = 3√π/8 = 0.66467….

We use η_i = s for i = 1, 2, 5 and η_i = b for i = 3, 4.

*Sums.* S_i(β) = Σ_{n ≡ 1 (mod m_i)} Λ(n) η_i(n/X_i) e(nβ). The weighted count of solutions of Σ c_i n_i = N with n_i ≡ 1 (mod m_i), counted with weight ∏ Λ(n_i) η_i(n_i/X_i), is

 W(N) = ∫₀¹ e(−Nα) ∏_{i=1}^{5} S_i(c_i α) dα.

Tuples in which every n_i is a prime p_i > 19, the p_i are distinct and p_i ∤ p_j − 1 for i ≠ j are the *admissible* tuples of Theorem 6.1; the others are *bad* (A.8). We show W(N) − (bad part) > 0.

*Fourier transforms.* f̂(y) = ∫ f(t) e(−ty) dt. Three integrations by parts give |b̂(y)| ≤ L₁ min(1, 0.026/|y|³): b″(t) = e^{−t²/2}(t⁴ − 5t² + 2), b‴(t) = e^{−t²/2}(−t⁵ + 9t³ − 12t), the positive zeros of b‴ are s_± = √((9 ± √33)/2), so ∫|b‴| = 2 + 2(b″(s₊) − b″(s₋)) < 6.07, and the boundary term b″(0) = 2 enters once; (2 + 6.07)/(2π)³ < 0.026·L₁. Since ∫ h₂(u) u^{−3} du = 9, also |ŝ(y)| ≤ L₁ min(1, 0.234/|y|³).

### A.1. The main term

For a modulus Q and A mod Q with (A, Q) = 1, put q_i = Q/gcd(Q, c_i), d_i = lcm(m_i, q_i) and

 C_i(A, Q) = φ(d_i)⁻¹ Σ_{r mod d_i, (r, d_i) = 1, r ≡ 1 (mod m_i)} e(c_i A r/Q).

By the Chinese remainder theorem C_i factors over primes p | d_i: if p | m_i, the factor is 0 when v_p(q_i) > v_p(m_i) and has absolute value 1/φ(p^{v_p(m_i)}) otherwise; if p ∤ m_i, the factor is 0 when v_p(q_i) ≥ 2 and has absolute value 1/(p − 1) when v_p(q_i) = 1. (So for p ∤ m_i the condition for a nonzero factor is v_p(q_i) ≤ 1, not v_p(q_i) = 0.)

*Singular series.* 𝔖 = Σ_Q Σ*_{A mod Q} e(−NA/Q) ∏_i C_i(A, Q) is an Euler product of local densities. The primes dividing some c_i are 2, 3, 17, 19 (969 = 3·17·19, 152 = 2³·19, 38 = 2·19, 136 = 2³·17, 204 = 2²·3·17).
- At p = 2 and p = 3 the factors, which include the densities of the progressions n_i ≡ 1 (mod m_i), are 1/4 and 3/8 (using N ≡ 1499 ≡ 11 (mod 12)).
- At p = 17 the coefficients 969, 136, 204 vanish mod 17 and 152 ≡ 16, 38 ≡ 4 do not; at p = 19 the coefficients 969, 152, 38 vanish and 136 ≡ 3, 204 ≡ 14 do not. With two active unit variables, the congruence a n + b n′ ≡ N (mod p) has p − 1 unit solutions if N ≡ 0 and p − 2 otherwise, so the local factor is p/(p − 1) or p(p − 2)/(p − 1)²; in either case it is ≥ 255/256 (p = 17) and ≥ 323/324 (p = 19), and ≤ 17/16, 19/18.
- At every other prime p ≥ 5 all five coefficients are units mod p, and the local factor is 1 + Σ_{a ≢ 0} e(−aN/p) ∏_i (−1/(p − 1)), which lies in [1 − (p − 1)^{−4}, 1 + (p − 1)^{−4}].

Hence 𝔖 ≥ (3/32)(255/256)(323/324) ∏_{5 ≤ p ≤ 1000, p ≠ 17, 19} (1 − (p − 1)^{−4}) · (1 − 1/(3·999³)) > 0.09264 (the computed value is 0.0926457696…), where the last factor bounds the tail: for p > 1000 we have p − 1 ≥ 1000, so ∏_{p > 1000}(1 − (p−1)^{−4}) ≥ 1 − Σ_{n ≥ 1000} n^{−4} ≥ 1 − ∫_{999}^∞ t^{−4} dt = 1 − 1/(3·999³). (Comparing with Σ_{n ≥ 999} n^{−4} would not do, since that sum exceeds 1/(3·999³).) The progression densities at 2 and 3 are taken out once before the product is formed, so the Euler product uses multiplicativity only for the remaining factors. The same factors with + give an upper bound for the absolutely convergent series Σ_Q φ(Q)∏|C_i(Q)| (|C_i| depends only on Q). *Program:* `r12_major_lean_sums.py` (exact rational arithmetic).

*Singular integral.* J = ∫_ℝ e(−y) ∏_i [η̂_i(w_i y)/L₁]‾ dy = (g₁ ∗ ⋯ ∗ g₅)(1) with g_i(t) = η_i(t/w_i)/(w_i L₁), i.e. the density at 1 of Σ w_i T_i, where the T_i are independent with densities η_i/L₁. A lower bound J > 1.54 is computed in real space, with step functions below each g_i: mesh h = 1/2000 in t, 300 bins in u ∈ [1/4, 1] for the Mellin average defining s (with exact weights from the antiderivative F(u) = 2 log²(4u) for u ≤ 1/2 and F(u) = 4 log² 2 − 2 log² u for u ≥ 1/2 of h₂(u)/u), the minimum of the unimodal b over each box taken at an endpoint, L₁ replaced by the upper value 1.253315, all values rounded down after a padding of 10^{−25}, and the five step functions convolved exactly in integers. The value at 1 of the convolution of five step functions of width h has the coefficients h⁴(1, 11, 11, 1)/24 at the four nearest grid points. The result is J ≥ 1.54255122073246…. *Program:* `j_lower_certificate.py` (Decimal, 50 digits; exact integer convolution).

*Main term.* With L₁⁵∏X_i/N the natural scale, we use

 M := 0.09264 · 1.54 · L₁⁵ ∏_i X_i / N

as a lower bound for the main term; all errors below are given as multiples of M.

### A.2. Major arcs

*From progressions to exponential sums.* For i = 1, 2, 5 put s_i = 4, 3, 4. On odd n, 1_{n ≡ 1 (4)} = 1/2 + e(n/4)/(4i) − e(3n/4)/(4i), and 1_{n ≡ 1 (6)} = 1_{n ≡ 1 (3)} is a combination of e(bn/3), b = 0, 1, 2, with coefficients of absolute value 1/3; 1_{n ≡ 1 (12)} combines both. In each case the coefficients have ℓ¹ norm 1. So S_i(c_i α) is a combination, with ℓ¹ norm of coefficients 1, of the sums Σ_{n odd} Λ(n)η_i(n/X_i)e(nφ) at the *shifted phases* φ = c_i α + b/s_i; the even n (powers of 2) are treated separately and contribute < 10^{−18} after normalization.

*The arcs.* Let 𝒟 = {Q : min_i Q/gcd(Q, c_i s_i) ≤ 90}, the product taken over i = 1, 2, 5 (c_i s_i = 3876, 456, 816). The major arcs are |α − A/Q| ≤ 30/N with Q ∈ 𝒟 and (A, Q) = 1. Exact enumeration gives 1484 values of Q, the largest 348 840, and 11 566 560 arcs; they are disjoint (two such rationals differ by at least 1/(QQ′) > 60/N). On an arc write α = A/Q + y/N, |y| ≤ 30; then c_i α = c_i A/Q + c_i y/N = c_i A/Q + w_i y/X_i, so at scale X_i the twist is δ_i = w_i y, with |δ_i| ≤ 30 w_i ≤ 7.5. The largest modulus d_i = lcm(m_i, q_i) occurring is (1440, 9180, 36 720, 20 292, 6764) for i = 1, …, 5.

*The input from [TG].* For a primitive character χ of conductor q and a real δ, [TG, `prop_9_3_2`] bounds the difference between Σ_n Λ(n) χ(n) e(δn/x) b(n/x) and its main term (x·b̂(−δ) for the trivial character, 0 otherwise) by an explicit error `err932N`(q, T₀, δ, x), for x ≥ 1, provided L(s, χ) satisfies GRH up to height T₀ with T₀ ≥ max(10π|δ|, 50). Its error terms are assembled from `Explicit/ZeroSumBound.lean` (E₀, E₁, E₂), `Explicit/ExplicitBound.lean` (V) and `Explicit/ZeroSums.lean`; for q = 1 the zeta analogues are used, and BP_{z2} ≤ BP(1, t)/2, κ ≤ 11 and V_z is dominated by the same expression with D_N + 37 ≤ 237, which holds for all q ≤ 300 000. (This is the corrected replacement of [He, Prop. 9.3.2] in [TG]; no inflation of an older primitive-character bound is used.) We take T₀ = 500. This is admissible: 500 ≥ 10π·7.5, and every primitive conductor d ≤ d_i ≤ 36 720 has Platt height ≥ 10⁸/d > 2700 > 500.

*Reduction to primitive characters.* Expanding the additive phase c_i A/Q and the progression n ≡ 1 (mod m_i) into Dirichlet characters mod d_i, the ℓ¹ norm of the character coefficients is at most √(φ(d_i)/φ(m_i)) ≤ √d_i (Parseval and Cauchy–Schwarz). Passing from induced to primitive characters and removing prime powers changes only the terms n = p^a with p | d_i, by at most 20 log p per such prime (unnormalized): for any Y > 0, Σ_{a ≥ 1} b(p^a/Y) ≤ 2/e + ∫b(t)dt/(t log p) ≤ 2/e + 1/log 2 (on the logarithmic axis a unimodal function is summed against its integral and its maximum), and for s the same sum is at most 4 log² 2 times larger. After the multiplier √d_i this is absorbed in an extra 10^{−12} of the normalized error, since (1 + √d_i)·20 log d_i/(L₁X_i) < 10^{−12}. [TG] states its error in absolute form, as x·`err932N`, so `err932N` is an error for the sum divided by x. For s = b ∗_M h₂, write B(x, δ) for the b-sum at scale x with twist δ; then the s-sum at scale X is ∫ B(Xu, δu) h₂(u) du/u, so

 S_s/(L₁X) = ∫_{1/4}^{1} [B(Xu, δu)/(L₁Xu)] h₂(u) du.

Thus the *normalized* b-sums at scales Xu are averaged with the probability density h₂(u) du on [1/4, 1]. (The unnormalized sums are not: averaging them with h₂(u) du would introduce a spurious factor, for instance ∫u h₂(u) du = 9/16 in the main term at δ = 0.) At the fixed height T₀ = 500 the error terms of `err932N` increase with the modulus and with |δ| (for T₀/(π|δ|) > 4; at δ = 0 the corresponding term vanishes) and decrease with x, so it suffices to evaluate them at x = X_i/4 and |δ| = 30w_i for s, and at x = X_i for b. (This comparison is for a fixed height; where the height depends on the conductor, in Tool 1 of A.4, the bound is checked directly.) The result is

 S_i(c_i α)/(L₁ X_i) = C_i(A, Q) η̂_i(−w_i y)/L₁ + E_i, |E_i| ≤ (6.0·10⁻⁶, 8.8·10⁻⁶, 2.50·10⁻⁶, 3.40·10⁻⁶, 8.6·10⁻⁶)

on every major arc, uniformly for N ≥ N_min. *Program:* `r12_major_lean_bound.py` (outward interval arithmetic, 40 digits); its output values are 5.913·10⁻⁶, 8.686·10⁻⁶, 2.485·10⁻⁶, 3.382·10⁻⁶, 8.483·10⁻⁶.

*Major-arc main term and error.* Since |η̂_i/L₁| ≤ 1 and |C_i| ≤ 1, on each arc |∏(C_i η̂_i/L₁ + E_i) − ∏ C_i η̂_i/L₁| ≤ ∏(|C_i| + e_i) − ∏|C_i| with e_i the bounds above. Integrating over |y| ≤ 30 (length 60/N in α) and summing over the arcs, the error relative to M is

 60 Σ_{Q ∈ 𝒟} φ(Q)(∏(|C_i(Q)| + e_i) − ∏|C_i(Q)|)/(0.09264·1.54) < 0.006072.

The main part integrates to 𝔖_𝒟 · J_{30}·L₁⁵∏X_i/N, where 𝔖_𝒟 is the singular series restricted to Q ∈ 𝒟 and J_{30} the singular integral restricted to |y| ≤ 30. The missing part of the singular series is bounded by the absolute upper series minus its 𝒟-part: < 6·10⁻⁷ M. The missing part of the singular integral (|y| > 30) is bounded using the cubic decay of all five transforms and is < 10^{−12} M. *Program:* `r12_major_lean_sums.py`.

### A.3. The L² bound for the b-weighted variables

For j = 3, 4 (m_j = 12, η_j = b), Parseval and Λ(n)² ≤ Λ(n) log n give

 ∫₀¹ |S_j(β)|² dβ = Σ_{n ≡ 1 (12)} Λ(n)² b(n/X_j)² ≤ Σ_{n ≡ 1 (12)} Λ(n) log n · b(n/X_j)².

Write the last sum as ∫ g(u/X_j) dψ(u; 12, 1) with g(t) = log(X_j t) b(t)² = log(X_j t) t⁴ e^{−t²}, and use [BMOR, Thm. 1.1 with (1.9)–(1.11)]: |ψ(u; 12, 1) − u/4| ≤ u/(840 log u) for u ≥ 8·10⁹. The main part is (X_j/4) ∫ g = (X_j B₂/4)(log X_j + μ), where μ = ∫ t⁴e^{−t²} log t dt / B₂ = ψ_Γ(5/2)/2 < 0.352 (ψ_Γ the digamma function). For the error, partial summation against the BMOR error u/(840 log u) gives, relative to X_jB₂/4, at most (4/840)(9 + 1/log(8·10⁹)) < 0.044: writing g(t) = log(X_j t)·b(t)², the factor log(X_j t) cancels the 1/log u, the remaining weight satisfies ∫ t|(b²)′(t)| dt ≤ 9B₂, and the term 1/log(8·10⁹) bounds the part where the derivative falls on the logarithm. The range u < 8·10⁹ (trivial bound for ψ, and the factor t⁴ in b²) is negligible. Hence

 ∫₀¹ |S_j|² ≤ (X_j B₂/4)(log X_j + 0.4)  (0.352 + 0.044 < 0.4).

*Major-arc part.* On the major arcs, by A.2, S_j(c_j α) = L₁X_j C_j η̂_j(−w_j y)/L₁ + L₁X_j E_j. The main part integrates, over one arc and normalized by X_j B₂/4, to (4/c_j)|C_j(Q)|²·(1 − θ) with 0 ≤ θ ≤ 3·10⁻⁸ (the part of ∫|b̂|² outside |w_j y| ≤ 7.5; recall X_j/N = w_j/c_j). Summing over the arcs,

 Δ_j^{main} = (4/c_j) Σ_{Q ∈ 𝒟} φ(Q) |C_j(Q)|² > 6.6916 (j = 3), 6.3155 (j = 4).

The error part has normalized squared norm at most e_j² L₁²(60/c_j)·11 566 560/B₂ (using L₁² < 1.571 and B₂ > 0.6646), and Minkowski's inequality gives ∫_{major} |S_j(c_jα)|² dα ≥ (X_j B₂/4)Δ_j with Δ₃ = 6.6 and Δ₄ = 6.2 (checked as rational inequalities between squares). *Program:* `r12_major_lean_sums.py`.

Since α ↦ c_j α preserves Haar measure on ℝ/ℤ, ∫₀¹ |S_j(c_jα)|² dα = ∫₀¹ |S_j(β)|² dβ, and so on the minor arcs 𝔪 (the complement of the major arcs)

 ∫_𝔪 |S_j(c_j α)|² dα ≤ (X_j B₂/4)(log X_j + 0.4 − Δ_j).

*The minor-arc integral.* Let ε_i = sup_{α ∈ 𝔪} |S_i(c_iα)|/(L₁X_i) for i = 1, 2, 5. By Cauchy–Schwarz,

 |∫_𝔪 e(−Nα) ∏ S_i(c_iα) dα| / M ≤ K ε₁ε₂ε₅ √((log X₃ + 0.4 − 6.6)(log X₄ + 0.4 − 6.2)),

 K = √323/(0.09264·1.54·0.25) · 3/(4√π) < 213.221.

(Indeed (B₂/4)√(X₃X₄)/(L₁²X₃X₄/N) = (B₂/4L₁²)·√(c₃c₄)/0.25 and √(c₃c₄) = √5168 = 4√323.) In the infinite range (A.6) the same Cauchy–Schwarz step is applied on subsets of 𝔪.

### A.4. Pointwise bounds on the minor arcs

*From s to h₂.* For i = 1, 2, 5, η_i = s. Put T_X(φ) = Σ_n Λ(n) s(n/X) e(nφ)/(L₁X), the normalized sum at a single phase φ (over all n, odd and even). Then Σ_n Λ(n) s(n/X) e(nφ) = ∫ b(v) S_{h₂}(φ, Xv) dv/v with S_{h₂}(φ, x) = Σ_n Λ(n) h₂(n/x) e(nφ). Dividing by L₁X,

 |Σ_n Λ(n) s(n/X) e(nφ)|/(L₁ X) ≤ ∫_0^∞ (b(v)/L₁) |S_{h₂}(φ, Xv)|/(Xv) dv,

an average with probability density b(v)/L₁. So it suffices to bound |S_{h₂}(φ, x)|/x for each x = Xv. Trivially |S_{h₂}(φ, x)|/x ≤ 4 log 2 · 1.03883, from max h₂ = 4 log 2 and ψ(x) ≤ 1.03883x [RS].

*The input from [TG].* [TG, `theorem_3_1_1`] (§1.3; in [TG] it is stated under the hypotheses `PlattGRH` and `RamareMoebius`, and [TG] derives the second from the first by `ramareMoebius_of_plattGRH`): for x ≥ 2.16·10²⁰, let 2φ = a/q + δ/x with (a, q) = 1, q ≤ Q := (3/4)x^{2/3} and |δ/x| ≤ 1/(qQ) (such a/q exists by Dirichlet's theorem; then |δ| ≤ 4x^{1/3}/(3q)), and put t = q·max(2, |δ|/4).
- If q ≤ x^{1/3}/6: |S_{h₂}(φ, x)|/x ≤ (R log t + 0.8764)√((q/φ(q))/t) + 2.526/√t + 2L/t + 3.8x^{−1/6}, with R = R_{x,t} = 0.27125 log(1 + log(4t)/(2 log(9x^{1/3}/(2.004t)))) + 0.41415 and L = (q/φ(q))(3.25 log t + 7.82) + 13.66 log t + 37.55. In this case t ≤ x^{1/3}/3.
- If q > x^{1/3}/6: |S_{h₂}(φ, x)|/x ≤ h(x) := 0.276x^{−1/6}(log x)^{3/2} + 1234x^{−1/3} log x.

We replace q/φ(q) by z(t) := max_{q ≤ t/2} q/φ(q) (note q ≤ t/2). For t ≥ 2999, z(t) is a step function that jumps only at t = 2P with P a primorial, and equals ∏_{p | P} p/(p − 1) for the largest primorial P ≤ t/2 (exchanging a prime factor for a smaller one increases q/φ(q)).

*Monotonicity in t.* Between consecutive jumps of z, the first three terms of the small-q bound decrease in t: with d = log(9x^{1/3}/(2.004t)) ≥ log(27/2.004) > 2.6 and u = log 4t > 9.39, the logarithmic derivative of R in log t is ≤ (0.27125/0.41415)(1/u + 1/d) < 0.323, that of R log t + 0.8764 is < 0.323 + 0.126 < 1/2, and L/t decreases. So the bound at any t ≥ t₀ is at most the maximum of its values at t₀ and at the jump points in [t₀, x^{1/3}/3].

*Tool 1 (phases close to a small rational).* Call a shifted phase φ *Tool-1* if |2φ − a/q| ≤ 1.2·10⁶/(qX) for some a/q with q ≤ 150 000. For such φ the reduced rational for φ itself has denominator q′ ≤ 300 000 and twist |δ′| ≤ 1.2·10⁶/q′. If q′ ≤ 90 and |δ′| ≤ 2, then Q/gcd(Q, c_i s_i) divides q′ for the corresponding α and |α − A/Q| ≤ 2/(0.07N) < 30/N, so α would be on a major arc; this is excluded on 𝔪. Otherwise either φ(q′) ≥ 32 (checked for 91 ≤ q′ ≤ 2048, and φ(n) ≥ √(n/2) beyond), giving a main term ≤ 1/32 relative to the trivial size, or |δ′| > 2 and the Fourier factor is ≤ 0.234/8. The error term is bounded as in A.2 by [TG, `prop_9_3_2`] with T₀ = 10⁸/d for the primitive conductor d ≤ q′ and |δ| ≤ 1.2·10⁶/d, so T₀/(π|δ|) ≥ 26.5, and with the Gauss-sum coefficient ≤ √d/φ(q′); the result is a normalized error < 0.000099. Here the height T₀ = 10⁸/d depends on the conductor, so the fixed-height comparison of A.2 is not used; the error is bounded directly: for x > 7.43·10²⁰, using d + 1 ≤ 2d and dT₀ = 10⁸, BP(d, T₀ + 3.48) ≤ 2800·(1.0765·10⁸)·(1.25·1.04344·10⁸)^{10} and the term √d·E₁/(L₁√x) is < 0.00009849; the remaining terms add < 10^{−10}. Hence |T_X(φ)| ≤ 0.032 at every Tool-1 phase φ.

*Combining the shifted phases.* The bound 0.032 is a bound at one phase. The shifted phases c_iα + b/s_i of one α need not all be Tool-1: for φ = 1/100003 the reduced denominator of 2φ is 100003, but that of 2(φ + 1/4) is 200006, and its distance to other fractions exceeds the Tool-1 width. (With i = 1 and α = φ/969 the corresponding center has a denominator larger than every major-arc denominator and is farther than 30/N from every other center, so α is on 𝔪.) So S_i(c_iα) is bounded through its progression expansion: with the coefficients a_b of A.2 (Σ_b |a_b| = 1),

 |S_i(c_iα)|/(L₁X_i) ≤ Σ_b |a_b|·|T_{X_i}(c_iα + b/s_i)| + e_even ≤ max(0.03135, U_non) + e_even,

where U_non is the bound for phases that are not Tool-1 (below and A.5, A.6) and e_even < 10^{−18} is the contribution of even n. This is the form used in A.5 and in A.6 (where Tool-1 phases are covered by r = r₀). (If q′ ≡ 2 (mod 4) there is no primitive conductor with v₂ = 1, and the odd conductors lie within Platt's range.) *Program:* `r12_major_lean_bound.py` (value 1/32 + 0.0000985 < 0.03135).

*Lower bounds for t outside Tool 1.* Let φ be a shifted phase at scale X = X_i which is not Tool-1, and x = Xv. By the determinant argument, there is at most one rational a/q with q ≤ 150 000 and |2φ − a/q| ≤ 4/(3q x₀^{2/3}) (x₀ = 2.16·10²⁰).
- If there is none, every Dirichlet approximation at scale x has t ≥ 300 000.
- If there is one, let c = Xq|2φ − a/q|/4 > 300 000 (not Tool-1) and C₀ = X^{1/3}/(3·10^{2/3}). If c ≤ C₀, this rational is a valid Dirichlet approximation for every v ≤ 10 with Xv ≥ x₀, and t ≥ 300 000·v. If c > C₀, either this rational is valid (t ≥ C₀v) or every valid approximation has q > 150 000; so t ≥ min(300 000, C₀v).
These three cases are the three lower bounds `ts` used by the finite-range program. Which case applies depends only on φ and X, not on v, so the case does not have to be chosen again for each v.

### A.5. Minor arcs, finite range 2·10²⁴ ≤ k ≤ 3·10³⁵

Split [2·10²⁴, 3·10³⁵] at the points 2·10²⁴, 2.5·10²⁴, 3·10²⁴, 5·10²⁴, 7·10²⁴, 10²⁵, 3·10²⁵, 10²⁶, 10²⁷, …, 10³⁵, 2·10³⁵, 3·10³⁵. On each piece the corresponding N lie in an interval [N_L, N_H], and for each i = 1, 2, 5 the scale X_i lies in [N_L w_i/c_i, N_H w_i/c_i]. For each i and each piece, the program bounds ε_i as follows.

- Split v ∈ [0, 10] into intervals [a, a + 0.01]. On each, the weight ∫_a^{a+0.01} b(v)/L₁ dv is bounded above using that b is unimodal (maximum 2/e at v = √2). For v > 10 the Gaussian tail contributes < 10⁻¹⁸ (after the trivial bound).
- If v < 0.01 or x = X_i v < x₀, use the trivial bound.
- Otherwise, on the interval, x ∈ [X_L a, X_H(a + 0.01)]. Take log x at the left end in R and in the decreasing terms h(x) and 3.8x^{−1/6} (the floor d ≥ log(27/2.004) is kept), and t_max = x^{1/3}/3 at the right end. For each of the three lower bounds t₀ for t from A.4, evaluate the small-q bound at t₀ and at every primorial jump 2P ∈ [t₀, t_max] (by the monotonicity of A.4 this bounds every admissible t ≥ t₀), take the larger of this and h(x), and cap by the trivial bound. For each of the three cases, add the cell bounds over all cells of v; then take the largest of the three sums. (The case is fixed by φ and X_i, A.4, so taking the maximum after summing over v is valid.)
- Add the even-n (power of 2) correction < 10⁻¹⁸, and use the larger of the result and 0.032, which covers Tool-1 phases by the combination in A.4.

All arithmetic is outward-rounded interval arithmetic in 40-digit decimals, with one ulp of padding after every operation, exact decimal endpoints, and correctly rounded ln, exp and √. With these ε_i, the bound of A.3 gives, on every piece,

 K ε₁ε₂ε₅ √((log X₃ + 0.4 − 6.6)(log X₄ + 0.4 − 6.2)) < 0.962411,

the maximum being 0.962410175968 on the first piece. *Program:* `r12_finite_interval_lean_certificate.py`. The range overlaps the infinite range of A.6 (which starts at k = 2·10³⁵).

### A.6. Minor arcs, infinite range k ≥ 2·10³⁵

For large N a fixed finite partition no longer suffices, and we use the large sieve on major arcs.

*The height function.* Put N₀ = 12(2·10³⁵ − 9410) + 1499, r₀ = 300 000 and R₁(N) = (log N)^{3.5}. For a shifted phase φ at scale X_i let

 ρ_i(φ) = min_{a/q reduced} max(2q, X_i q ‖2φ − a/q‖/4),

with ‖·‖ the distance to the nearest integer, and for α ∈ 𝔪 let r(α) = max(r₀, min ρ_i(φ)) over the 9 shifted phases φ of α (3 for each of i = 1, 2, 5). Then for every v and every Dirichlet approximation of φ at scale X_i v (as in A.4), t ≥ min(1, v)·r(α) unless φ is Tool-1. Indeed, an approximation a/q at scale x = X_iv has t = q·max(2, x|2φ − a/q|/4) = max(2q, X_ivq|2φ − a/q|/4) ≥ min(1, v)·max(2q, X_iq‖2φ − a/q‖/4) ≥ min(1, v)ρ_i(φ). If ρ_i(φ) < r₀, then φ is Tool-1 (2q < 300 000 and X_iq‖2φ − a/q‖/4 < 300 000 give q < 150 000 and |2φ − a/q| < 1.2·10⁶/(qX_i)), and the cap 0.032 applies to it. If φ is not Tool-1, then ρ_i(φ) ≥ r₀ and ρ_i(φ) ≥ min ρ, so ρ_i(φ) ≥ r(α). (We do not fix one approximation at scale X and carry it through the average over v, which would not be valid.)

*The envelope ε(r).* For r ≥ r₀ let ε(r) be the upper bound for |S_i(c_iα)|/(L₁X_i) on {α : r(α) = r}, obtained as follows. For t ≥ 300 put y = log log(t/2) and

 Z(t) = 1.782y + 2.507/y ≥ max_{q ≤ t/2} q/φ(q)

([RS, Thm. 15], which makes the bound increasing for q ≥ 27; q ≤ 26 directly, with maximum ≤ 3.75; and the exceptional value at q = 223 092 870 is checked: its q/φ(q) = 6.11291… is below Z(2·223 092 870) = 6.11586…). Let R_U(t) = 0.27125 log(1 + log(4t)/(2 log(27/2.004))) + 0.41415 (the bound for R with the floor of d), and

 A(t, R) = (R log t + 0.8764)√Z(t) + 2.526, B(t) = 2[Z(t)(3.25 log t + 7.82) + 13.66 log t + 37.55],

so that the small-q bound of A.4 is ≤ A(t, R)/√t + B(t)/t + 3.8x^{−1/6}. Write R₀ = R₁(N₀), X₀ = X₁(N₀) and V = 0.01. For t ≤ 10r we bound R by cap(r) = R_{VX₀, 10 min(r, R₀)} + 0.001; for t > 10r by R_U(t). Using t ≥ min(1, v)r, the moments E[min(1, v)^{−1/2}] ≤ 1.054 and E[min(1, v)^{−1}] ≤ 1.134 for the density b(v)/L₁ (from b(v)/L₁ ≤ v²/L₁ on v ≤ 1), the bound H₀/max(r, R₀) with H₀ = R₀[3.8(VX₀)^{−1/6} + h(VX₀)] for the additive x-terms, separate moments V^{3−p}/((3 − p)L₁) for 300/r ≤ v < V, a trivial-mass term small_cub/r³ for v < 300/r or x < x₀, and 10⁻¹²/r for the power-of-2 correction, one obtains an explicit function ε(r) (the function `eps` in the program). It satisfies ε(r₀) = 0.0464000… > 0.032, so it also covers Tool-1 phases.

For t between min(1, v)r and 10r the factor A(t, cap)/√t is bounded at t = min(1, v)r and the numerator then raised to its value at r; for t > 10r we use A(10r, R_U(10r))/√(10r). With m = min(1, v), the bound used is therefore m^{−1/2} r^{−1/2} max{A(r, cap(r)), A(10r, R_U(10r))/√10}, and similarly for B.

*Where the envelope is used.* The function ε(r) is not claimed to bound the sums for every r. It is used only at the truncated argument s_* = min(r(α), R₁(N)): for r > R₁(N) the replacement of 1/R₁(N) by 1/max(r, R₀) goes the wrong way. Beyond R₁(N), ε is only a formula continued to define the far part below, which uses ε(R₁(N)).

*Monotonicity of the envelope.* Let D_t f = t f′/f. For t ≥ 300, with y and d as above: Z is increasing (1.782 − 2.507/y² > 0) with D_t Z ≤ 1/(y log(t/2)); R_U is increasing with D_t R_U ≤ 0.27125/(0.41415(2d + log 4t)). Hence A(t, R_U(t)) is increasing with D_t A ≤ D_t R_U + 1/log t + D_t Z/2, a decreasing right side that is < 0.291 at t = 300; so A(t, R_U(t))/√t decreases at least like t^{−0.2}. B(t) is increasing with D_t B ≤ D_t Z + 1/log t < 0.300, so B(t)/t decreases faster than t^{−0.2}. For the cap with t = 10r and r₀ ≤ r ≤ R₀, put u = log 4t and d₀ = log(9(VX₀)^{1/3}/(2.004t)) ≥ 6; the derivative of log(1 + u/(2d₀)) in log r is (1 + u/d₀)/(2d₀ + u) ≤ 1/d₀, so D_r cap ≤ 0.27125/(0.41415·6) and D_r A(r, cap(r)) < 0.206 at r₀; for r ≥ R₀ the cap is constant. So every term of ε(r) is nonincreasing, and ε(r) ≤ ε(s)(r/s)^{−0.2} for r ≥ s ≥ R₀; E := ε³ has tail exponent 0.6. *Program:* `r12_envelope_derivatives.py` checks the numerical values of these derivative bounds.

*Uniformity in N.* Let L = log N ≥ 83 and X₁ = 0.12N/969. For t ≤ 10r ≤ 10R₁(N): when r ≤ R₀, cap(r) computed at N₀ bounds R_{vX₁, t}; when r > R₀ we use that, along t = 10L^{3.5} and v = V, R_{VX₁(N), t} decreases in N. Put u = log 40 + 3.5 log L and d₀ = L/3 − 3.5 log L + C − log 10 with C = log(9(V·0.12/969)^{1/3}/2.004). The numerator of the derivative of u/d₀ in L is u′d₀ − u d₀′ ≤ 7/6 + (3.5/L)(C − log 10 + log 40) − u/3 < 7/6 − u/3 < 0, since C − log 10 + log 40 < 0 and u > 19 for L ≥ 83; moreover d₀ > 6 at L = 83 and d₀′ = 1/3 − 3.5/L > 0. Each term R₁(N)·x^{−a}(log x)^b with x a constant multiple of N, log x ≥ 69, a ≥ 1/6 and b ≤ 1.5 has logarithmic derivative in L at most 3.5/83 − 1/6 + 1.5/69 < 0, and R₁/X₁ decreases. This justifies evaluating H₀ and the small-v terms at N₀ and bounding 1/R₁(N) by 1/max(r, R₀).

*Large sieve on the sets A_R.* For r₀ ≤ R ≤ R₁(N) let A_R = {α ∈ 𝔪 : r(α) ≤ R}. If α ∈ A_R, some shifted phase φ = c_iα + b/s_i has a reduced a/q with 2q ≤ R and X_iq‖2φ − a/q‖/4 ≤ R. Then c_jα = (c_j/(2c_i))(a/q) − (c_j/(c_i s_i))b + (c_j/(2c_i))(2φ − a/q) mod 1 is within (c_j/(2c_i))·4R/(X_i q) of a rational with denominator d ≤ K_j q ≤ K_j R/2, where K_j is the largest, over i = 1, 2, 5, of the lcm of the denominators of c_j/(2c_i) and c_j/(c_i s_i): K₃ = 408 (from i = 5) and K₄ = 114 (from i = 2). Since c_j/(c_iX_i) = w_j/(w_iX_j) and q ≥ d/K_j, the distance is ≤ (2w_j/w_i)K_jR/(dX_j) ≤ (2·0.25/0.07)·2Q_{0j}/(dX_j) = (100/7)Q_{0j}/(dX_j) < 15Q_{0j}/(dX_j) with Q_{0j} = ⌈K_jR/2⌉ (the nearest integer is added to a/q before the center is formed). So c_jα lies in the union 𝔐_j of the open arcs |β − b/d| < 15Q_{0j}/(dX_j), d ≤ Q_{0j}; the strict inequality matters, since the arcs of [TG] are open. As α ↦ c_jα preserves Haar measure, ∫_{A_R}|S_j(c_jα)|² dα ≤ ∫_{𝔐_j}|S_j(β)|² dβ.

Apply [TG, `cor_12_2_5`] (§1.3) with x = X_j, δ₀ = 30, Q₀ = Q_{0j}: its (open) major arcs have radius δ₀Q₀/(2dx) = 15Q₀/(dX_j) for odd d and δ₀Q₀/(dx) for even d, so they contain 𝔐_j. Its coefficients must also be absolutely summable, Σ|a_n| < ∞, which follows from the Gaussian decay of b. Its conditions are Q₀ ≥ 10⁵, Q := √(X_j/60) ≥ 20 000Q₀ and log(2Q₀) ≤ 0.6 log(2Q); they hold for the smallest scale X₄(N₀) with Q₀ = 205R₀ (Q_{0j} ≤ 205R, Q_{0j} ≥ 57r₀), and improve with N since log Q grows like (log N)/2 while log(205(log N)^{3.5}) grows with derivative 3.5/log N < 0.05. The theorem needs coefficients supported on primes > √x: we split off prime powers (ψ − θ ≤ 1.4262√u; by partial summation against t⁴e^{−t²}log(xt) their squared norm is ≤ 1000√x(log x + 1), using |log t| ≤ t + t^{−1} and ∫(1 + t⁸)e^{−t²} < 7) and primes ≤ √x (squared norm ≤ √x·x^{−2}log²x = x^{−1.5}log²x for the coefficients themselves, before dividing by the sieve bound, since b(t)² ≤ t⁴). The ratio of the omitted part to the main sieve bound (which is ≥ x/4, as the quotient times (log x + 0.4) exceeds 2 and B₂ > 1/2) is ≤ 4000(log x + 1)/√x + 4x^{−2.5}log²x, decreasing in x, and Minkowski's inequality costs a factor ≤ 1.000004348 < 1.00001 in the squared norm. With the coefficient norm of A.3, the result is

 ∫_{A_R}|S_j(c_jα)|² dα ≤ (X_jB₂/4)·L(R), L(R) = κ(log(410R) + 2),

 κ = 1.00001·(log X₄(N₀) + 0.4)/(0.5 log(X₄(N₀)/15) + 1.33258),

using log 2Q₀ ≤ log(410R), log 2Q = 0.5 log(X_j/15), and that (log X + 0.4)/(0.5 log(X/15) + 1.33258) decreases in X (the numerator of its derivative is 1.33258 − 0.5 log 15 − 0.2 < 0), so the smallest scale X₄(N₀) is the worst case for both j.

*Summation over r.* Let E(r) = ε(r)³. Split 𝔪 into the intermediate part r(α) ≤ R₁(N) and the far part r(α) > R₁(N). On the far part, t ≥ min(1, v)R₁(N), so the same proof gives the bound E(R₁(N)) for the three sup factors, and Parseval (A.3, with log X_j + 0.4 ≤ log N + 0.4) gives far/M ≤ K·E(R₁(N))(log N + 0.4), which decreases for N ≥ N₀ (E(R₁) decays like (log N)^{−2.1}) and is bounded at N₀. On the intermediate part put F_j(R) = 4∫_{A_R}|S_j(c_jα)|² dα/(X_jB₂), so F_j ≤ L by the large sieve. This does not mean dF_j ≤ dL on each interval. Instead, with T = R₁(N) and the atom at r₀ included, integration by parts twice gives

 ∫_{[r₀,T]} E dF_j = E(T)F_j(T) + ∫_{r₀}^{T} F_j (−dE) ≤ E(T)L(T) + ∫_{r₀}^{T} L (−dE) = E(r₀)L(r₀) + ∫_{r₀}^{T} E dL,

using −dE ≥ 0 (E is nonincreasing) and F_j ≤ L. Extending the right side to ∞ and applying Cauchy–Schwarz weighted by E to the two identical bounds for j = 3, 4 gives

 intermediate/M ≤ K[E(r₀)L(r₀) + ∫_{r₀}^{∞} E(r) dL(r)].

The integral is bounded numerically over 1000 geometric intervals [r, 1.02r] starting at r₀, using the left-end value of the nonincreasing E, plus the tail ≤ κE(r_end)/0.6 from E(r) ≤ E(r_end)(r/r_end)^{−0.6} and dL = κ dr/r. The results are intermediate < 0.918569682 and far < 0.056449558, total < 0.975020. *Program:* `r12_large_range_cor1225.py` (outward 40-digit interval arithmetic).

### A.7. Bad tuples

The weighted count W(N) includes tuples that are not admissible: some n_i a prime power, a prime ≤ 19, two equal values, or p_i | p_j − 1. We bound their total weight. The total weight of each variable is U_i ≤ 1.01L₁X_i (from the major-arc bound with q = 1, δ = 0); sup b ≤ 0.736 and sup s ≤ 1.42, with total variation at most twice these; and for small t, b(t), s(t) ≤ 16t². In each case one variable is fixed by the linear equation once the others are chosen, with weight ≤ sup η·log N.
- Prime powers n = p^a with a ≥ 2: Σ over them ≤ 1.4262√X_i·10, by partial summation against η_i, since ∫√t|η_i′(t)| dt ≤ 10 (for s via ∫h₂(u)u^{−1/2}du = 1.37258…).
- Primes ≤ 19: ≤ 19 log 19·16(19/X_i)².
- Equal pairs: ≤ U_i·sup η_j·log N. (For equal pairs and for the divisibility pairs below, the variable fixed by the linear equation is taken from outside the pair.)
- p_j = 1 + dp_i (d ≥ 1): Σ_d η_j((1 + dp_i)/X_j) ≤ L₁X_j/p_i + TV(η_j), and Σ_{p≤N} log p/p ≤ 1.01624(1 + log N) by the bound for θ; this gives ≤ log N[L₁X_j sup η_i·1.01624(1 + log N) + TV(η_j)U_i].
Multiplying by the bounds for the fixed and the remaining free variables and normalizing by M, the total is < 4·10⁻⁵ at N_min, and each normalized quantity decreases in N (powers of log N against a negative power of N). *Program:* `r12_bad_certificate.py`.

### A.8. Conclusion

For every N ≥ N_min, W(N) ≥ M(1 − ε_major − ε_minor), where ε_major ≤ 0.006072 + 6·10⁻⁷ + 10⁻¹² (A.2), and ε_minor < 0.962411 for 2·10²⁴ ≤ k ≤ 3·10³⁵ (A.5), ε_minor < 0.975020 for k ≥ 2·10³⁵ (A.6). A lower bound for W alone is not enough, since W includes the bad tuples. Let B be their total weight; by A.7, B ≤ ε_bad M with ε_bad < 4·10⁻⁵. The weight of the admissible tuples is therefore

 W(N) − B ≥ M(1 − ε_major − ε_minor − ε_bad).

Here ε_major + ε_bad < 0.0061127 < 0.012, and 1 − 0.962411 − 0.012 > 0.0255, 1 − 0.975020 − 0.012 > 0.0129. So the admissible tuples have positive weight and an admissible tuple exists. The two ranges overlap on 2·10³⁵ ≤ k ≤ 3·10³⁵. With the inputs of §1.3 this proves Theorem 6.1. *Driver:* `run_all_final.py` runs all seven programs and checks their exact inequalities; the outputs are in `combined.final.log`.

### A.9. Points for the referee

The following are the places where the argument is most compressed or rests on a computation, listed so that they can be checked first.
1. The local factors of 𝔖 at p = 2, 3 (1/4 and 3/8, including the progression densities) and the vanishing pattern at p = 17, 19 (A.1).
2. The applicability of [TG, `prop_9_3_2`] with T₀ = 500 and T₀ = 10⁸/d, the character-expansion multiplier √d_i, and the monotonicity used to evaluate `err932N` at the worst modulus, x and |δ| (A.2, A.4).
3. The partial summation with [BMOR] in A.3 and the small-u range.
4. The three cases for the lower bound of t in A.4 and the claim that ρ controls every Dirichlet approximation at every scale X_iv in A.6.
5. The arc inclusion and the conditions of [TG, `cor_12_2_5`] in A.6, including the constants K₃ = 408, K₄ = 114 and Q₀ = 205R₀.
6. The monotonicity and uniformity arguments in A.6 (derivative bounds).
7. The bad-tuple bounds in A.7.

## Appendix B. Programs, certificates and data

### B.1. What is published

| item | content | size | where | licence |
|---|---|---:|---|---|
| Paper | this paper, in Markdown | about 123 KB | `paper/kourovka1599.md` | CC BY 4.0 |
| Proof sources (human-readable) | the 42 files listed in B.2 (group-count audits, R2/R3/R4/R7/R8 programs, review answers and logs, F5 checks, seed and ladder programs, both bridge checkers, analytic certificates) | 278 701 B | `programs/`; digests in B.2 | Apache 2.0 |
| R7 chain file | 710 091 rows | 9 547 014 B | not included; regenerable from `notes/r7_sparse_ladder.cpp` (SHA-256 1fcf0081…9e7b) | data |
| F5 seed array | 66 000 001 u32 values | 264 000 004 B | not included; regenerable from `seed_ntt_pilot.cpp` (SHA-256 635fb5c4…3854) | data |
| Bridge certificate | 1397 gzip chunks, 3 410 948 Pocklington certificates, with the lane configurations and results | 171 352 278 B (chunks) | `data/f5-production-input.tar.part0` and `.part1` (joined: `f5-production-input.tar`); digests in `manifests/f5-input-chunks-SHA256SUMS.txt` | data |
| Lean formalization (version A) | hand-written Lean sources and the R4 certificate modules (265 `.lean` files), the analytic part (319 `.lean` files), lakefiles and manifests; the generated certificate modules (R7, R8, F5, seed) are produced by the programs in `generators/`, and the R7 and R8 ones are also given as compressed archives | 7.3 MB of sources; archives 24 MB (R7) and 88 MB (R8) | `lean/`, `analytic/`, `generators/`; `data/r7-generated-sources.tar.xz` and `data/r8-generated-sources.tar.xz` | Apache 2.0 |
| Vendored p³ classification | 15 files, with its LICENSE (Apache 2.0, SHA-256 cfc7749b…), NOTICE.md and the modification notice in `AbelianCase.lean` | 173 495 B | `lean/vendor/p3group` | Apache 2.0 (upstream: Li Xiang, commit 822647a) |
| External Lean dependencies | Mathlib 56a00585, PrimeCert 5c55752a, calr3/ternary-goldbach 2301f04, lsernau/grh-lean 72fead1 | — | pinned in the manifests, not included | their own licences |

Not published: build outputs (`.olean`, caches; about 63 GB), internal working notes, e-mail records, Drive folder identifiers and private paths. For this reason eight internal notes listed in earlier drafts were withdrawn (six adoption memos and two process notes); the covering notes on the review answers `R3.md` and `R8.md` were replaced by one line saying which system ran the review and when, with the answers themselves unchanged; `RUNBOOK.md` was reduced to the reproduction steps and figures; and one absolute path in `indep_verify.log` was replaced by `<RUN_ROOT>/`. Which AI system checked which part is summarised in the AI disclosure.

### B.2. Digests of the human-readable proof sources

All paths are relative to `programs/`. The digests were recomputed on 31 December 2026 and are those of the files as published, after the changes described in B.1.

```text
152422a6746dffba30b70e23c4977fa7eb39d95948a611c12e5848306acb2dc2  answers/R2.md
d14885ec0e6cb1a6a91eac5366afd3cb4c4019a8a2575f4e7fa8f1ec98e93f7b  answers/R3.md
d54cf2e846f7b1d4c6b7f5447f59d42be2663bfaa2fcb23792398e27a7bacd5f  answers/R3-check.json
49f1ba9eeec3f0b291d4bf2b6d51d215c70df604db5be2cd50c2ab6365919c94  answers/R4-audit.cpp
ae1ce02f7168fc33b78755c9c2f9ea7994b0a6c4dcaf4d2a9568c5783f6b3251  answers/R4-audit.log
a497ded366fa1d2c5a77195f7948262c14ea488eb4415a42092e4deeb1cf4fc1  answers/R7-audit.cpp
13990ba842a2ed4731b0cef6350e843e01990f5e4aefe69af04c3b9f9d3ac617  answers/R7-audit.log
5af4ec9cb5264301a5513de5f2592451e14137527cef56c460519c169dd4c33c  notes/r7_sparse_ladder.cpp
ef7917bf18d6881cf57a1922988c114168bcf2fc30de6fdea0484ec262f70f60  notes/r7_sparse_run.log
d99e1fb67d5d2c9613bed667fd6af192f7a04d2abf75e203e39f2c4cce35e413  notes/R8-weighted-forest.md
3ed143e4089dad1dd09f985ba004a798ae98244d67ee246d87a15d1c0c59d50d  notes/r8_weighted_forest_target.cpp
a3c791808b40930af937789aa6987ec60a000e638eb5b572b29c05d6ce10528d  notes/r8_weighted_forest.log
ae17b73d17e7810f83bcc9377ad96165d5cda4becf58849a3b4dbff522db5e96  answers/R8.md
9f515a0ede58725dc5eac8809294692a8df36242ebc8424a346ce564a5ed6975  answers/R8-audit.log
744f384837bf86725b3296def7e9bd1cef88552a82b03780e537267e62a1d6c8  notes/F5-group-count-audit-preparation.md
3a3dec9e5e45fd402f9800e9479eedb2db39b9a4c76477b3ba8cf006f6c08575  answers/F5-group-count-independent-audit.md
d98be3176c213585ccc3defe47a81dc45dd1fb1b677854c259a2f6c867793126  answers/f5_audit_verify.py
0dea56060e9e3d73235d25176b66921d1e291666ffc8d31ee23eb1dc838b9589  answers/f5_audit_verify_log.txt
4c219ed177981683941a709da93c2818b26e965f1b17e865855c39cf880fd1d5  answers/f5_lina_check.js
bc299a53fc5151a4f7fcc30b41b67e69b150bafdaebeb7d78ba517591962794e  answers/f5_lina_check.json
51e1ec518559c940251c59211fedffe627dc515b8dc5f28265691ecbc9b6a349  notes/finite-production-prep/seed_ntt_pilot.cpp
e68c51b66c4b10658e8e83be6561acdf188c29234818c52a3ff9512ebd89dc36  notes/finite-production-prep/seed_verify_alt.cpp
334679dba7be1c4c269d05f2ac1fbd35be9bf92607dea843d05cff3d9355eacf  notes/finite-production-prep/ladder_generate.py
04ea7236162250ba5d38c3b9272aa53f873ab439b7089b598e98f1fbde843353  notes/finite-production-prep/ladder_verify.js
0666c75cebf1c66c57889ec4461722342f1008571c1dc54d13b46eb11528534f  notes/finite-production-prep/RUNBOOK.md
260d0cde5911159ff7f40610899971b7d95de799bdd3438c36e624a52e59fdc8  notes/finite-independent-checks/verify_ladder_indep.py
a269a4ff2c4f5445a5bf2067125dccf484652ead3c56bda945d14919778539e5  notes/finite-production-result/final.json
17097e829c3059126d28d706e080e44491b3fc6339b48cc3680bc8abd879c465  notes/finite-production-result/production_original.log
2b4d6e208f7e501e27e36115e086a75febe27ab8f555c883f33240457e7b4bb1  notes/finite-production-result/js_verify.log
4edd6ecf03ca95b6f22f9211bc19007b92587539015ec4bd1af6590f77c03003  notes/finite-production-result/indep_verify.log
cd38badaa0dd1b427fac90c5b68a0d9fe686e6e5768e41ca91928636b9651528  R12b/FINAL/R12b-consolidated-proof.md
caa6fdfa7d768a9ca48f6b8e4148984fd8a9d610456e22b8eeb3bfbadab34d9a  R12b/FINAL/run_all_final.py
5d69e27a4bdb3fa24624d65c53c0fe8c361fe98fb0d118468a224c8d5eed6712  R12b/FINAL/combined.final.log
0719f5637f39796385710a78aebbcabe1a8d0ed85b4a3d4c9d85cbd410f9bcf3  R12b/FINAL/j_lower_certificate.py
f7b1966aeb7ba6c92abdc7157157fad246366274fb6baa153ce2062da9857368  R12b/FINAL/r12_major_lean_bound.py
c5f2a6c1dd88714c29bb4c6bd202051b8ae3e52d1c11f83892d2e34428fbac3a  R12b/FINAL/r12_major_lean_sums.py
6b09c49f05240b0aba43c7504d485606127b86f53fe9100392f9bb2da5924b4b  R12b/FINAL/r12_finite_interval_lean_certificate.py
c0d58433ef1be5b9e1bc8ae09ec67f907a7af656b18402156abb01a704945538  R12b/FINAL/r12_envelope_derivatives.py
4ce4e7311c79eb7671a7d3e7b79e244b5119d9aa1bc13c099e716494a3fac66b  R12b/FINAL/r12_large_range_cor1225.py
acc2c4f101acb9a2229fdc7786e97c2094c144161878f1d4e4eb4c705a7d862a  R12b/FINAL/r12_bad_certificate.py
```

The third R8 search of §4.1 (written by a ChatGPT-based agent during a referee check; C++17, 1 411 B, run with `g++ -O2 -std=c++17`, output `states=25415446 side=3020 missing=0`) is added to the archive as `supplement/R8-check.cpp`:

```text
fb1c5b5e77d3e3429b568353550d57fba1e4b6f746d19e491a0a07105640693a  supplement/R8-check.cpp
```

One further working note, an earlier record of the major-arc derivation of Appendix A.2, is added to the archive (it is not in the v0.3 manifest above; 4 179 B):

```text
9a6760067adce49f72fdc56fdf929d628ace762cc162727fd0e6316de8d12341  R12b/FINAL/R12b-major-Lean-addendum.md
```

### B.3. Bridge lanes

| lane | clusters | certificates | chunks | final chunk SHA-256 |
|---|---:|---:|---:|---|
| 1/1 | 64377 | 579393 | 63 | `86d4bdead9abd3bc4dfa82e41efcea64085d16ea4f76a38566574633ea9e1ed6` |
| 1/5 | 64377 | 579393 | 63 | `f05f32e76ad0523e9feaf72e16b3267d772087f7fe54b1e37c37b5304097ccc9` |
| 2/1 | 47734 | 238670 | 47 | `240ffdd6eba8b961c4ddab59c37e4ef4ec3787e0c0de5bce8a203013e6d82117` |
| 2/13 | 47734 | 238670 | 47 | `a790352406aea21721852fb4fbc4cfcb91f96a3891b3d9de0ac9ae08db475e70` |
| 2/25 | 47734 | 238670 | 47 | `a56a79f13517bfc0907a371bb49ea7f36363169557fa9ee3facbcdd2b836af42` |
| 2/37 | 47734 | 238670 | 47 | `e5acf06b26864542e558c3b5390fdb0a73df242cc6011bcd9aa56fab21270c81` |
| 2/49 | 47734 | 238670 | 47 | `52d59b32a61bcab467c7304254a88fe3c56d279701120a02249544b51f84715b` |
| 3/1 | 264703 | 264703 | 259 | `6b17f7cedbb58a6db2238014178ee1d35ad67509ea48a0f53a3f7f8675484ab1` |
| 3/5 | 264703 | 264703 | 259 | `734a145d57c0518f981e8d5bffb1ab9c7b2430ef399ccbd47699cc3bc8eed144` |
| 3/41 | 264703 | 264703 | 259 | `277d4b1c8d68e892cf6f49e42b1ab943e03c94ec08b796fe5c29c897741a2d76` |
| 3/45 | 264703 | 264703 | 259 | `7a4a5a019e86cc3b139bc79eb8cce83a49f1139ebb197c70afbbba7d86157a0c` |
