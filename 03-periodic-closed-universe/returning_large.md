# Closed universes that return: large amplitude (computer-assisted)

Takumi Ishii, 25 December 2026. Written with AI systems; the README of this repository says who did what. Status: computer-assisted proof, done twice with separate programs. An AI system of another developer (Antigravity, Google) rederived the argument and proved the theorem again with its own program `prove_r2.cpp`; it found no fatal error, and the explanations it asked for are included. We compiled and ran its program again and read its verification part. No human expert has read this. Continues `returning_small.md` (setting, equations (1)–(3), families L, P, R).

**Theorem R2.** With the notation of `returning_small.md`:
 (P) for every d ∈ (0, 0.77] there is a solution of type P: v = 0 and x_1 − x_2 = d at τ = 0, x_1 and x_2 exchanged after half a period;
 (R) for every d ∈ (0, 0.32] there is a solution of type R: x_1 − x_2 = x_1 − x_3 = 3d/2 at τ = 0, the axes permuted cyclically after a third of a period.
In both cases the metric is real analytic, periodic and not static, φ′ = √C > 0 for all times, and the solutions form one family, analytic in d, that starts at the static universe and contains the small solutions of Theorem R1. The minimal period is 4h (P), 6h (R).
At τ = 0 the ratio of two axes at the end of the ranges is e^{0.77} > 2.15 (P) and e^{0.48} > 1.61 (R). As in the small case only the metric returns, φ grows in every period.

## Proof
**The equations, also for d = 0.** Write x = dX, V = X′, ω = √8, S̃ = ΣX_i′. For the six forms f = (2,−2,−2), (−2,2,−2), (−2,−2,2), (−2,0,0), (0,−2,0), (0,0,−2) put E_f = (f·X)φ_1(d f·X) with the entire function φ_1(z) = Σ z^n/(n+1)!; for d ≠ 0 this is (e^{d f·X} − 1)/d. Then (1) becomes
 X_i″ = −d S̃ X_i′ − 2(E_i − E_j − E_k) − 4E_{3+i}, E_f′ = (f·X′)(1 + dE_f).
We solve this polynomial system for (X,V,E) with the initial values E_f(0) = (f·X(0))φ_1(d f·X(0)). The difference ψ = E_f − (f·X)φ_1(d f·X) satisfies ψ′ = d(f·X′)ψ, ψ(0) = 0, so ψ = 0 for every d, also d = 0. At d = 0 we get E_f = f·X and the linear problem X_i″ = −8X_i + 4ΣX_j. The programs evaluate φ_1 and φ_1′ by their series with a bound of the remainder, so intervals of d that contain 0 are allowed.
 The conditions at τ = h of `returning_small.md`, divided by d, are three equations G(y;d) = 0 for y = (p_1,p_2,h), where
 P: X(0) = (p_1+½, p_1−½, p_2), V(0) = 0; R: X(0) = (p_1+1, p_1−½, p_1−½), V(0) = ω p_2(0,1,−1).
 G is real analytic where the solution exists on [0,h].

**1. Enclosures.** The solution and its derivatives with respect to p_1, p_2 and d are enclosed step by step: first a box W with u + [0,Δ]·F(W) ⊂ W (Picard), the same for the variational equations, then a Taylor polynomial with the Lagrange remainder evaluated on W. After each step the enclosure of the values is intersected with the mean value form about the centre of the parameter box. The end time h varies in an interval; the last step has an interval as its length, and Picard's box covers all times in it.
**2. Krawczyk test.** [0,d_max] is divided into intervals I. On I take a linear approximation y^*(d) of the solution, a box B = Π[−r_i,r_i] and an approximate inverse A of DG. The programs verify for all d ∈ I at once
 −A·G(y^*(d);d) + (1 − A·DG(y^*(d)+B;d))B ⊂ int B.
Then for each d ∈ I there is exactly one zero y(d) of G in y^*(d)+B, it is an interior point, and DG is invertible there. By the analytic implicit function theorem and uniqueness, y is analytic on I.
**3. Gluing.** Neighbouring intervals have exactly the same end point d_k (a floating point number), and the last end point is ≥ d_max. At each d_k the zero is enclosed once more in a tiny box, which lies in the uniqueness boxes of both sides. So both give the same zero, and by the implicit function theorem at d_k the two pieces are parts of one analytic curve.
**4. Start.** At d = 0 the exact zeros of the linear problem, (0,0,π/2ω) for P and (0,√3/2,π/3ω) for R, lie inside the uniqueness box of the first interval. So the curve starts there, and by the uniqueness in the implicit function theorem it is the family of Theorem R1.
**5. Conclusion.** h(d) > 0 in all boxes. By uniqueness for (1), the solution coincides with its images under the reflections at τ = 0 and τ = h, so it continues to ℝ as an analytic solution with the period 4h or 6h. C(0) > 0 is enclosed on every interval; (V²C)′ = 0 with V = e^{x_1+x_2+x_3} gives C > 0 for all times, and φ′ := +√C solves (2) and (3). As x_1(0) > x_2(0) and x_1(h) = x_2(h), the metric is not static, by the argument with the level sets of φ in `returning_small.md`. The second program also verifies x_1 > x_2 on [0,h) for P and x_1 > x_2 > x_3 on (0,h) for R. By the reflections, x_1 − x_2 is then positive exactly on (−h,h) modulo 4h for P, and for R the six orderings of the axes follow each other, each once in 6h. So the periods 4h and 6h are minimal.
 e^{0.77} and e^{0.48} are bounded from below by partial sums of the series. ∎

**The two programs** (in `checks/returning/`):
| | `large_proof.py` | `prove_r2.cpp` (Antigravity) |
|---|---|---|
| arithmetic | balls, 80 bits (Arb) | double precision, all operations rounded outwards |
| order in time | 9, remainder of order 10 | 11, remainder of order 12 |
| intervals P / R | 1040 / 149 | 985 / 175 |
| junctions, no failure | 1039 / 148 | 984 / 174 |
| C(0) ≥ (P / R) | 5·10⁻⁴ / 8·10⁻⁴ | 5.0·10⁻³ / 1.35·10⁻² |
| C(τ) ≥ for all τ (P / R) | not computed | 3.9·10⁻³ / 1.13·10⁻² |
| range proved | [0,0.77], [0,0.32] | [0,1577/2048], [0,1311/4096] |
For the first program the runs are in `large_proof_run.py`, the gluing in `large_glue.py`, step 4 and h > 0 in `large_anchor.py`; the intervals have widths between 7·10⁻⁵ and 0.0079.

## Numerical only (not proved)
- The families end at C = 0, where they reach the solutions without matter of `returning_vacuum.md` (d = 0.77127 for P, 0.32147 for R). Beyond, φ′² would be negative.
- *Instability for large d.* One multiplier of the monodromy matrix stays large along both families. For R a second pair of multipliers leaves the unit circle at −1 for d ≈ 0.189. This suggests that a family with twice the period branches off there. For P the second pair is real and positive for all d tried.
- For R the largest ratio of two axes occurs between τ = 0 and τ = h; it is 1.647 for d = 0.32.

**Known results**: see `returning_small.md`. In a search with an AI system and in the papers read by us no proof of large periodic solutions with a scalar field was found; this is a statement about what was searched, not a claim of novelty.
