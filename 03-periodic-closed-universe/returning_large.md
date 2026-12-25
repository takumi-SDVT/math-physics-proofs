# Closed universes that return: large amplitude (computer-assisted)

Takumi Ishii, 25 December 2026. Written with AI systems; the README of this repository says who did what. Status: computer-assisted proof, all computations done. **This file has not been read by a second AI system**, unlike the others. Continues `returning_small.md` (setting, equations (1)–(3), families L, P, R).

**Theorem R2.** With the notation of `returning_small.md`:
 (P) for every d ∈ (0, 0.77] there is a solution of type P: v = 0 and x_1 − x_2 = d at τ = 0, x_1 and x_2 exchanged after half a period;
 (R) for every d ∈ (0, 0.32] there is a solution of type R: x_1 − x_2 = x_1 − x_3 = 3d/2 at τ = 0, the axes permuted cyclically after a third of a period.
In both cases the metric is smooth, periodic and not static, φ′ = √C > 0 for all times, and the solutions form one analytic family that starts at the static universe.
At the end of the ranges the ratio of two axes reaches e^{0.77} > 2.15 (P) and e^{0.48} > 1.61 (R). As in the small case only the metric returns, φ grows in every period.

*Method.* Write x = d·X, w = √8. With E_f = (e^{d f·X} − 1)/d for the six forms f = (2,−2,−2), (−2,2,−2), (−2,−2,2), (−2,0,0), (0,−2,0), (0,0,−2) equation (1) becomes polynomial,
 X_i″ = −d S X_i′ − 2(E_i − E_j − E_k) − 4E_{3+i}, E_f′ = (f·X′)(1 + dE_f), S = ΣX_i′,
and d = 0 is the linear problem. So d = 0 needs no separate treatment. The conditions at τ = h (`returning_small.md`), divided by d, are three equations G(p_1,p_2,h;d) = 0 for the two free initial values p_1, p_2 and h (P: X = (p_1+½, p_1−½, p_2); R: X = (p_1+1, p_1−½, p_1−½), X′ = w p_2(0,1,−1)).
 1. *Enclosures.* The solution and its derivatives with respect to p_1, p_2, d are enclosed in ball arithmetic (Arb): in each time step first a box W with u + [0,Δ]·f(W) ⊂ W (Picard), then a Taylor polynomial of degree 9 with the Lagrange remainder of order 10 evaluated on W. After every step the enclosure of the values is intersected with the mean value form about the centre of the parameter box.
 2. *Krawczyk test.* [0,d_max] is divided into intervals. On each one take a linear approximation (p,h)^*(d) of the solution, a box Z of radii r around it, and the approximate inverse A of DG. If (p,h)^* − A·G((p,h)^*;d) + (1 − A·DG(Z;d))(Z − (p,h)^*) lies in the interior of Z for all d in the interval at once, then for each such d there is exactly one zero in Z, and DG is invertible there. So the zero depends analytically on d.
 3. *Gluing.* At the common end point of two neighbouring intervals the zero is enclosed once more in a tiny box, which lies in the uniqueness boxes of both (`large_glue.py`: 1039 junctions for P, 148 for R, no failure). So the pieces form one family.
 4. C > 0 at τ = 0 is read off from the same boxes; C′ = −2SC gives C > 0 for all times.
 5. At d = 0 the family passes through the zero of the linear problem found in `returning_small.md`; so it is the family of Theorem R1.
The largest interval has width 0.012, the smallest about 10^{-4}; min C ≥ 5·10^{-4} on (0,0.77] and ≥ 8·10^{-4} on (0,0.32].
Programs, in `checks/returning/`: `large_proof.py` (method), `large_proof_run.py` (runs), `large_glue.py`, data in `large/*.jsonl`. Test of the enclosures against an independent integrator at random points: no violation.

*Not proved.* Beyond these values of d; the instability for large d (only numerical).

**Known results**: see `returning_small.md`. In a search with an AI system and in the papers read by us no proof of large periodic solutions with a scalar field was found; this is a statement about what was searched, not a claim of novelty.
