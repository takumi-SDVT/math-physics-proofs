# Six points of zero force, and where they first appear

Takumi Ishii, 24 December 2026. Written with AI systems; the README of this repository says who did what. The status is given for each part. Nothing here is refereed.

## Setting
V(x) = −Σ m_i (1 + αe^{−μ|x−a_i|})/|x−a_i|, three positive masses at fixed points a_i of a plane, not on a line, α ≥ 0, μ > 0. All zeros of ∇V lie in the plane. (In `proof.md` the potential has the opposite sign, so maxima of V here are minima there.) If all zeros are nondegenerate, then (saddles) − (local maxima of V in the plane) = 2, so there are 2 + 2e zeros, e = number of local maxima. More than four zeros means e ≥ 2.

## Proved
- **At most four zeros for 0 ≤ α ≤ 3175**: `proof.md` (paper proof).
- **Six zeros exist for α = 10⁶**: `checks/check_six_interval.py` with the data in `checks/six_example.json`. Interval arithmetic (Krawczyk test) shows that each of six disjoint boxes contains exactly one zero and that det Hess V has a definite sign there: four saddles and two local maxima. Units μ = 1; positions about (−1.75, 16.65), (−16.77, −12.18), (855, −518), masses about 1 : 2.537 : 6559. It is not proved that there are only six. The proof relies on the interval arithmetic of the Python library mpmath.

## Numerical only: the threshold
Two local maxima are born from one when, at a zero of ∇V, the Hessian is degenerate and the third derivative along the null direction and the reduced fourth derivative both vanish. Minimising α over all such configurations gives:
- **Isosceles triangles:** α = 1.92477·10⁸ (`checks/threshold_sym.py`), base·μ = 37.577, height/base = 0.99862, m_1/m_2 = 0.0605.
- **All triangles:** the minimum is not attained. The third mass goes to infinity, and the infimum is **α_c ≈ 5.17623·10⁵** (`checks/threshold_gen.py`, `checks/limit_uniform.py`): two masses with ratio 3.5306 at distance 30.798/μ in a uniform outer field.
- Six zeros at α = 6.31·10⁵, in double precision (`checks/six_low_alpha.py 5.8 1e4`).

To look for other mechanisms, `checks/minima.cpp` was used to find random configurations with two maxima (four seeds, 18 configurations printed, α between 10¹⁴ and 10²⁵). `checks/pair_descend_random.py` deforms each of them so as to lower α while keeping two separate maxima. All 18 moved towards one of the two families above, and none went below α_c; the lowest value reached was 6.35·10⁵. Started from the example at 6.31·10⁵ (`checks/pair_descend.py`), the descent reaches 5.50·10⁵.

So the evidence is that a fifth zero first appears at α_c. This is not a proof. Two separate maxima could in principle appear in another way below α_c, and the random search does not exclude it.

## Open
Is α_c = 5.1762…·10⁵ the largest value such that there are at most four zeros for every α below it, for all masses, triangles and μ? `proof.md` stops at 3175 because the convexity it uses fails there. For larger α a proof must use the shape of the triangle and not only the force law.
