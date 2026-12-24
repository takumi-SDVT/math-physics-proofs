# Time-periodic closed universes with Λ > 0 and a massless scalar field

Takumi Ishii, 24 December 2026. Written with AI systems; the README of this repository says who did what. The status is given for each part. Nothing here is refereed.

## Question
Take Λ > 0, a real massless scalar φ and spherically symmetric metrics with spatial slices S³:
 R_ab = Λ g_ab + κ ∂_aφ ∂_bφ, □φ = 0.
Is there a smooth, globally regular, inhomogeneous solution for which the **metric is periodic in time** (there is T > 0 and an isometry carrying t to t+T), close to the Einstein static universe?
φ itself is **not** periodic: it grows by a constant each period, φ(t+T) = φ(t) + const, with φ̇ ≠ 0 everywhere. What repeats is the metric and dφ. Where dφ is timelike this is the same as a stiff fluid p = ρ.

## Linear modes (known)
Units: Λ = 2, radius 1. Spherical modes sin(Nχ)/sinχ, ω² = N² − 5 (H. Noh, J. Hwang, J. D. Barrow, Phys. Rev. D 101 (2020) 123527, arXiv:2003.14108, eq. (66), with c_s = 1). N = 3 has ω = 2. N² − 5 = 4j² only for N = 3, j = 1, so no other mode resonates. N = 1 has ω² = −4 (unstable), N = 2 is not present for a single scalar once the constraints and coordinates are used; it is also excluded by the reflection χ → π − χ.

## The constraint is not an obstruction
B. Losic and W. G. Unruh (Phys. Rev. D 71 (2005) 044011, arXiv:gr-qc/0408011) state that at second order an inhomogeneous mode must be accompanied by the growing homogeneous mode. Noh, Hwang and Barrow dispute it: they find the statement only for vanishing sound speed. We find that the claim fails for the scalar field, for the following reason.

1. *Conserved charge.* Q = ∫_{S³} π_φ, π_φ = √h n·∂φ, is conserved because φ → φ + const is a symmetry. The time–time constraint, integrated over the sphere at second order, reads (quadratic form in the first-order mode) + const·δ²Q = 0, since the lapse 1 is the Killing field ∂_t of the background and L_{∂t}φ = φ̇ ≠ 0. It determines δ²Q. It gives no condition on the first-order mode. In general terms: obstructions come from background Killing fields that also preserve φ; here these are the rotations so(4), and none of them is invariant under the SO(3) of spherical symmetry.
2. *Where, as we read it, the argument in Losic–Unruh goes wrong.* They remove the homogeneous part of δ²π_φ by a linear spatial coordinate change x^i → x^i + ∂^iM, using their eq. (38), ∫(2M Δδπ_φ + δ²π_φ) = 0. But π_φ is a density: they define it on p. 5 as π_φ ≡ ∂L/∂φ̇ = (√|g|/N)(φ̇ − N^iφ_{,i})(…)^{α−1}, with the factor √|g| included. Under a spatial change ξ it transforms by L_ξπ = ∂_i(ξ^i π), and every term, also at second order, is a total divergence: ∫δ²π_φ does not change. The expression in (38) keeps the transport part ξ^i∂_iδπ_φ (which gives ∫MΔδπ_φ after integration by parts) and leaves out π_φ ∂_iξ^i. A shift of the time slice does not help either, because ∂_tπ_φ is a divergence by the field equation. So the gauge used in the rest of their paper does not exist unless δ²Q = 0 already.
3. *Explicit data.* K_ij = 0, φ constant on the slice, h = ψ⁴·(round metric), ψ = 1 + eY, Y = sin3χ/sinχ, κπ² = R(h) − 2Λ. Both constraints hold exactly for small e. The first order is a pure N = 3 mode. `checks/check_constraint_data.py` (exact): the charge is Q = Q_0(1 − 40 e² + …), with no term of order e, and adding any homogeneous piece e²s to ψ does not change the coefficient −40, because Q is stationary at the static radius for homogeneous data. An AI system of another developer recomputed this from the three-dimensional curvature: Q/Q_0 = 1 − 40e² + 840e³ − 42210e⁴ + …, and found the transformation argument in 2 correct.

## Numerical solutions
`checks/periodic_scalar.py`, `checks/periodic_scalar_check.py`. Coordinates with t = φ; Fourier in time, cosines in χ; unknown frequency ω and charge q = Q/Q_0; Newton iteration from the linear mode. Amplitude ε, where ε = −2e in the notation above.

| ε | ω | q | largest error in the four Einstein equations | lapse between |
|---|---|---|---|---|
| 0.002 | 1.999681533694 | 0.999960024777 | 1.4e−12 | 0.970 and 1.029 |
| 0.005 | 1.998012649 | 0.999750965 | 1.6e−8 | 0.925 and 1.073 |
| 0.01 | 1.9920938 | 0.9990152 | 2e−5 | 0.848 and 1.143 |
| 0.015 | 1.98236 | 0.997826 | 8e−4 | 0.771 and 1.208 |

(9 time harmonics, 18 in χ.) The error column is an independent test: the curvature of the four-dimensional metric is computed from scratch and evaluated at 400 random points. At fixed ε it falls fast with resolution (ε = 0.002: 4.9e−9 with 6×12 terms, 1.4e−12 with 9×18). Fit: ω ≈ 2 − 79.64 ε², q ≈ 1 − 10 ε² (exact values −1991/25 and −10). The second number equals −40e² from the constraint calculation, which used none of the numerics.

The table shows approximate solutions, not that a true solution exists. Small divisors could still make the true answer depend on ω, with solutions only for a Cantor set of amplitudes; a truncated computation at small amplitude does not see this.

## What is proved and what is not
- **Proved on paper:** a formal power series in ε, periodic at every order, exists and is unique: `formal_series_theorem.md`. It gives ω = 2 − (1991/25)ε² − …, q = 1 − 10ε² − …, and agrees with the numerical solution to 12 digits at ε = 0.002.
- **Proved on paper:** this series diverges for every ε ≠ 0: `divergence_theorem.md`. The agreement to 12 digits above does not contradict this. A divergent series can be very accurate when it is cut off at a suitable order.
- **Not proved:** whether a true solution exists. The system is quasilinear and small divisors appear. There is a further obstacle, specific to N = 3. Light crosses the sphere from pole to pole in the time π, which is the period of the static mode, so a radial light ray meets the oscillation at the same phase again and again. The map "position after one period" on radial rays then has two fixed points, one attracting and one repelling. On the numerical solutions above, at ε = 0.002, 0.005, 0.01 and 0.015, its slopes there are close to 1 ∓ 4πε (`checks/light_rays.py`; numerical, not a proof). A map with such points is not conjugate to a rotation, so the usual step of reducing the principal part to constant coefficients fails for every small ε at which the true solution would look like these. At ε = 0.02, 0.03 and 0.04 the error of our numerical solutions stops falling when the resolution is raised (at about 3.5·10⁻⁷, 5·10⁻⁵ and 3·10⁻⁴; programs not included, and some of these runs had not fully converged). This points towards no smooth periodic solution, with an obstruction of the size e^{−π/(8ε)}, far too small to be seen at ε = 0.002. It is not a proof. We do not know whether true solutions exist.

## Literature
A check made with an AI system with web search found no construction and no exclusion for Λ > 0 or closed slices. All exactly periodic Einstein–scalar solutions found there have Λ < 0 and are perturbative or numerical (Maliborski–Rostworowski, arXiv:1303.3186; Fodor–Forgács–Grandclément, arXiv:1503.07746). Losic–Unruh and Noh–Hwang–Barrow were read at the places quoted. Papers citing these two were looked at by title only. MathSciNet and Google Scholar were not searched.
