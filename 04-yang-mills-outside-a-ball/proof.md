# Spherically symmetric SU(2) Yang–Mills outside a ball: periodic implies static

Takumi Ishii, 24 December 2026. Written with AI systems; the README of this repository says who did what. Status: proof on paper, not refereed, not checked in Lean. An AI system of another developer (Gemini, Google) rederived the theorem and, separately, the corollary. It found no error in the theorem, four places with missing justification (steps 1, 2, 4, 5), and one wrong remark on other lifts of the rotations next to the corollary. All are repaired here; the repaired proofs for m = 0 and m ≥ 2 have not been read by the outside system again.

## Statement

Connections are anti-Hermitian: A = −i(…)·σ/2 up to the sign of a, and gauge transformations act by A^g = gAg^{−1} − (dg)g^{−1}. For the standard action of the rotations (rotate x by h ∈ SU(2) and conjugate by h), spherically symmetric SU(2) connections reduce to a complex w(t,r) and an abelian field a on r > R, with D_μ = ∂_μ + i a_μ, f = ∂_t a_r − ∂_r a_t, Q = r²f and reduced Lagrangian

  ½ r²f² + |D_t w|² − |D_r w|² − (1−|w|²)²/(2r²).

Equations:
 (E1) D_r²w = D_t²w − N, N = w(1−|w|²)/r²;
 (E2) ∂_r Q = −2 Im(w̄ D_t w), ∂_t Q = −2 Im(w̄ D_r w).

**Theorem.** Let (w,a) be a smooth solution on ℝ × (R,∞) with
 (i) sup_t ∫_{r>R'} ( |D_t w|² + |D_r w|² + Q²/r² + (1−|w|²)²/r² ) dr < ∞ for R' > R, and
 (ii) for some T > 0, (w,a)(t+T,·) and (w,a)(t,·) are related by a smooth U(1) gauge transformation: w(t+T,r) = e^{iχ(t,r)}w(t,r), a_μ(t+T,r) = a_μ(t,r) − ∂_μχ(t,r).
Then (w,a) is gauge equivalent to a t-independent solution. Nothing is assumed at r ≤ R; electric charge is allowed.

**Corollary (SU(2) form).** Let A be a smooth SU(2) connection on ℝ × {|x| > R}, invariant under some lift of the rotation group to the bundle, that solves the Yang–Mills equations, with sup_t ∫_{|x|>R'} (|E|²+|B|²) dx < ∞ for R' > R, and A(t+T,x) = A^g(t,x) for some T > 0 and some smooth g : ℝ × {|x|>R} → SU(2), not assumed symmetric. Then A is gauge equivalent to a t-independent connection. (Proof after step 7.)

## Proof

C denotes constants independent of t and of r ≥ R' (fixed). All decay statements are for large r.

**1. Gauge.** Take a_r = 0. Then ∂_r a_t = −Q/r². By (i) and Cauchy–Schwarz, ∫_r^∞ |Q|/s² ds ≤ C r^{−1/2}, so a_t(t,r) converges as r → ∞, uniformly in t, to some a_∞(t) = a_t(t,R') − ∫_{R'}^∞ Q s^{−2} ds.

*a_∞ is C¹.* We have ∂_tQ = −2 Im(w̄w_s) and, by step 2 (which uses only (i) and periodicity of |w|, not the present step), ∫_M^∞ |w||w_s| s^{−2} ds ≤ C (∫_M^∞ s^{−10/3}ds)^{1/2}(∫_M^∞ |w_s|²ds)^{1/2} ≤ C M^{−7/6}. The tails tend to 0 uniformly in t, so the integral may be differentiated in t.

The remaining gauge freedom depends on t only. Use e^{i∫a_∞dt}, which is C² in t, to make the limit 0. After this w is C² and a is C¹ in t, both smooth in r; only D_t²w, ∂_ta and one more r-derivative are used below. So a := a_t = ∫_r^∞ Q/s² ds, |a| ≤ C r^{−1/2}. The gauge transformation in (ii) now preserves a_r = 0, so χ = χ(t), and letting r → ∞ in a(t+T) = a(t) − χ′(t) gives χ′ = 0. So w(t+T) = e^{iθ}w(t), a(t+T) = a(t).

**2. Growth of w.** |w|³ is C¹, and ∂_r(|w|³/r) ≤ 3(|w|²/r)|D_rw| − |w|³/r² ≤ 3(|w|²/r)|D_rw|. (An upper bound is all we need; the last term has the favourable sign.) Here |w|²/r ≤ |1−|w|²|/r + 1/r and D_rw are in L²([R',∞),dr) with norms bounded uniformly in t. Integrate from R' to r. The boundary term |w(t,R')|³/R' is bounded uniformly in t because |w(·,R')| is continuous and T-periodic by (ii). So |w| ≤ C r^{1/3}, uniformly in t. No limit of |w| as r → ∞ is assumed or needed.

**3. Splitting.** Let α(r) be the time average of a and β = a − α. Then α′ = −Q_0/r² with Q_0 the average of Q. So
 α′ ∈ L¹(dr), |α| ≤ C r^{−1/2}.
Moreover ∂_tβ = ∫_r^∞ ∂_tQ/s² ds, so |∂_tβ| ≤ C∫ s^{1/3−2}|w_s| ds ≤ C r^{−7/6}, and since β has mean zero |β| ≤ C r^{−7/6}.
 - If θ ∈ 2πℤ, let w_0(r) be the time average of w and w̃ = w − w_0.
 - If θ ∉ 2πℤ, let w_0 = 0 and w̃ = w.
In both cases the time frequencies of w̃ stay at distance ≥ δ > 0 from 0. Also |w_0|, |w̃| ≤ C r^{1/3} and w_0′ ∈ L²(dr).

Write ‖·‖ for the L² norm over one period, D = ∂_t + iα, and
 F(r)² = ‖w̃_r‖² + ‖D w̃‖².
For large r, |α| ≤ δ/2, hence ‖w̃‖ ≤ C F, ‖∂_t w̃‖ ≤ C F, sup_t|w̃| ≤ C F.
F ∈ L²(dr): Dw = D_tw − iβw with |βw| ≤ C r^{−5/6}, and Dw̃ is a projection of Dw.

**4. Evolution in r.** D_t²w = D²w + iβ_t w + 2iβ Dw − β²w. So w̃_rr = D²w̃ + G̃, where G̃ is the projection of G = iβ_t w + 2iβ Dw − β²w − N onto the frequencies of w̃. D is skew-adjoint on the relevant functions of t, so
 (F²)′ = 2Re⟨w̃_r, G̃⟩ + 2Re⟨Dw̃, iα′w̃⟩, hence |(F²)′| ≤ 2F(‖G̃‖ + C|α′|F).
Applying this to (F²+η²)^{1/2} and letting η → 0 gives, also across zeros of F,
 |F(r_2) − F(r_1)| ≤ ∫_{r_1}^{r_2} (‖G̃‖ + C|α′|F) dr. We write this as |F′| ≤ ‖G̃‖ + C|α′|F.
The Coulomb term α ~ 1/r has cancelled; only α′ appears.

**5. The non-local term.** Let S(r) = sup_{s ≥ r} F(s).
*S is finite and F → 0.* By step 3 and |w| ≤ C r^{1/3}, ‖G̃‖ ≤ C + g_1F with g_1 → 0, so |F′| ≤ C_1 + C_2F + C_3|α′|F in the integrated sense, with F ∈ L² and α′ ∈ L¹. Suppose F(r_n) ≥ ε for a sequence r_n → ∞. If F ≥ ε/2 on all of [r_n,∞), then F ∉ L². Otherwise let r* > r_n be the first point with F(r*) = ε/2 and a the last point in [r_n,r*) with F(a) = ε. On [a,r*] we have F ≤ ε, so ε/2 ≤ (C_1+C_2ε)(r*−a) + C_3ε∫_{r_n}^∞|α′|. For large n the last term is < ε/4, so r*−a ≥ δ_ε > 0 with δ_ε independent of n, and ∫_{r_n}^{r_n+δ_ε}F² ≥ ε²δ_ε/4. This contradicts F ∈ L². So F → 0, and S is finite.
*Claim:* ‖β_t‖ ≤ C r^{−3/2} S(r). We have β_t = −2∫_r^∞ [Im(w̄w_s)]_osc s^{−2} ds, where [·]_osc removes the time average (it may be taken inside the integral by Fubini, since ∫_r^∞∫_0^T|w||w_s|s^{−2} dt ds < ∞ by step 1), and
 Im(w̄w_s) = Im(w̄_0w_0′) + ∂_s Im(w̄_0w̃) − Im(w̄_0′ w̃) + Im(conj(w̃) w_0′) + Im(conj(w̃) w̃_s).
The first term is independent of t. The second is integrated by parts:
 ∫_r^∞ ∂_s Im(w̄_0w̃) s^{−2} ds = −Im(w̄_0w̃)(r) r^{−2} + 2∫_r^∞ Im(w̄_0w̃) s^{−3} ds,
of norm ≤ C r^{1/3−2}S. The third and fourth are ≤ C S ∫_r^∞ |w_0′| s^{−2} ds ≤ C r^{−3/2}S. The last is ≤ C∫ F² s^{−2} ds ≤ C S r^{−3/2}‖F‖_{L²}. This proves the claim. Since β has mean zero, sup_t|β| + ‖β‖ ≤ C r^{−3/2}S too.

**6. Closing.** For large r,
 - ‖β_t w‖ ≤ C r^{1/3−3/2} S = C r^{−7/6} S;
 - ‖β Dw̃‖ ≤ C r^{−7/6}F, ‖β α w_0‖ ≤ C r^{−3/2−1/2+1/3}S;
 - ‖β²w‖ ≤ C r^{−7/6−3/2+1/3} S;
 - ‖N(w) − N(w_0)‖ ≤ C r^{−2}(1+r^{2/3})‖w̃‖ ≤ C r^{−4/3}F.
So |F′| ≤ g(r)S(r) with g ∈ L¹(dr). As F → 0, F(r) ≤ ∫_r^∞ gS ds ≤ S(r)∫_r^∞ g ds, and taking the supremum over larger radii, S(r) ≤ S(r)∫_r^∞ g ds. For r so large that ∫_r^∞ g < 1, S(r) = 0. So w̃ = 0 and β = 0 for r ≥ r_0.

**7. Down to r = R.** On a compact interval [R', r_0] use F_1² = F² + ‖w̃‖² instead of F². The same estimates, with constants depending on the interval and with β_t given by an integral over [r, r_0], give |F_1′| ≤ C sup_{[r,r_0]}F_1. (At zeros of F_1 use the same regularisation as in step 4.) On intervals of length < 1/C this forces F_1 = 0, and finitely many steps reach R'. So w̃ = 0 and β = 0 for all r > R, and w = w_0(r), a = α(r). ∎

If θ ∉ 2πℤ the conclusion is stronger: w = 0, the Dirac monopole with constant electric charge.

**Proof of the corollary.** First take the standard action. The energy hypothesis is (i): with an invariant norm on su(2),
 ∫_{|x|>R'}(|E|²+|B|²)dx = 4π∫_{R'}^∞ (Q²/r² + 2|D_tw|² + 2|D_rw|² + (1−|w|²)²/r²) dr,
which lies between 4π and 8π times the integral in (i). Work in the gauge in which A is invariant under ρ_h, h ∈ SU(2): rotation of space by h together with conjugation by the constant h. Let B(t,x) = A(t+T,x), as a connection in space-time, so B = A^g with A^g = gAg^{−1} − (dg)g^{−1}. A and B are ρ-invariant, so applying ρ_h gives A^g = A^{ρ_hg}. Hence k_h := g^{−1}·ρ_hg fixes A, that is, it is a covariantly constant map into SU(2). The group Stab(A) of these is the centraliser of the holonomy group: ±1, a circle, or SU(2).
 - *Stab(A) = {±1}.* k_h is continuous in h and k_1 = 1, so k_h = 1 and g is equivariant: g(t,h·x) = h g(t,x) h^{−1}. At x the value g commutes with the rotations about x̂, so g = c + i s x̂·σ with c² + s² = 1. Here c = ½tr g and s = tr(x̂·σ g)/(2i) are smooth, and by equivariance they depend on (t,r) only. The (t,r) strip is simply connected, so the smooth map (c,s) to the circle lifts: c = cos(χ/2), s = sin(χ/2) with χ smooth, also where g = ±1. So g = exp(iχ(t,r) x̂·σ/2). It acts by w → e^{iχ}w, a_μ → a_μ − ∂_μχ, so (ii) holds and the theorem applies. The U(1) gauge transformation e^{iψ(t,r)} that the theorem provides also has a smooth ψ on the strip, and exp(iψ x̂·σ/2) is a smooth SU(2) gauge transformation that makes A independent of t.
 - *Stab(A) is a circle.* Then there is a covariantly constant Lie-algebra valued Φ with |Φ| = 1, unique up to sign. ρ_hΦ is another one, so ρ_hΦ = Φ by continuity in h. So Φ = ± x̂·σ (normalised). D(x̂·σ) = 0 in the angular directions forces w = 0. Then (E2) gives Q = const and the field is the Dirac monopole with constant electric charge, which is static in a suitable gauge.
 - *Stab(A) = SU(2).* Then A is flat, and trivial since the exterior region is simply connected. It is static in a suitable gauge.
 ∎

**Other lifts of the rotations.** The bundle is trivial, because SU(2)-bundles over S² are. An action of the rotations (through SU(2)) on it is fixed, up to equivalence, by the homomorphism λ_m = diag(e^{imθ}, e^{−imθ}), m = 0, 1, 2, …, from the stabiliser U(1) of a point of S² to SU(2). By Wang's theorem, an invariant connection consists of values of A_t, A_r in the part of su(2) of weight 0, and of an angular part that intertwines weight ±1 with the weights 0, ±m of su(2). The action used so far is m = 1. In the other cases neither the energy bound nor periodicity is needed.
 - *m = 0.* The angular part is 0, and A_t, A_r are arbitrary su(2)-valued functions of (t,r); they need not commute. The magnetic field vanishes, so this is not a monopole. The Yang–Mills equations say that q := r²F_tr satisfies D_tq = D_rq = 0. So |q| is constant. If q = 0, then A is flat, hence trivial. If q ≠ 0, the map q/|q| from the contractible (t,r) strip to S² lifts to SU(2), so a smooth gauge transformation u(t,r) makes q a constant multiple of a fixed T_3. Then [A_t,T_3] = [A_r,T_3] = 0, the connection is abelian, and as in the circle case it is gauge equivalent to the static Coulomb field.
 - *m ≥ 2.* The angular part has no free component; it is that of the monopole of magnetic charge m, independent of t and r. A_t and A_r are multiples of its covariantly constant unit field Φ_m (a smooth map of degree m on S²). There is no charge current, so r²f = const, and a gauge transformation exp(iχ(t,r)Φ_m/2) gives the static potential const/r.

So the corollary holds for every m.

## Checks
- `checks/check_spherical_identities.py`: (E1), (E2), the expansion of D_t²w and the splitting of the current, exact.
- `checks/check_su2_reduction.py`: starts from the SU(2) connection written out with 2×2 matrices and checks, exactly, that the full Yang–Mills equations are (E1), (E2), that the energy density is the one used in the corollary, that g = exp(iχ x̂·σ/2) acts on (w,a) as stated, and that D(x̂·σ) = 0 forces w = 0.

These programs check identities. The estimates in steps 1–7 are checked by reading only.

## What the proof uses
- Energy at infinity: the statement fails without it (linear example cos(ωt)sin(ωr) in the abelian or scalar analogue).
- A null structure: the oscillating part of the charge current is a total r-derivative up to terms with the integrable factor |w_0′|. Without it the non-local potential β would have size 1/r and the argument would lose a logarithm.
- Spherical symmetry: there is no angular term Λ/r². With it, F′ contains 2⟨Λw̃,w̃⟩/r³-type terms that are not controlled by g ∈ L¹, and a Kato-type weight is needed.

## Known results next to this

The literature check was made with an AI system with web search, and by us among the papers citing the older ones. "Read" means read by us or by the check; what was not opened is marked.

- **Regular in all of space.** S. Coleman, *There are no classical glueballs*, Commun. Math. Phys. 55 (1977) 113; R. Weder, *Absence of classical lumps*, Commun. Math. Phys. 57 (1977) 161; S. Coleman, L. Smarr, Commun. Math. Phys. 56 (1977) 1; H. Pagels, *Absence of periodic solutions to scale invariant classical field theories*, Phys. Lett. B 68 (1977) 466 (abstract only). They use a virial identity over full balls. Cutting out r ≤ R′ leaves an inner boundary term of no fixed sign, and their conclusion F = 0 is false outside a ball (Coulomb field). They do not treat the exterior.
- **Finite energy cannot be dropped.** Y. Kim, B.-H. Lee, D. G. Pak, T. Tsukioka, arXiv:1605.09155: the equation w_tt − w_rr = w(1−w²)/r² has a numerical standing wave, periodic in t and regular at r = 0, of finite energy density and infinite total energy.
- **Gravity.** S. Alexakis, V. Schlue, J. Differential Geom. 108 (2018) 1, arXiv:1504.04592: a time-periodic asymptotically flat vacuum metric is stationary near infinity (Theorem 1.1). This is a result about the exterior of a large ball.
- **Einstein–matter.** M. Dafermos, gr-qc/0210025 (as reported by the check): periodic spherical black holes are Schwarzschild or Reissner–Nordström for certain matter models. The argument uses the horizon and does not cover SU(2) Yang–Mills.
- **Decay for small data.** P. P. Schirmer, *Decay estimates for spherically symmetric Yang–Mills fields in Minkowski space-time*, Ann. Inst. H. Poincaré C 10 (1993) 481: small data regular on all of space, no charge.

OpenAlex lists 145 works that cite Coleman, Weder, Pagels or Coleman–Smarr. We looked at all titles and the abstracts that are given. None states an exterior or spherical "periodic implies static" theorem. The nearest, by abstract only: M. Magg, J. Math. Phys. 19 (1978) 991; R. Hong Tuan, Phys. Rev. Lett. 44 (1980) 848 and Phys. Lett. B 99 (1981) 349 (exponential decay is assumed there); H. Hu, Lett. Math. Phys. 22 (1991) 267; L. V. Kapitanskii, Zap. Nauchn. Sem. LOMI 152 (1986) 55–66 (scalar equations). We could not open the full texts of Magg and Kapitanskii. MathSciNet and Google Scholar were not searched.

## What this does not show
Nothing is claimed without spherical symmetry. There the question "periodic outside a ball implies static outside the ball" is open as far as we know.
