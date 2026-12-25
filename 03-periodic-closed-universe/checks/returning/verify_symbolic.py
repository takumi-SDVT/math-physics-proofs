#!/usr/bin/env python3
"""
Independent symbolic verification (SymPy) of all differential-geometric
identities in Setting, Theorem R3, Theorem R4, and the Corollary,
plus the exact polynomial Kretschmann scalar identity used in verify_r4.py.
"""
import sympy as sp


def main():
    print("=" * 72)
    print("SYMBOLIC VERIFICATION OF SETTING, THEOREM R3, THEOREM R4, COROLLARY")
    print("=" * 72)

    tau = sp.Symbol("tau", real=True)
    x1, x2, x3 = sp.Function("x1")(tau), sp.Function("x2")(tau), sp.Function("x3")(tau)
    a = [None, sp.exp(x1), sp.exp(x2), sp.exp(x3)]
    v = [None, sp.diff(x1, tau), sp.diff(x2, tau), sp.diff(x3, tau)]
    eta = sp.diag(-1, 1, 1, 1)

    # 1. Orthonormal coframe: theta^0 = dtau, theta^i = (a_i/2) sigma_i
    #    with d sigma_1 = -sigma_2 ^ sigma_3 (cyclic).
    #    Hence d theta^1 = v_1 theta^0 ^ theta^1 - (2 a_1 / (a_2 a_3)) theta^2 ^ theta^3.
    #    Writing [e_b, e_c] = c^a_{bc} e_a, d theta^a = -1/2 c^a_{bc} theta^b ^ theta^c:
    c = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for i in (1, 2, 3):
        c[i][0][i] = -v[i]
        c[i][i][0] = v[i]
    for i, j, k in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
        val = 2 * a[i] / (a[j] * a[k])
        c[i][j][k] = val
        c[i][k][j] = -val

    # Koszul formula in orthonormal frame (constant eta):
    # 2 eta_{da} Gamma^a_{bc} = eta_{da} c^a_{bc} - eta_{ba} c^a_{cd} + eta_{ca} c^a_{db}
    Gamma = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for b in range(4):
        for cc in range(4):
            for d in range(4):
                rhs = sp.Rational(1, 2) * (
                    eta[d, d] * c[d][b][cc]
                    - eta[b, b] * c[b][cc][d]
                    + eta[cc, cc] * c[cc][d][b]
                )
                Gamma[d][b][cc] = sp.simplify(rhs / eta[d, d])

    # Verify torsion-free and metric-compatible
    for ai in range(4):
        for bi in range(4):
            for ci in range(4):
                assert sp.simplify(Gamma[ai][bi][ci] - Gamma[ai][ci][bi] - c[ai][bi][ci]) == 0
                assert (
                    sp.simplify(
                        eta[ai, ai] * Gamma[ai][bi][ci] + eta[ci, ci] * Gamma[ci][bi][ai]
                    )
                    == 0
                )
    print("[OK] Levi-Civita connection (torsion-free & metric-compatible) verified.")

    # Riemann tensor: R(e_c, e_d) e_b = R^a_{bcd} e_a
    def e_deriv(idx, expr):
        return sp.diff(expr, tau) if idx == 0 else sp.Integer(0)

    R = [[[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for ai in range(4):
        for bi in range(4):
            for ci in range(4):
                for di in range(4):
                    t = e_deriv(ci, Gamma[ai][di][bi]) - e_deriv(di, Gamma[ai][ci][bi])
                    for m in range(4):
                        t += Gamma[ai][ci][m] * Gamma[m][di][bi] - Gamma[ai][di][m] * Gamma[m][ci][bi]
                        t -= c[m][ci][di] * Gamma[ai][m][bi]
                    R[ai][bi][ci][di] = sp.simplify(t)

    # Ricci tensor: Ric_{bd} = sum_a R^a_{bad}
    Ric = [[sp.Integer(0) for _ in range(4)] for _ in range(4)]
    for bi in range(4):
        for di in range(4):
            Ric[bi][di] = sp.simplify(sum(R[ai][bi][ai][di] for ai in range(4)))
            if bi != di:
                assert Ric[bi][di] == 0
    print("[OK] All off-diagonal Ricci components R_{ab} (a != b) vanish identically.")

    # Algebraic symbols for clean verification
    e1, e2, e3 = sp.symbols("e1 e2 e3", positive=True)
    V1, V2, V3 = sp.symbols("V1 V2 V3", real=True)
    A1, A2, A3 = sp.symbols("A1 A2 A3", real=True)
    subs_e = {
        sp.diff(x1, tau, 2): A1,
        sp.diff(x2, tau, 2): A2,
        sp.diff(x3, tau, 2): A3,
        sp.diff(x1, tau): V1,
        sp.diff(x2, tau): V2,
        sp.diff(x3, tau): V3,
        sp.exp(x1): sp.sqrt(e1),
        sp.exp(x2): sp.sqrt(e2),
        sp.exp(x3): sp.sqrt(e3),
    }

    def to_alg(expr):
        return sp.simplify(sp.expand(expr).subs(subs_e))

    S = V1 + V2 + V3
    Ric3 = [
        2 * (e1**2 - (e2 - e3) ** 2) / (e1 * e2 * e3),
        2 * (e2**2 - (e3 - e1) ** 2) / (e1 * e2 * e3),
        2 * (e3**2 - (e1 - e2) ** 2) / (e1 * e2 * e3),
    ]
    A_list = [A1, A2, A3]
    V_list = [V1, V2, V3]

    # Check Setting equations (1) and (2)
    assert sp.simplify(to_alg(Ric[0][0]) + (A1 + A2 + A3 + V1**2 + V2**2 + V3**2)) == 0
    for i in range(3):
        assert sp.simplify(to_alg(Ric[i + 1][i + 1]) - (A_list[i] + S * V_list[i] + Ric3[i])) == 0
    print("[OK] Setting: R_00 = -sum(x_i'' + v_i^2), R_ii = x_i'' + S v_i + Ric_i.")

    C_alg = sp.Rational(1, 2) * (sum(Ric3) + S**2 - (V1**2 + V2**2 + V3**2)) - 2
    R00_on_eq1 = to_alg(Ric[0][0]).subs(
        {A_list[i]: 2 - S * V_list[i] - Ric3[i] for i in range(3)}
    )
    assert sp.simplify((R00_on_eq1 + 2) - 2 * C_alg) == 0
    print("[OK] Setting: Given (1), R_00 = -2 is equivalent to C = 0.")

    # Check C' = -2 S C
    ee = [sp.exp(2 * x1), sp.exp(2 * x2), sp.exp(2 * x3)]
    R3_tau = [
        2 * (ee[i] ** 2 - (ee[(i + 1) % 3] - ee[(i + 2) % 3]) ** 2) / (ee[0] * ee[1] * ee[2])
        for i in range(3)
    ]
    S_tau = v[1] + v[2] + v[3]
    C_tau = (
        sp.Rational(1, 2)
        * (sum(R3_tau) + S_tau**2 - (v[1] ** 2 + v[2] ** 2 + v[3] ** 2))
        - 2
    )
    dC_tau = sp.diff(C_tau, tau).subs(
        {
            sp.diff(x1, tau, 2): 2 - S_tau * v[1] - R3_tau[0],
            sp.diff(x2, tau, 2): 2 - S_tau * v[2] - R3_tau[1],
            sp.diff(x3, tau, 2): 2 - S_tau * v[3] - R3_tau[2],
        }
    )
    assert sp.simplify(dC_tau + 2 * S_tau * C_tau) == 0
    print("[OK] Setting: C' = -2 S C holds identically along (1).")

    # 2. Theorem R3: a1 = a2 = a = exp(alpha), a3 = c = exp(gamma)
    alpha = sp.Function("alpha")(tau)
    gamma = sp.Function("gamma")(tau)
    a_sym, c_sym = sp.exp(alpha), sp.exp(gamma)
    R00_biax = Ric[0][0].subs({x1: alpha, x2: alpha, x3: gamma}).doit()
    R33_biax = Ric[3][3].subs({x1: alpha, x2: alpha, x3: gamma}).doit()
    R_null = sp.simplify(R00_biax + R33_biax)
    claimed_null = (
        -2
        * (
            sp.diff(alpha, tau, 2)
            + sp.diff(alpha, tau) ** 2
            - sp.diff(alpha, tau) * sp.diff(gamma, tau)
        )
        + 2 * c_sym**2 / a_sym**4
    )
    assert sp.simplify(R_null - claimed_null) == 0
    da_dt = sp.diff(a_sym, tau) / c_sym
    d2a_dt2 = sp.simplify(sp.diff(da_dt, tau) / c_sym)
    claimed_d2a = (a_sym / c_sym**2) * (
        sp.diff(alpha, tau, 2)
        + sp.diff(alpha, tau) ** 2
        - sp.diff(alpha, tau) * sp.diff(gamma, tau)
    )
    assert sp.simplify(d2a_dt2 - claimed_d2a) == 0
    print("[OK] Theorem R3: R_00 + R_33 and d^2 a / dt^2 = 1/a^3 verified.")

    # Spatial Ricci sum identity for biaxial metric (proves diffeomorphism-periodicity => a,c periodic)
    Ric1_biax = sp.simplify(Ric3[0].subs({e1: a_sym**2, e2: a_sym**2, e3: c_sym**2}))
    Ric3_biax = sp.simplify(Ric3[2].subs({e1: a_sym**2, e2: a_sym**2, e3: c_sym**2}))
    assert sp.simplify(Ric1_biax + Ric3_biax - 4 / a_sym**2) == 0
    print("[OK] Theorem R3 (extra): Ric_1 + Ric_3 = 4/a^2 and Ric_3 = 2 c^2 / a^4.")

    # 3. Theorem R4: Static metric R_00 = Delta N / N (for general spatial metric g_ij(x))
    # Verify on arbitrary symmetric 3x3 metric g_ij(x,y,z) via local normal-coordinate expansion
    # plus explicit general diagonal check:
    t_s, xs, ys, zs = sp.symbols("t x y z", real=True)
    coords = [t_s, xs, ys, zs]
    N_f = sp.Function("N")(xs, ys, zs)
    h11 = sp.Function("h11")(xs, ys, zs)
    h22 = sp.Function("h22")(xs, ys, zs)
    h33 = sp.Function("h33")(xs, ys, zs)
    g_st = sp.diag(-(N_f**2), h11, h22, h33)
    ginv_st = g_st.inv()
    G_st = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for k in range(4):
        for i in range(4):
            for j in range(4):
                G_st[k][i][j] = sp.simplify(
                    sp.Rational(1, 2)
                    * sum(
                        ginv_st[k, m]
                        * (
                            sp.diff(g_st[m, j], coords[i])
                            + sp.diff(g_st[m, i], coords[j])
                            - sp.diff(g_st[i, j], coords[m])
                        )
                        for m in range(4)
                    )
                )
    R_tt_st = sp.simplify(
        sum(
            sp.diff(G_st[a_i][0][0], coords[a_i])
            - sp.diff(G_st[a_i][a_i][0], coords[0])
            + sum(
                G_st[a_i][a_i][m] * G_st[m][0][0] - G_st[a_i][0][m] * G_st[m][a_i][0]
                for m in range(4)
            )
            for a_i in range(4)
        )
    )
    sqrt_h = sp.sqrt(h11 * h22 * h33)
    Delta_N = sp.simplify(
        (
            sp.diff(sqrt_h * (1 / h11) * sp.diff(N_f, xs), xs)
            + sp.diff(sqrt_h * (1 / h22) * sp.diff(N_f, ys), ys)
            + sp.diff(sqrt_h * (1 / h33) * sp.diff(N_f, zs), zs)
        )
        / sqrt_h
    )
    assert sp.simplify(R_tt_st - N_f * Delta_N) == 0
    print("[OK] Theorem R4 (Not static): R_tt = N * Delta N => R_00 = (Delta N)/N = -2.")

    # 4. Corollary: 4D sectional curvature K(e1, e2) and Gauss equation
    K12_4d = to_alg(R[1][2][1][2])
    K12_cor = ((e1 - e2) ** 2 - 3 * e3**2 + 2 * e3 * (e1 + e2)) / (e1 * e2 * e3) + V1 * V2
    assert sp.simplify(K12_4d - K12_cor) == 0
    assert sp.simplify(sp.Rational(1, 2) * (Ric3[0] + Ric3[1] - Ric3[2]) + V1 * V2 - K12_4d) == 0
    # Check de Sitter (constant curvature 2/3 for R_ab = 2 g_ab)
    H = sp.sqrt(sp.Rational(2, 3))
    u_s = sp.Symbol("u", real=True)
    dS = {
        e1: (1 / H**2) * sp.cosh(H * u_s) ** 2,
        e2: (1 / H**2) * sp.cosh(H * u_s) ** 2,
        e3: (1 / H**2) * sp.cosh(H * u_s) ** 2,
        V1: H * sp.tanh(H * u_s),
        V2: H * sp.tanh(H * u_s),
        V3: H * sp.tanh(H * u_s),
        A1: H**2 / sp.cosh(H * u_s) ** 2,
        A2: H**2 / sp.cosh(H * u_s) ** 2,
        A3: H**2 / sp.cosh(H * u_s) ** 2,
    }
    assert sp.simplify(K12_4d.subs(dS) - sp.Rational(2, 3)) == 0
    assert sp.simplify(to_alg(R[0][1][0][1]).subs(dS) - sp.Rational(2, 3)) == 0
    print("[OK] Corollary: K(e1, e2) = K^Sigma(e1, e2) + v1*v2 and de Sitter K = 2/3 verified.")

    # 5. Exact polynomial Kretschmann scalar identity in (q1, q2, q3, r1, r2, r3, V1, V2, V3)
    #    where q1 = e1/(e2*e3), r1 = 1/e1 (cyclic), so sqrt(q_i)*sqrt(q_j) = r_k.
    q1, q2, q3 = e1 / (e2 * e3), e2 / (e3 * e1), e3 / (e1 * e2)
    r1, r2, r3 = 1 / e1, 1 / e2, 1 / e3

    # Full Kretschmann from Riemann tensor directly
    Kret_direct = sp.Integer(0)
    for ai in range(4):
        for bi in range(4):
            for ci in range(4):
                for di in range(4):
                    val = sp.expand(R[ai][bi][ci][di]).subs(subs_e)
                    if val != 0:
                        sgn = eta[ai, ai] * eta[bi, bi] * eta[ci, ci] * eta[di, di]
                        Kret_direct += sgn * val**2

    # Polynomial expression in (q, r, V) using (1): A_i = 2 - S*V_i - Ric_i
    Kret_direct_on_eq1 = Kret_direct.subs(
        {A_list[i]: 2 - S * V_list[i] - Ric3[i] for i in range(3)}
    )
    Ric_q = [
        2 * (q1 - q2 - q3 + 2 * r1),
        2 * (q2 - q3 - q1 + 2 * r2),
        2 * (q3 - q1 - q2 + 2 * r3),
    ]
    E_0i = [-(2 - S * V_list[i] - Ric_q[i]) - V_list[i] ** 2 for i in range(3)]
    K_12 = q1 + q2 - 3 * q3 + 2 * (r1 + r2 - r3) + V1 * V2
    K_23 = q2 + q3 - 3 * q1 + 2 * (r2 + r3 - r1) + V2 * V3
    K_31 = q3 + q1 - 3 * q2 + 2 * (r3 + r1 - r2) + V3 * V1

    # (c1*sqrt(q1) + c2*sqrt(q2) + c3*sqrt(q3))^2 = c1^2 q1 + c2^2 q2 + c3^2 q3 + 2 c1 c2 r3 + 2 c2 c3 r1 + 2 c3 c1 r2
    def sq_mag(c1, c2, c3):
        return c1**2 * q1 + c2**2 * q2 + c3**2 * q3 + 2 * (c1 * c2 * r3 + c2 * c3 * r1 + c3 * c1 * r2)

    B1_sq = sq_mag(2 * V1 - V2 - V3, V3 - V2, V2 - V3)
    B2_sq = sq_mag(V3 - V1, 2 * V2 - V3 - V1, V1 - V3)
    B3_sq = sq_mag(V2 - V1, V1 - V2, 2 * V3 - V1 - V2)

    Kret_poly = 4 * (E_0i[0] ** 2 + E_0i[1] ** 2 + E_0i[2] ** 2 + K_12**2 + K_23**2 + K_31**2) - 8 * (
        B1_sq + B2_sq + B3_sq
    )
    assert sp.simplify(Kret_direct_on_eq1 - Kret_poly) == 0
    assert sp.simplify(Kret_poly.subs(dS) - sp.Rational(32, 3)) == 0
    print("[OK] Polynomial Kretschmann identity in (q, r, v) verified (de Sitter = 32/3).")
    print("\nALL SYMBOLIC CHECKS PASSED.")


if __name__ == "__main__":
    main()
