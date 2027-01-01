#!/usr/bin/env python3
"""
Exact rational computation for N = 7, 9, 11, 13, 15, 17, 19:
  Part A: W_2 (exact Fraction)
  Part B: L_2, S_N (exact Fraction)
  Part C: Linear systems at delta*beta (k+1, k-1) and delta*beta^2 (k)
          at > {304, 376, 448, 520, 592, 664, 736} rational points on j^2 - W_0 k^2 = 5,
          exact interpolation of R_N(K) of degree (N+2, N+2),
          exact verification on all remaining points, and exact limit K -> inf == -2 W_0 L_2.
  Part D: Smallest 3 resonance integers k >= 2 for W_0 k^2 + 5 = j^2,
          and positivity/negativity of u-expansion coefficients at K = r_1^2 + u.

All arithmetic is 100% exact over Q using Python's fractions.Fraction.
"""
import json
import math
import os
import time
from fractions import Fraction
from multiprocessing import Pool

# ==============================================================================
# 1. Exact rational polynomial arithmetic in c (list of Fraction)
# ==============================================================================
def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, v in enumerate(a):
        res[i] += v
    for i, v in enumerate(b):
        res[i] += v
    return poly_trim(res)

def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, v in enumerate(a):
        res[i] += v
    for i, v in enumerate(b):
        res[i] -= v
    return poly_trim(res)

def poly_scale(a, s):
    if s == 0 or not a:
        return []
    return poly_trim([c * s for c in a])

def poly_mul(a, b):
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                res[i + j] += ai * bj
    return poly_trim(res)

def poly_deriv(a):
    if len(a) <= 1:
        return []
    return poly_trim([a[i] * i for i in range(1, len(a))])

def poly_mul_z(a):
    return poly_mul(a, [Fraction(1), Fraction(0), Fraction(-1)])

def poly_mul_c(a):
    if not a:
        return []
    return [Fraction(0)] + list(a)

def chebyshev_U(n):
    if n == 0:
        return [Fraction(1)]
    if n == 1:
        return [Fraction(0), Fraction(2)]
    u_prev = [Fraction(1)]
    u_curr = [Fraction(0), Fraction(2)]
    for _ in range(2, n + 1):
        u_next = poly_sub(poly_scale(poly_mul_c(u_curr), Fraction(2)), u_prev)
        u_prev, u_curr = u_curr, u_next
    return u_curr

def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while b:
        # polynomial remainder a mod b
        r = list(a)
        db = len(b) - 1
        lb = b[-1]
        while len(r) - 1 >= db:
            shift = len(r) - 1 - db
            fac = r[-1] / lb
            for i in range(db + 1):
                r[shift + i] -= fac * b[i]
            r = poly_trim(r)
        a, b = b, r
    if a:
        a = poly_scale(a, Fraction(1) / a[-1])
    return a

# ==============================================================================
# 2. Fast exact rational Gaussian elimination (sparse-aware upper triangular)
# ==============================================================================
def solve_linear_system(rows, rhs):
    """
    Exact solver for M x = rhs over Q.
    Returns (compatible, rank, particular_solution, nullspace_basis).
    """
    m = len(rows)
    n = len(rows[0]) if m > 0 else 0
    A = [list(rows[i]) + [rhs[i]] for i in range(m)]
    pivots = []
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        row_r = A[r]
        inv_pv = Fraction(1) / row_r[col]
        row_r[col] = Fraction(1)
        nz = []
        for j in range(col + 1, n + 1):
            v = row_r[j]
            if v != 0:
                v *= inv_pv
                row_r[j] = v
                nz.append((j, v))
        for i in range(r + 1, m):
            row_i = A[i]
            factor = row_i[col]
            if factor != 0:
                row_i[col] = Fraction(0)
                for j, vj in nz:
                    row_i[j] -= factor * vj
        pivots.append(col)
        r += 1

    rank = len(pivots)
    for i in range(rank, m):
        if A[i][n] != 0:
            return False, rank, None, []

    # Back-substitution for reduced row echelon form
    for i in range(rank - 1, -1, -1):
        col = pivots[i]
        row_i = A[i]
        nz = [(j, row_i[j]) for j in range(col + 1, n + 1) if row_i[j] != 0]
        if not nz:
            continue
        for k in range(i):
            row_k = A[k]
            factor = row_k[col]
            if factor != 0:
                row_k[col] = Fraction(0)
                for j, vj in nz:
                    row_k[j] -= factor * vj

    x = [Fraction(0)] * n
    for i, col in enumerate(pivots):
        x[col] = A[i][n]

    pivot_set = set(pivots)
    free_cols = [c for c in range(n) if c not in pivot_set]
    nullspace = []
    for fc in free_cols:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for i, col in enumerate(pivots):
            v[col] = -A[i][fc]
        nullspace.append(v)
    return True, rank, x, nullspace

# ==============================================================================
# 3. Trigonometric series in tau for Parts A & B
# ==============================================================================
def trig_add(A, B):
    res = dict(A)
    for k, p in B.items():
        res[k] = poly_add(res.get(k, []), p)
        if not res[k]:
            del res[k]
    return res

def trig_sub(A, B):
    res = dict(A)
    for k, p in B.items():
        res[k] = poly_sub(res.get(k, []), p)
        if not res[k]:
            del res[k]
    return res

def trig_scale(A, s):
    if s == 0:
        return {}
    return {k: poly_scale(p, s) for k, p in A.items() if poly_scale(p, s)}

def trig_mul_poly(A, q):
    if not q:
        return {}
    return {k: poly_mul(p, q) for k, p in A.items() if poly_mul(p, q)}

def trig_dt(A):
    res = {}
    for (kind, m), p in A.items():
        if m == 0:
            continue
        if kind == 'cos':
            key = ('sin', m)
            res[key] = poly_add(res.get(key, []), poly_scale(p, Fraction(-m)))
        else:
            key = ('cos', m)
            res[key] = poly_add(res.get(key, []), poly_scale(p, Fraction(m)))
    return {k: v for k, v in res.items() if v}

def trig_dc(A):
    return {k: poly_deriv(p) for k, p in A.items() if poly_deriv(p)}

def trig_mul(A, B):
    res = {}
    half = Fraction(1, 2)
    for (k1, m1), p1 in A.items():
        for (k2, m2), p2 in B.items():
            prod = poly_mul(p1, p2)
            if not prod:
                continue
            if k1 == 'cos' and k2 == 'cos':
                for m in (m1 + m2, abs(m1 - m2)):
                    key = ('cos', m)
                    res[key] = poly_add(res.get(key, []), poly_scale(prod, half))
            elif k1 == 'sin' and k2 == 'sin':
                key1 = ('cos', abs(m1 - m2))
                res[key1] = poly_add(res.get(key1, []), poly_scale(prod, half))
                key2 = ('cos', m1 + m2)
                res[key2] = poly_sub(res.get(key2, []), poly_scale(prod, half))
            else:
                ms, mc = (m1, m2) if k1 == 'sin' else (m2, m1)
                if ms + mc > 0:
                    key = ('sin', ms + mc)
                    res[key] = poly_add(res.get(key, []), poly_scale(prod, half))
                diff = ms - mc
                if diff > 0:
                    key = ('sin', diff)
                    res[key] = poly_add(res.get(key, []), poly_scale(prod, half))
                elif diff < 0:
                    key = ('sin', -diff)
                    res[key] = poly_sub(res.get(key, []), poly_scale(prod, half))
    return {k: v for k, v in res.items() if v}

def compute_ab(N):
    W0 = Fraction(N * N - 5)
    psi = chebyshev_U(N - 1)
    psi_c = poly_deriv(psi)
    c_psi_c = poly_mul_c(psi_c)
    b1_raw = poly_sub(psi, c_psi_c)
    a1_raw = poly_add(poly_scale(psi, Fraction(2 - N * N)), poly_scale(c_psi_c, Fraction(2)))
    lead = b1_raw[N - 1]
    b1_poly = poly_scale(b1_raw, Fraction(1) / lead)
    a1_poly = poly_scale(a1_raw, Fraction(1) / lead)

    a1 = {('cos', 1): a1_poly}
    b1 = {('cos', 1): b1_poly}

    z_poly = [Fraction(1), Fraction(0), Fraction(-1)]
    c_poly = [Fraction(0), Fraction(1)]
    c2_poly = [Fraction(0), Fraction(0), Fraction(1)]

    a1_c = trig_dc(a1)
    b1_c = trig_dc(b1)
    a1_t = trig_dt(a1)
    b1_t = trig_dt(b1)
    b1_tt = trig_dt(b1_t)

    K1 = trig_mul_poly(b1_c, poly_scale(z_poly, Fraction(-1)))
    N1 = trig_scale(trig_add(a1, b1), Fraction(-2))
    N2_nl = trig_scale(trig_mul(trig_add(a1, b1), trig_add(a1, b1)), Fraction(2))
    Eba1 = trig_scale(trig_sub(b1, a1), Fraction(2))
    Eba2_nl = trig_scale(trig_mul(trig_sub(b1, a1), trig_sub(b1, a1)), Fraction(2))
    Eb1 = trig_scale(b1, Fraction(2))
    Eb2_nl = trig_scale(trig_mul(b1, b1), Fraction(2))

    K2_sq_1 = trig_mul_poly(K1, poly_scale(c_poly, Fraction(2)))
    K2_sq_2_nl = trig_mul(K1, K1)

    h1 = trig_sub(
        trig_sub(trig_scale(trig_mul_poly(Eba1, c2_poly), Fraction(-1)), K2_sq_1),
        trig_mul_poly(Eb1, poly_scale(z_poly, Fraction(2, 3)))
    )
    h2_nl = trig_sub(
        trig_sub(
            trig_mul_poly(trig_mul(b1_t, b1_t), poly_scale(z_poly, W0)),
            trig_add(trig_add(trig_mul_poly(Eba2_nl, c2_poly), trig_mul(Eba1, K2_sq_1)), K2_sq_2_nl)
        ),
        trig_mul_poly(Eb2_nl, poly_scale(z_poly, Fraction(2, 3)))
    )

    E1_2_nl = trig_add(
        trig_mul(K1, trig_sub(b1_t, a1_t)),
        trig_mul_poly(trig_mul(b1_t, trig_add(a1_c, trig_scale(b1_c, Fraction(2)))), z_poly)
    )
    term1 = trig_mul_poly(
        trig_sub(trig_sub(trig_mul(N1, b1_tt), trig_mul(b1_t, b1_t)), trig_mul(b1_t, a1_t)),
        poly_scale(z_poly, Fraction(2) * W0)
    )
    term2 = trig_mul_poly(
        trig_mul(trig_add(trig_mul_poly(Eba1, c_poly), K1), trig_add(a1_c, trig_scale(b1_c, Fraction(2)))),
        poly_scale(z_poly, Fraction(2))
    )
    E3_2_nl = trig_sub(
        trig_add(trig_add(trig_add(term1, term2), h2_nl), trig_mul_poly(N2_nl, z_poly)),
        trig_mul_poly(Eb2_nl, poly_scale(z_poly, Fraction(4, 3)))
    )
    E2_2_nl = trig_sub(
        trig_sub(
            trig_add(trig_mul(K1, h1), trig_mul_poly(h2_nl, c_poly)),
            trig_mul_poly(trig_dc(h2_nl), z_poly)
        ),
        trig_mul_poly(trig_add(trig_mul_poly(N2_nl, c_poly), trig_mul(N1, K1)), z_poly)
    )

    def apply_linear_ops(a_p, b_p, q_v, m):
        e1_p = poly_sub(poly_mul_c(poly_sub(b_p, a_p)), poly_mul_z(poly_deriv(b_p))) if m > 0 else []
        a_c = poly_deriv(a_p)
        b_c = poly_deriv(b_p)
        h_lin = poly_sub(
            poly_add(
                poly_scale(poly_mul(c2_poly, poly_sub(a_p, b_p)), Fraction(2)),
                poly_scale(poly_mul_c(poly_mul_z(b_c)), Fraction(2))
            ),
            poly_scale(poly_mul_z(b_p), Fraction(4, 3))
        )
        N_lin = poly_scale(poly_add(a_p, b_p), Fraction(-2))
        if m == 0 and q_v != 0:
            N_lin = poly_add(N_lin, [Fraction(2) * q_v])
        e3_p = poly_add(
            poly_add(
                poly_scale(poly_mul_z(b_p), Fraction(-2 * m * m) * W0),
                poly_scale(poly_mul_z(poly_mul_c(poly_add(a_c, poly_scale(b_c, Fraction(2))))), Fraction(2))
            ),
            poly_sub(poly_add(h_lin, poly_mul_z(N_lin)), poly_scale(poly_mul_z(b_p), Fraction(8, 3)))
        )
        K_lin = poly_scale(poly_mul_z(b_c), Fraction(-1))
        e2_p = poly_sub(
            poly_sub(
                poly_add(poly_mul(K_lin, poly_scale(z_poly, Fraction(1, 3))), poly_mul_c(h_lin)),
                poly_mul_z(poly_deriv(h_lin))
            ),
            poly_mul_z(poly_add(poly_mul_c(N_lin), K_lin))
        )
        return e1_p, e3_p, e2_p

    # Order beta^2, m = 0
    deg2 = 2 * (N - 1)
    n_even2 = deg2 // 2 + 1
    n_vars_m0 = 2 * n_even2 + 1
    rhs_e3_0 = poly_scale(E3_2_nl.get(('cos', 0), []), Fraction(-1))
    rhs_e2_0 = poly_scale(E2_2_nl.get(('cos', 0), []), Fraction(-1))
    cols_e3_0, cols_e2_0 = [], []
    for idx in range(n_vars_m0):
        a_p, b_p, q_v = [], [], Fraction(0)
        if idx < n_even2:
            a_p = [Fraction(0)] * (2 * idx) + [Fraction(1)]
        elif idx < 2 * n_even2:
            b_p = [Fraction(0)] * (2 * (idx - n_even2)) + [Fraction(1)]
        else:
            q_v = Fraction(1)
        _, e3_p, e2_p = apply_linear_ops(a_p, b_p, q_v, 0)
        cols_e3_0.append(e3_p)
        cols_e2_0.append(e2_p)

    rows_m0, rhs_m0 = [], []
    for cols_c, rhs_c in [(cols_e3_0, rhs_e3_0), (cols_e2_0, rhs_e2_0)]:
        max_d = max([len(rhs_c)] + [len(p) for p in cols_c])
        for d in range(max_d):
            row = [cols_c[j][d] if d < len(cols_c[j]) else Fraction(0) for j in range(n_vars_m0)]
            rv = rhs_c[d] if d < len(rhs_c) else Fraction(0)
            if any(x != 0 for x in row) or rv != 0:
                rows_m0.append(row)
                rhs_m0.append(rv)
    comp0, rank0, sol0, null0 = solve_linear_system(rows_m0, rhs_m0)
    assert comp0 and len(null0) == 0

    a20_poly = [Fraction(0)] * (deg2 + 1)
    b20_poly = [Fraction(0)] * (deg2 + 1)
    for k in range(n_even2):
        a20_poly[2 * k] = sol0[k]
        b20_poly[2 * k] = sol0[n_even2 + k]
    a20_poly = poly_trim(a20_poly)
    b20_poly = poly_trim(b20_poly)
    q2 = sol0[2 * n_even2]

    # Order beta^2, m = 2
    rhs_e1_2 = poly_scale(E1_2_nl.get(('sin', 2), []), Fraction(1, 2))
    rhs_e3_2 = poly_scale(E3_2_nl.get(('cos', 2), []), Fraction(-1))
    rhs_e2_2 = poly_scale(E2_2_nl.get(('cos', 2), []), Fraction(-1))
    n_vars_m2 = 2 * n_even2
    cols_e1_2, cols_e3_2, cols_e2_2 = [], [], []
    for idx in range(n_vars_m2):
        a_p = [Fraction(0)] * (2 * idx) + [Fraction(1)] if idx < n_even2 else []
        b_p = [Fraction(0)] * (2 * (idx - n_even2)) + [Fraction(1)] if idx >= n_even2 else []
        e1_p, e3_p, e2_p = apply_linear_ops(a_p, b_p, Fraction(0), 2)
        cols_e1_2.append(e1_p)
        cols_e3_2.append(e3_p)
        cols_e2_2.append(e2_p)

    rows_m2, rhs_m2 = [], []
    for cols_c, rhs_c in [(cols_e1_2, rhs_e1_2), (cols_e3_2, rhs_e3_2), (cols_e2_2, rhs_e2_2)]:
        max_d = max([len(rhs_c)] + [len(p) for p in cols_c])
        for d in range(max_d):
            row = [cols_c[j][d] if d < len(cols_c[j]) else Fraction(0) for j in range(n_vars_m2)]
            rv = rhs_c[d] if d < len(rhs_c) else Fraction(0)
            if any(x != 0 for x in row) or rv != 0:
                rows_m2.append(row)
                rhs_m2.append(rv)
    comp2, rank2, sol2, null2 = solve_linear_system(rows_m2, rhs_m2)
    assert comp2 and len(null2) == 0

    a22_poly = [Fraction(0)] * (deg2 + 1)
    b22_poly = [Fraction(0)] * (deg2 + 1)
    for k in range(n_even2):
        a22_poly[2 * k] = sol2[k]
        b22_poly[2 * k] = sol2[n_even2 + k]
    a22_poly = poly_trim(a22_poly)
    b22_poly = poly_trim(b22_poly)

    a2 = {('cos', 0): a20_poly, ('cos', 2): a22_poly}
    b2 = {('cos', 0): b20_poly, ('cos', 2): b22_poly}

    # Order beta^3, m = 1 -> W_2
    a2_c, b2_c = trig_dc(a2), trig_dc(b2)
    a2_t, b2_t = trig_dt(a2), trig_dt(b2)
    b2_tt = trig_dt(b2_t)
    K2 = trig_mul_poly(b2_c, poly_scale(z_poly, Fraction(-1)))

    X1 = trig_scale(trig_add(a1, b1), Fraction(-2))
    X2 = trig_scale(trig_add(a2, b2), Fraction(-2))
    X1_sq = trig_mul(X1, X1)
    eX2 = trig_add(X2, trig_scale(X1_sq, Fraction(1, 2)))
    eX3_nl = trig_add(trig_mul(X1, X2), trig_scale(trig_mul(X1_sq, X1), Fraction(1, 6)))
    N2 = trig_add(eX2, {('cos', 0): [Fraction(2) * q2]})
    N3_nl = trig_add(eX3_nl, trig_scale(X1, Fraction(2) * q2))

    Y1 = trig_scale(trig_sub(b1, a1), Fraction(2))
    Y2 = trig_scale(trig_sub(b2, a2), Fraction(2))
    Y1_sq = trig_mul(Y1, Y1)
    Eba2 = trig_add(Y2, trig_scale(Y1_sq, Fraction(1, 2)))
    Eba3_nl = trig_add(trig_mul(Y1, Y2), trig_scale(trig_mul(Y1_sq, Y1), Fraction(1, 6)))

    Z1 = trig_scale(b1, Fraction(2))
    Z2 = trig_scale(b2, Fraction(2))
    Z1_sq = trig_mul(Z1, Z1)
    Eb2 = trig_add(Z2, trig_scale(Z1_sq, Fraction(1, 2)))
    Eb3_nl = trig_add(trig_mul(Z1, Z2), trig_scale(trig_mul(Z1_sq, Z1), Fraction(1, 6)))

    K2_sq_2 = trig_add(trig_mul_poly(K2, poly_scale(c_poly, Fraction(2))), trig_mul(K1, K1))
    K2_sq_3_nl = trig_scale(trig_mul(K1, K2), Fraction(2))

    h3_part1 = trig_mul_poly(
        trig_add(trig_mul(N1, trig_mul(b1_t, b1_t)), trig_scale(trig_mul(b1_t, b2_t), Fraction(2))),
        poly_scale(z_poly, W0)
    )
    h3_part2 = trig_add(
        trig_add(trig_mul_poly(Eba3_nl, c2_poly), trig_mul(Eba2, K2_sq_1)),
        trig_add(trig_mul(Eba1, K2_sq_2), K2_sq_3_nl)
    )
    h3_nl = trig_sub(trig_sub(h3_part1, h3_part2), trig_mul_poly(Eb3_nl, poly_scale(z_poly, Fraction(2, 3))))

    ab1_c = trig_add(a1_c, trig_scale(b1_c, Fraction(2)))
    ab2_c = trig_add(a2_c, trig_scale(b2_c, Fraction(2)))
    E1_3_nl = trig_add(
        trig_add(trig_mul(K1, trig_sub(b2_t, a2_t)), trig_mul(K2, trig_sub(b1_t, a1_t))),
        trig_mul_poly(trig_add(trig_mul(b1_t, ab2_c), trig_mul(b2_t, ab1_c)), z_poly)
    )

    B1 = b1_tt
    B2 = trig_sub(trig_sub(b2_tt, trig_mul(b1_t, b1_t)), trig_mul(b1_t, a1_t))
    B3_nl = trig_sub(trig_sub(trig_scale(trig_mul(b1_t, b2_t), Fraction(-2)), trig_mul(b1_t, a2_t)), trig_mul(b2_t, a1_t))
    e3_t1 = trig_mul_poly(
        trig_add(trig_add(trig_mul(N2, B1), trig_mul(N1, B2)), B3_nl),
        poly_scale(z_poly, Fraction(2) * W0)
    )
    EK1 = trig_add(trig_mul_poly(Eba1, c_poly), K1)
    EK2 = trig_add(trig_add(trig_mul_poly(Eba2, c_poly), trig_mul(Eba1, K1)), K2)
    e3_t2 = trig_mul_poly(
        trig_add(trig_mul(EK1, ab2_c), trig_mul(EK2, ab1_c)),
        poly_scale(z_poly, Fraction(2))
    )
    E3_3_nl = trig_sub(
        trig_add(trig_add(trig_add(e3_t1, e3_t2), h3_nl), trig_mul_poly(N3_nl, z_poly)),
        trig_mul_poly(Eb3_nl, poly_scale(z_poly, Fraction(4, 3)))
    )

    rhs_e1_3 = E1_3_nl.get(('sin', 1), [])
    rhs_e3_3 = poly_scale(E3_3_nl.get(('cos', 1), []), Fraction(-1))
    deg3 = 3 * (N - 1)
    n_even3 = deg3 // 2 + 1
    n_vars_m1 = 2 * n_even3 + 1
    cols_e1_3, cols_e3_3 = [], []
    for idx in range(2 * n_even3):
        a_p = [Fraction(0)] * (2 * idx) + [Fraction(1)] if idx < n_even3 else []
        b_p = [Fraction(0)] * (2 * (idx - n_even3)) + [Fraction(1)] if idx >= n_even3 else []
        e1_p, e3_p, _ = apply_linear_ops(a_p, b_p, Fraction(0), 1)
        cols_e1_3.append(e1_p)
        cols_e3_3.append(e3_p)
    cols_e1_3.append([])
    cols_e3_3.append(poly_scale(poly_mul_z(b1_poly), Fraction(-2)))

    rows_m1, rhs_m1 = [], []
    for cols_c, rhs_c in [(cols_e1_3, rhs_e1_3), (cols_e3_3, rhs_e3_3)]:
        max_d = max([len(rhs_c)] + [len(p) for p in cols_c])
        for d in range(max_d):
            row = [cols_c[j][d] if d < len(cols_c[j]) else Fraction(0) for j in range(n_vars_m1)]
            rv = rhs_c[d] if d < len(rhs_c) else Fraction(0)
            if any(x != 0 for x in row) or rv != 0:
                rows_m1.append(row)
                rhs_m1.append(rv)
    comp3, rank3, sol3, null3 = solve_linear_system(rows_m1, rhs_m1)
    assert comp3 and len(null3) == 1 and null3[0][-1] == 0
    W2 = sol3[-1]

    # Part B: Ray average
    def poly_to_cos_series(p):
        series = {}
        pow_cos = {0: Fraction(1)}
        for coeff in p:
            if coeff != 0:
                for n, v in pow_cos.items():
                    series[n] = series.get(n, Fraction(0)) + coeff * v
            nxt = {}
            for n, v in pow_cos.items():
                if n == 0:
                    nxt[1] = nxt.get(1, Fraction(0)) + v
                else:
                    nxt[n + 1] = nxt.get(n + 1, Fraction(0)) + v * Fraction(1, 2)
                    nxt[n - 1] = nxt.get(n - 1, Fraction(0)) + v * Fraction(1, 2)
            pow_cos = nxt
        return series

    B_series = poly_to_cos_series(b1_poly)
    u1_term = Fraction(-2) * B_series.get(0, Fraction(0)) ** 2
    for n, Bn in B_series.items():
        if n > 0:
            u1_term += (W0 / (Fraction(n * n) - W0)) * (Bn * Bn)
    h2_avg = q2 - Fraction(2) * poly_to_cos_series(b20_poly).get(0, Fraction(0)) \
             + poly_to_cos_series(poly_mul(b1_poly, b1_poly)).get(0, Fraction(0))
    L2 = h2_avg + u1_term
    SN = W2 / (Fraction(2) * W0) + L2

    return {
        'N': N, 'W0': W0, 'W2': W2, 'L2': L2, 'SN': SN, 'q2': q2,
        'a1': a1_poly, 'b1': b1_poly,
        'a20': a20_poly, 'b20': b20_poly,
        'a22': a22_poly, 'b22': b22_poly,
    }

# ==============================================================================
# 4. Laurent polynomials in y for Part C
# ==============================================================================
def lp_clean(p):
    return {k: v for k, v in p.items() if v != 0}

def lp_add(a, b):
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, Fraction(0)) + v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res

def lp_sub(a, b):
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, Fraction(0)) - v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res

def lp_scale(a, s):
    if s == 0 or not a:
        return {}
    return {k: v * s for k, v in a.items()}

def lp_mul(a, b):
    if not a or not b:
        return {}
    res = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = k1 + k2
            res[k] = res.get(k, Fraction(0)) + v1 * v2
    return lp_clean(res)

def c_poly_to_lp(coeffs):
    c_lp = {1: Fraction(1, 2), -1: Fraction(1, 2)}
    res = {}
    pow_c = {0: Fraction(1)}
    for coeff in coeffs:
        if coeff != 0:
            res = lp_add(res, lp_scale(pow_c, coeff))
        pow_c = lp_mul(pow_c, c_lp)
    return res

C_LP = {1: Fraction(1, 2), -1: Fraction(1, 2)}
D_LP = {1: Fraction(1), -1: Fraction(-1)}
Z_LP = {2: Fraction(-1, 4), 0: Fraction(1, 2), -2: Fraction(-1, 4)}

def z_dc_bg(f_lp):
    yf = {k: v * k for k, v in f_lp.items() if k != 0}
    return lp_scale(lp_mul(D_LP, yf), Fraction(-1, 2))

def z_dc_pert(P_lp, j):
    jP_yP = {k: v * (j + k) for k, v in P_lp.items() if (j + k) != 0}
    t1 = lp_mul(D_LP, jP_yP)
    t2 = lp_scale(lp_mul({1: Fraction(1), -1: Fraction(1)}, P_lp), Fraction(3))
    return lp_scale(lp_sub(t1, t2), Fraction(-1, 2))

def build_bg_modes(ab):
    N = ab['N']
    W0 = ab['W0']
    q2 = ab['q2']
    a1_p = c_poly_to_lp(ab['a1'])
    b1_p = c_poly_to_lp(ab['b1'])
    a20_p = c_poly_to_lp(ab['a20'])
    b20_p = c_poly_to_lp(ab['b20'])
    a22_p = c_poly_to_lp(ab['a22'])
    b22_p = c_poly_to_lp(ab['b22'])

    half = Fraction(1, 2)
    a1 = {1: lp_scale(a1_p, half), -1: lp_scale(a1_p, half)}
    b1 = {1: lp_scale(b1_p, half), -1: lp_scale(b1_p, half)}
    a2 = {0: a20_p, 2: lp_scale(a22_p, half), -2: lp_scale(a22_p, half)}
    b2 = {0: b20_p, 2: lp_scale(b22_p, half), -2: lp_scale(b22_p, half)}

    def m_add(X, Y):
        res = dict(X)
        for m, p in Y.items():
            np = lp_add(res.get(m, {}), p)
            if np:
                res[m] = np
            else:
                res.pop(m, None)
        return res

    def m_sub(X, Y):
        res = dict(X)
        for m, p in Y.items():
            np = lp_sub(res.get(m, {}), p)
            if np:
                res[m] = np
            else:
                res.pop(m, None)
        return res

    def m_scale(X, s):
        return {} if s == 0 else {m: lp_scale(p, s) for m, p in X.items()}

    def m_mul(X, Y):
        res = {}
        for m1, p1 in X.items():
            for m2, p2 in Y.items():
                m = m1 + m2
                prod = lp_mul(p1, p2)
                if prod:
                    res[m] = lp_add(res.get(m, {}), prod)
        return {m: p for m, p in res.items() if p}

    def m_dt_over_i(X):
        return {m: lp_scale(p, Fraction(m)) for m, p in X.items() if m != 0}

    def m_dtt(X):
        return {m: lp_scale(p, Fraction(-m * m)) for m, p in X.items() if m != 0}

    def m_zdc(X):
        return {m: z_dc_bg(p) for m, p in X.items()}

    K0 = {0: C_LP}
    K1 = m_scale(m_zdc(b1), Fraction(-1))
    K2 = m_scale(m_zdc(b2), Fraction(-1))

    N0 = {0: {0: Fraction(1)}}
    N1 = m_scale(m_add(a1, b1), Fraction(-2))
    N2 = m_add(
        m_add(m_scale(m_add(a2, b2), Fraction(-2)), m_scale(m_mul(m_add(a1, b1), m_add(a1, b1)), Fraction(2))),
        {0: {0: Fraction(2) * q2}}
    )

    Eba0 = {0: {0: Fraction(1)}}
    Eba1 = m_scale(m_sub(b1, a1), Fraction(2))
    Eba2 = m_add(m_scale(m_sub(b2, a2), Fraction(2)), m_scale(m_mul(m_sub(b1, a1), m_sub(b1, a1)), Fraction(2)))

    Eb0 = {0: {0: Fraction(1)}}
    Eb1 = m_scale(b1, Fraction(2))
    Eb2 = m_add(m_scale(b2, Fraction(2)), m_scale(m_mul(b1, b1), Fraction(2)))

    a1_ti, b1_ti = m_dt_over_i(a1), m_dt_over_i(b1)
    a2_ti, b2_ti = m_dt_over_i(a2), m_dt_over_i(b2)
    b1_tt, b2_tt = m_dtt(b1), m_dtt(b2)

    ab1_zdc = m_add(m_zdc(a1), m_scale(m_zdc(b1), Fraction(2)))
    ab2_zdc = m_add(m_zdc(a2), m_scale(m_zdc(b2), Fraction(2)))

    M1 = b1_tt
    M2 = m_add(b2_tt, m_add(m_mul(b1_ti, b1_ti), m_mul(b1_ti, a1_ti)))

    Ksq0 = m_mul(K0, K0)
    Ksq1 = m_scale(m_mul(K0, K1), Fraction(2))
    Ksq2 = m_add(m_scale(m_mul(K0, K2), Fraction(2)), m_mul(K1, K1))

    EK0 = K0
    EK1 = m_add(m_mul(Eba1, K0), K1)
    EK2 = m_add(m_add(m_mul(Eba2, K0), m_mul(Eba1, K1)), K2)

    EKsq0 = Ksq0
    EKsq1 = m_add(m_mul(Eba1, Ksq0), Ksq1)
    EKsq2 = m_add(m_add(m_mul(Eba2, Ksq0), m_mul(Eba1, Ksq1)), Ksq2)

    NM1 = M1
    NM2 = m_add(M2, m_mul(N1, M1))
    bt_sq2 = m_scale(m_mul(b1_ti, b1_ti), Fraction(-1))

    Nbti1 = b1_ti
    Nbti2 = m_add(b2_ti, m_mul(N1, b1_ti))
    Nati1 = a1_ti
    Nati2 = m_add(a2_ti, m_mul(N1, a1_ti))

    EK_abz1 = m_mul(EK0, ab1_zdc)
    EK_abz2 = m_add(m_mul(EK0, ab2_zdc), m_mul(EK1, ab1_zdc))
    E_abz1 = ab1_zdc
    E_abz2 = m_add(ab2_zdc, m_mul(Eba1, ab1_zdc))

    return {
        'N': N, 'W0': W0, 'W2': ab['W2'], 'L2': ab['L2'],
        'K': [K0, K1, K2], 'Ncal': [N0, N1, N2],
        'Eba': [Eba0, Eba1, Eba2], 'Eb': [Eb0, Eb1, Eb2],
        'a_ti': [{}, a1_ti, a2_ti], 'b_ti': [{}, b1_ti, b2_ti],
        'ab_zdc': [{}, ab1_zdc, ab2_zdc],
        'EK': [EK0, EK1, EK2], 'EKsq': [EKsq0, EKsq1, EKsq2],
        'NM': [{}, NM1, NM2], 'bt_sq': [{}, {}, bt_sq2],
        'Nbti': [{}, Nbti1, Nbti2], 'Nati': [{}, Nati1, Nati2],
        'EK_abz': [{}, EK_abz1, EK_abz2], 'E_abz': [{}, E_abz1, E_abz2],
    }

def apply_delta_ops(bg, order_bg, m_bg, A_lp, B_lp, j, freq_pert):
    nu = freq_pert
    W0 = bg['W0']
    K = bg['K'][order_bg].get(m_bg, {})
    Ncal = bg['Ncal'][order_bg].get(m_bg, {})
    Eb = bg['Eb'][order_bg].get(m_bg, {})
    a_ti = bg['a_ti'][order_bg].get(m_bg, {})
    b_ti = bg['b_ti'][order_bg].get(m_bg, {})
    ab_zdc = bg['ab_zdc'][order_bg].get(m_bg, {})
    EK = bg['EK'][order_bg].get(m_bg, {})
    EKsq = bg['EKsq'][order_bg].get(m_bg, {})
    NM = bg['NM'][order_bg].get(m_bg, {})
    bt_sq = bg['bt_sq'][order_bg].get(m_bg, {})
    Nbti = bg['Nbti'][order_bg].get(m_bg, {})
    Nati = bg['Nati'][order_bg].get(m_bg, {})
    EK_abz = bg['EK_abz'][order_bg].get(m_bg, {})
    E_abz = bg['E_abz'][order_bg].get(m_bg, {})

    Az = z_dc_pert(A_lp, j)
    Bz = z_dc_pert(B_lp, j)
    dK = lp_scale(Bz, Fraction(-1))

    e1 = {}
    if K:
        e1 = lp_add(e1, lp_mul(K, lp_scale(lp_sub(B_lp, A_lp), nu)))
    if b_ti or a_ti:
        e1 = lp_add(e1, lp_mul(dK, lp_sub(b_ti, a_ti)))
    if order_bg == 0 and m_bg == 0:
        e1 = lp_sub(e1, lp_scale(Bz, nu))
    if ab_zdc:
        e1 = lp_add(e1, lp_mul(ab_zdc, lp_scale(B_lp, nu)))
    if b_ti:
        e1 = lp_add(e1, lp_mul(b_ti, lp_add(Az, lp_scale(Bz, Fraction(2)))))

    e3 = {}
    t_M = {}
    if NM:
        t_M = lp_add(t_M, lp_scale(lp_mul(NM, lp_add(A_lp, B_lp)), Fraction(-2)))
    if Ncal:
        t_M = lp_add(t_M, lp_mul(Ncal, lp_scale(B_lp, -nu * nu)))
    if Nbti:
        t_M = lp_add(t_M, lp_mul(Nbti, lp_scale(lp_add(A_lp, lp_scale(B_lp, Fraction(2))), nu)))
    if Nati:
        t_M = lp_add(t_M, lp_mul(Nati, lp_scale(B_lp, nu)))
    if t_M:
        e3 = lp_add(e3, lp_scale(lp_mul(Z_LP, t_M), Fraction(2) * W0))
    if EK_abz:
        e3 = lp_add(e3, lp_scale(lp_mul(EK_abz, lp_sub(B_lp, A_lp)), Fraction(4)))
    if E_abz:
        e3 = lp_add(e3, lp_scale(lp_mul(E_abz, dK), Fraction(2)))
    if EK:
        e3 = lp_add(e3, lp_scale(lp_mul(EK, lp_add(Az, lp_scale(Bz, Fraction(2)))), Fraction(2)))
    if bt_sq:
        e3 = lp_add(e3, lp_scale(lp_mul(Z_LP, lp_mul(bt_sq, lp_add(A_lp, B_lp))), Fraction(-2) * W0))
    if Nbti:
        e3 = lp_add(e3, lp_scale(lp_mul(Z_LP, lp_mul(Nbti, B_lp)), Fraction(-2) * W0 * nu))
    if EKsq:
        e3 = lp_add(e3, lp_scale(lp_mul(EKsq, lp_sub(B_lp, A_lp)), Fraction(-2)))
    if EK:
        e3 = lp_add(e3, lp_scale(lp_mul(EK, dK), Fraction(-2)))
    if Eb:
        e3 = lp_add(e3, lp_scale(lp_mul(Z_LP, lp_mul(Eb, B_lp)), Fraction(-4)))
    if Ncal:
        e3 = lp_add(e3, lp_scale(lp_mul(Z_LP, lp_mul(Ncal, lp_add(A_lp, B_lp))), Fraction(-2)))

    return e1, e3

# Worker global state for multiprocessing
_G_BG = None
def _init_worker(bg):
    global _G_BG
    _G_BG = bg

def solve_point_worker(args):
    j, k = args
    bg = _G_BG
    N = bg['N']
    B0 = {2: Fraction(2) - j, -2: Fraction(2) + j}
    A0 = {2: -j * j + 2 * j, 0: 2 * j * j - 8, -2: -j * j - 2 * j}

    e1_0, e3_0 = apply_delta_ops(bg, 0, 0, A0, B0, j, k)
    if e1_0 or e3_0:
        return ('fail0', j, k, None, None, None)

    r_list_1 = list(range(-(N + 1), N + 2, 2))
    n1 = len(r_list_1)
    A1_sol, B1_sol = {}, {}
    ranks_1 = {}
    for sgn in (+1, -1):
        nu = k + sgn
        src_e1, src_e3 = apply_delta_ops(bg, 1, sgn, A0, B0, j, k)
        rhs_e1 = lp_scale(src_e1, Fraction(-1))
        rhs_e3 = lp_scale(src_e3, Fraction(-1))
        cols_e1, cols_e3 = [], []
        for idx in range(2 * n1):
            Ap = {r_list_1[idx]: Fraction(1)} if idx < n1 else {}
            Bp = {r_list_1[idx - n1]: Fraction(1)} if idx >= n1 else {}
            c1, c3 = apply_delta_ops(bg, 0, 0, Ap, Bp, j, nu)
            cols_e1.append(c1)
            cols_e3.append(c3)
        pows_e1 = sorted(set(rhs_e1.keys()).union(*[c.keys() for c in cols_e1]))
        pows_e3 = sorted(set(rhs_e3.keys()).union(*[c.keys() for c in cols_e3]))
        rows, rhs = [], []
        for p in pows_e1:
            rows.append([c.get(p, Fraction(0)) for c in cols_e1])
            rhs.append(rhs_e1.get(p, Fraction(0)))
        for p in pows_e3:
            rows.append([c.get(p, Fraction(0)) for c in cols_e3])
            rhs.append(rhs_e3.get(p, Fraction(0)))
        comp, rank, sol, null = solve_linear_system(rows, rhs)
        if not comp or rank != 2 * n1:
            return ('singular1', j, k, sgn, comp, rank)
        ranks_1[sgn] = rank
        A1_sol[sgn] = lp_clean({r_list_1[i]: sol[i] for i in range(n1)})
        B1_sol[sgn] = lp_clean({r_list_1[i]: sol[n1 + i] for i in range(n1)})

    s1_a, s3_a = apply_delta_ops(bg, 2, 0, A0, B0, j, k)
    s1_b, s3_b = apply_delta_ops(bg, 1, -1, A1_sol[+1], B1_sol[+1], j, k + 1)
    s1_c, s3_c = apply_delta_ops(bg, 1, +1, A1_sol[-1], B1_sol[-1], j, k - 1)
    rhs_e1 = lp_scale(lp_add(lp_add(s1_a, s1_b), s1_c), Fraction(-1))
    rhs_e3 = lp_scale(lp_add(lp_add(s3_a, s3_b), s3_c), Fraction(-1))

    r_list_2 = list(range(-2 * N, 2 * N + 1, 2))
    n2 = len(r_list_2)
    cols_e1, cols_e3 = [], []
    for idx in range(2 * n2):
        Ap = {r_list_2[idx]: Fraction(1)} if idx < n2 else {}
        Bp = {r_list_2[idx - n2]: Fraction(1)} if idx >= n2 else {}
        c1, c3 = apply_delta_ops(bg, 0, 0, Ap, Bp, j, k)
        cols_e1.append(c1)
        cols_e3.append(c3)
    cols_e1.append({})
    cols_e3.append(lp_scale(lp_mul(Z_LP, B0), Fraction(-2) * k * k))

    pows_e1 = sorted(set(rhs_e1.keys()).union(*[c.keys() for c in cols_e1]))
    pows_e3 = sorted(set(rhs_e3.keys()).union(*[c.keys() for c in cols_e3]))
    rows, rhs = [], []
    for p in pows_e1:
        rows.append([c.get(p, Fraction(0)) for c in cols_e1])
        rhs.append(rhs_e1.get(p, Fraction(0)))
    for p in pows_e3:
        rows.append([c.get(p, Fraction(0)) for c in cols_e3])
        rhs.append(rhs_e3.get(p, Fraction(0)))
    comp, rank, sol, null = solve_linear_system(rows, rhs)
    unique_xi = comp and len(null) == 1 and null[0][-1] == 0
    return ('ok', j, k, sol[-1] if comp else None, (ranks_1[+1], ranks_1[-1], rank), (comp, unique_xi))

def generate_rational_points(N, target_count):
    """
    Generate rational points (j, k) on j^2 - W0 k^2 = 5 using lines through (N, 1)
    with small integer slopes m = +1, -1, +2, -2, ...
    Avoids k in {0, +-1, +-1/2} and duplicate K = k^2.
    """
    W0 = Fraction(N * N - 5)
    pts = []
    seen_K = set()
    m_abs = 1
    while len(pts) < target_count:
        for m_int in (m_abs, -m_abs):
            m = Fraction(m_int)
            denom = m * m - W0
            if denom == 0:
                continue
            k = (m * m - 2 * N * m + W0) / denom
            j = (-N * m * m + 2 * W0 * m - N * W0) / denom
            if k == 0 or abs(k) == 1 or abs(k) == Fraction(1, 2):
                continue
            K = k * k
            if K in seen_K:
                continue
            seen_K.add(K)
            pts.append((j, k))
            if len(pts) >= target_count:
                break
        m_abs += 1
    return pts

# ==============================================================================
# 5. Part D: Resonance k and u-expansion
# ==============================================================================
def find_resonances(N, count=3):
    D = N * N - 5
    a0 = math.isqrt(D)
    m, d, a = 0, 1, a0
    num1, num2 = 1, a0
    den1, den2 = 0, 1
    sols = []
    while len(sols) < count:
        if num2 * num2 - D * den2 * den2 == 5 and den2 >= 2:
            sols.append((num2, den2))
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
        num1, num2 = num2, a * num2 + num1
        den1, den2 = den2, a * den2 + den1
    return sols

def shift_poly(poly, x0):
    d = len(poly) - 1
    res = [Fraction(0)] * (d + 1)
    for i, c in enumerate(poly):
        for r in range(i + 1):
            res[r] += c * math.comb(i, r) * (x0 ** (i - r))
    return res

# ==============================================================================
# 6. Main driver with per-N checkpointing
# ==============================================================================
TARGETS = {7: 306, 9: 378, 11: 450, 13: 522, 15: 594, 17: 666, 19: 738}

def run_for_N(N):
    t0 = time.time()
    ab = compute_ab(N)
    W0 = ab['W0']
    W2 = ab['W2']
    L2 = ab['L2']
    SN = ab['SN']
    bg = build_bg_modes(ab)

    target_pts = TARGETS[N]
    # Generate a few extra candidate points in case any hit a pole of R_N(K)
    cand_pts = generate_rational_points(N, target_pts + 20)

    with Pool(processes=2, initializer=_init_worker, initargs=(bg,)) as pool:
        raw_results = pool.map(solve_point_worker, cand_pts)

    valid = []
    skipped = []
    for res in raw_results:
        status = res[0]
        if status == 'ok':
            _, j, k, xi, ranks, flags = res
            valid.append((j, k, xi, ranks, flags))
            if len(valid) == target_pts:
                break
        else:
            skipped.append((status, str(res[1]), str(res[2]), res[3], res[4], res[5]))

    n_used = len(valid)
    exp_r1 = 2 * (N + 2)
    exp_r2 = 2 * (2 * N + 1)
    all_compat = all(flags[0] for (_, _, _, _, flags) in valid)
    all_ranks_ok = all(r == (exp_r1, exp_r1, exp_r2) for (_, _, _, r, _) in valid)
    all_unique_xi = all(flags[1] for (_, _, _, _, flags) in valid)

    # Interpolate R_N(K) = P(K)/Q(K), deg P = deg Q = D = N + 2, monic Q
    D = N + 2
    n_interp = 2 * D + 1
    rows, rhs = [], []
    for j, k, xi, _, _ in valid[:n_interp]:
        K = k * k
        row = [K**i for i in range(D + 1)] + [-xi * (K**i) for i in range(D)]
        rows.append(row)
        rhs.append(xi * (K**D))
    icomp, irank, isol, inull = solve_linear_system(rows, rhs)
    assert icomp and irank == n_interp and len(inull) == 0, f"Interpolation failed for N={N}"
    P = isol[:D + 1]
    Q = isol[D + 1:] + [Fraction(1)]
    g_pq = poly_gcd(P, Q)
    coprime = (len(g_pq) == 1)

    # Verify ALL remaining points EXACTLY
    n_extra = n_used - n_interp
    extra_ok = 0
    for j, k, xi, _, _ in valid[n_interp:]:
        K = k * k
        pval = sum(P[i] * (K**i) for i in range(D + 1))
        qval = sum(Q[i] * (K**i) for i in range(D + 1))
        if qval != 0 and pval / qval == xi:
            extra_ok += 1

    lim_inf = P[D] / Q[D]
    target_lim = Fraction(-2) * W0 * L2
    lim_match = (lim_inf == target_lim)

    # Part D
    res_sols = find_resonances(N, 3)
    res_k = [k for _, k in res_sols]
    r1 = res_k[0]
    K0 = Fraction(r1 * r1)
    Q_u = shift_poly(Q, K0)
    PWQ = [P[i] - W2 * Q[i] for i in range(D + 1)]
    PWQ_u = shift_poly(PWQ, K0)
    Q_u_all_pos = all(c > 0 for c in Q_u)
    PWQ_u_all_neg = all(c < 0 for c in PWQ_u)

    dt = time.time() - t0
    out = {
        'N': N,
        'W0': int(W0),
        'W2': f"{W2.numerator}/{W2.denominator}",
        'W2_float': f"{float(W2):.10e}",
        'L2': f"{L2.numerator}/{L2.denominator}",
        'L2_float': f"{float(L2):.10e}",
        'SN': f"{SN.numerator}/{SN.denominator}",
        'SN_float': f"{float(SN):.10e}",
        'part_C': {
            'n_points': n_used,
            'n_interp': n_interp,
            'n_extra': n_extra,
            'extra_exact_matches': extra_ok,
            'skipped_poles_count': len(skipped),
            'all_compatible': all_compat,
            'expected_ranks': [exp_r1, exp_r1, exp_r2],
            'all_ranks_match': all_ranks_ok,
            'all_xi_unique': all_unique_xi,
            'deg_P': D,
            'deg_Q': D,
            'P_Q_coprime': coprime,
            'lim_K_inf': f"{lim_inf.numerator}/{lim_inf.denominator}",
            'minus_2_W0_L2': f"{target_lim.numerator}/{target_lim.denominator}",
            'lim_matches_minus_2_W0_L2': lim_match,
        },
        'part_D': {
            'resonances_k': res_k,
            'r1': r1,
            'Q_u_all_positive': Q_u_all_pos,
            'P_minus_W2Q_u_all_negative': PWQ_u_all_neg,
            'Q_u_min_coeff_float': f"{float(min(Q_u)):.6e}",
            'PWQ_u_max_coeff_float': f"{float(max(PWQ_u)):.6e}",
        },
        'elapsed_sec': round(dt, 2),
    }

    # Save per-N checkpoint
    ckpt_dir = 'artifacts/file_generation/ttl=63d/intermediate/checkpoints'
    os.makedirs(ckpt_dir, exist_ok=True)
    with open(f'{ckpt_dir}/N_{N}.json', 'w') as f:
        json.dump(out, f, indent=2)

    print(
        f"N={N:2d} ({dt:5.1f}s) | pts={n_used} (extra {extra_ok}/{n_extra}) | "
        f"compat={all_compat} ranks={all_ranks_ok} uniq={all_unique_xi} coprime={coprime} | "
        f"lim=={-2}W0L2:{lim_match} | D: Q(u)>0:{Q_u_all_pos} (P-W2Q)(u)<0:{PWQ_u_all_neg} | "
        f"k={res_k}",
        flush=True
    )
    return out

if __name__ == '__main__':
    t_total = time.time()
    all_out = {}
    for N in [7, 9, 11, 13, 15, 17, 19]:
        all_out[str(N)] = run_for_N(N)
    with open('artifacts/file_generation/ttl=63d/intermediate/all_results.json', 'w') as f:
        json.dump(all_out, f, indent=2)
    print(f"ALL DONE in {time.time() - t_total:.2f}s", flush=True)
