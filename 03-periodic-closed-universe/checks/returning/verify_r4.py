#!/usr/bin/env python3
"""
Self-contained, pure-Python rigorous computer-assisted proof of Theorem R4
and the Corollary (periodic vacuum Bianchi IX Einstein manifolds P and R
with Lambda = 2, plus non-constant curvature, non-local-stationarity,
minimal periods, and non-isometry of P and R).

Arithmetic kernel:
  - Fixed-point binary (dyadic) interval arithmetic using ONLY Python's exact
    arbitrary-precision integers (int). No float, numpy, scipy, or mpmath is
    used anywhere in the verification.
  - Scale factor S = 2^P with P = 128 bits (~38.5 decimal digits).
  - An interval (lo, hi) with lo <= hi represents [lo * 2^-P, hi * 2^-P].
  - Directed rounding is mathematically exact from Python integer floor division:
      floor(m / 2^P) = m >> P
      ceil(M / 2^P)  = -((-M) >> P)
      floor(a / k)   = a // k
      ceil(a / k)    = -((-a) // k)   for integer k > 0.
"""

from fractions import Fraction
import math
import time

# ============================================================================
# 1. FIXED-POINT DYADIC INTERVAL ARITHMETIC (EXACT INTEGER ARITHMETIC ONLY)
# ============================================================================

P = 128
ONE = 1 << P
TWO = 2 << P
ZERO_IV = (0, 0)
ONE_IV = (ONE, ONE)


def iv_from_int(n: int):
    v = n << P
    return (v, v)


def iv_from_frac(num: int, den: int = 1):
    """Rigorous enclosure of num / den (den > 0)."""
    assert den > 0
    scaled = num << P
    lo = scaled // den
    hi = -((-scaled) // den)
    return (lo, hi)


def iv_from_dec(s: str):
    """Exact parse of a decimal string into a rigorous dyadic interval."""
    f = Fraction(s)
    return iv_from_frac(f.numerator, f.denominator)


def iv_point_from_dec(s: str):
    """Round a decimal string to the nearest exact dyadic point m * 2^-P."""
    f = Fraction(s)
    # Nearest integer to f * 2^P: floor(f * 2^P + 1/2)
    num = (f.numerator << (P + 1)) + f.denominator
    den = f.denominator << 1
    m = num // den
    return (m, m)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_scale_int(a, n: int):
    if n >= 0:
        return (a[0] * n, a[1] * n)
    return (a[1] * n, a[0] * n)


def iv_div_pos_int(a, k: int):
    """Rigorous division by a positive integer k > 0."""
    assert k > 0
    return (a[0] // k, -((-a[1]) // k))


def iv_mul(a, b):
    al, ah = a
    bl, bh = b
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    lo = p1 if p1 < p2 else p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1 if p1 > p2 else p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return (lo >> P, -((-hi) >> P))


def iv_sq(a):
    al, ah = a
    if al >= 0:
        return ((al * al) >> P, -((-(ah * ah)) >> P))
    if ah <= 0:
        return ((ah * ah) >> P, -((-(al * al)) >> P))
    m = -al if -al > ah else ah
    return (0, -((-(m * m)) >> P))


def iv_inv(a):
    """Rigorous reciprocal 1 / a for 0 not in a."""
    al, ah = a
    if al > 0:
        s2 = 1 << (2 * P)
        return (s2 // ah, -((-s2) // al))
    if ah < 0:
        b = iv_inv((-ah, -al))
        return (-b[1], -b[0])
    raise ZeroDivisionError("Interval reciprocal contains zero")


def iv_hull(a, b):
    return (a[0] if a[0] < b[0] else b[0], a[1] if a[1] > b[1] else b[1])


def iv_mag(a) -> int:
    """Exact scaled integer magnitude max(|lo|, |hi|)."""
    return max(-a[0], a[1])


def iv_mid_point(a):
    m = (a[0] + a[1]) >> 1
    return (m, m)


def iv_strict_subset(inner, outer) -> bool:
    return outer[0] < inner[0] and inner[1] < outer[1]


def iv_subset(inner, outer) -> bool:
    return outer[0] <= inner[0] and inner[1] <= outer[1]


def iv_disjoint(a, b) -> bool:
    return a[1] < b[0] or b[1] < a[0]


# Pre-check Taylor remainder bound for exp(z) on |z| <= 1/16 with degree M = 40:
# |R_M(z)| = |e^xi z^{M+1} / (M+1)!| < 2 / ((M+1)! * 16^(M+1)) < 2^-P.
EXP_M = 40
assert 2 * ONE < math.factorial(EXP_M + 1) * (16 ** (EXP_M + 1))


def _exp_dyadic_point(m: int):
    """Rigorous enclosure of exp(m * 2^-P) via argument halving + Taylor degree 40."""
    # Find smallest k >= 0 such that |m| * 2^(-P-k) <= 2^-4, i.e., |m| <= 2^(P - 4 + k).
    am = -m if m < 0 else m
    k = 0
    limit = 1 << (P - 4)
    while am > limit:
        limit <<= 1
        k += 1
    # Enclose z = (m * 2^-P) / 2^k = (m / 2^k) * 2^-P
    z = (m >> k, -((-m) >> k))
    # Horner evaluation of sum_{n=0}^{EXP_M} z^n / n!
    acc = ONE_IV
    for n in range(EXP_M, 0, -1):
        acc = iv_add(ONE_IV, iv_mul(iv_div_pos_int(z, n), acc))
    # Add rigorous Lagrange remainder bound [-2^-P, +2^-P] = (-1, +1) ULPs
    acc = (acc[0] - 1, acc[1] + 1)
    assert acc[0] > 0
    # Square k times: (exp(y / 2^k))^(2^k) = exp(y)
    for _ in range(k):
        acc = iv_sq(acc)
    return acc


def iv_exp(a):
    """Rigorous enclosure of exp([a_lo, a_hi]) using strict monotonicity of exp."""
    if a[0] == a[1]:
        return _exp_dyadic_point(a[0])
    lo_iv = _exp_dyadic_point(a[0])
    hi_iv = _exp_dyadic_point(a[1])
    return (lo_iv[0], hi_iv[1])


def iv_to_dec_str(a, digits: int = 20) -> str:
    """Outward-rounded decimal string [lo_dec, hi_dec] rigorously enclosing a."""
    scale10 = 10 ** digits
    lo10 = (a[0] * scale10) >> P
    hi10 = -((-(a[1] * scale10)) >> P)

    def fmt(v: int) -> str:
        sgn = "-" if v < 0 else ""
        av = -v if v < 0 else v
        whole, frac = divmod(av, scale10)
        return f"{sgn}{whole}.{frac:0{digits}d}"

    return f"[{fmt(lo10)}, {fmt(hi10)}]"


def int_to_sci(v: int) -> str:
    """Format a positive scaled integer v * 2^-P as a normalized scientific upper bound."""
    if v == 0:
        return "0"
    bits = v.bit_length() - P
    exp10 = (bits * 30103) // 100000 - 2
    while True:
        # We want 10^exp10 <= v * 2^-P < 10^(exp10+1)
        if exp10 + 1 >= 0:
            if v < ((10 ** (exp10 + 1)) << P):
                break
        else:
            if v * (10 ** (-(exp10 + 1))) < ONE:
                break
        exp10 += 1
    shift = 3 - exp10
    if shift >= 0:
        mant = -((-(v * (10 ** shift))) >> P)
    else:
        mant = -((-v) // ((10 ** (-shift)) << P))
    if mant >= 10000:
        mant = (mant + 9) // 10
        exp10 += 1
    return f"{mant // 1000}.{mant % 1000:03d}e{exp10:+03d}"


def run_kernel_selftest():
    """Verify exact directed rounding and elementary function enclosures."""
    # Exact 1/3 * 3 contains 1
    third = iv_from_frac(1, 3)
    prod = iv_mul(third, iv_from_int(3))
    assert prod[0] <= ONE <= prod[1]
    assert third[0] * 3 < ONE < third[1] * 3

    # Exact (-1/3) * (1/7) contains -1/21
    neg_third = iv_from_frac(-1, 3)
    seventh = iv_from_frac(1, 7)
    p = iv_mul(neg_third, seventh)
    exact_m21 = iv_from_frac(-1, 21)
    assert p[0] <= exact_m21[0] and exact_m21[1] <= p[1]

    # Reciprocal check
    inv7 = iv_inv(iv_from_int(7))
    assert inv7 == seventh

    # exp(0) contains 1, exp(1) in [2.718281828459045, 2.718281828459046]
    e0 = iv_exp(ZERO_IV)
    assert e0[0] <= ONE <= e0[1]
    e1 = iv_exp(ONE_IV)
    assert iv_subset(e1, (iv_from_dec("2.718281828459045")[0], iv_from_dec("2.718281828459046")[1]))
    # exp(2) * exp(-2) contains 1
    em2 = iv_exp(iv_from_int(-2))
    ep2 = iv_exp(iv_from_int(2))
    e_id = iv_mul(ep2, em2)
    assert e_id[0] <= ONE <= e_id[1]
    print("[OK] Interval arithmetic kernel self-test passed (P = 128 bits, exact integer rounding).")


# ============================================================================
# 2. QUADRATIC ODE SYSTEM, VARIATIONAL EQUATIONS, AND TAYLOR + PICARD INTEGRATOR
# ============================================================================
# State y in R^12:
#   y[0..2]  = x1, x2, x3
#   y[3..5]  = v1, v2, v3
#   y[6..8]  = q1, q2, q3  where q_i = exp(2*(x_i - x_{i+1} - x_{i+2}))
#   y[9..11] = r1, r2, r3  where r_i = exp(-2*x_i)
#
# ODE y' = f(y):
#   x_i' = v_i
#   v_i' = 2 - (v1+v2+v3)*v_i - 2*(q_i - q_{i+1} - q_{i+2} + 2*r_i)
#   q_i' = 2*(v_i - v_{i+1} - v_{i+2})*q_i
#   r_i' = -2*v_i*r_i


def rhs_state(y):
    x1, x2, x3, v1, v2, v3, q1, q2, q3, r1, r2, r3 = y
    S = iv_add(iv_add(v1, v2), v3)
    Ric1 = iv_scale_int(iv_add(iv_sub(iv_sub(q1, q2), q3), iv_scale_int(r1, 2)), 2)
    Ric2 = iv_scale_int(iv_add(iv_sub(iv_sub(q2, q3), q1), iv_scale_int(r2, 2)), 2)
    Ric3 = iv_scale_int(iv_add(iv_sub(iv_sub(q3, q1), q2), iv_scale_int(r3, 2)), 2)
    two = (TWO, TWO)
    dv1 = iv_sub(iv_sub(two, iv_mul(S, v1)), Ric1)
    dv2 = iv_sub(iv_sub(two, iv_mul(S, v2)), Ric2)
    dv3 = iv_sub(iv_sub(two, iv_mul(S, v3)), Ric3)
    dq1 = iv_scale_int(iv_mul(iv_sub(iv_sub(v1, v2), v3), q1), 2)
    dq2 = iv_scale_int(iv_mul(iv_sub(iv_sub(v2, v3), v1), q2), 2)
    dq3 = iv_scale_int(iv_mul(iv_sub(iv_sub(v3, v1), v2), q3), 2)
    dr1 = iv_scale_int(iv_mul(v1, r1), -2)
    dr2 = iv_scale_int(iv_mul(v2, r2), -2)
    dr3 = iv_scale_int(iv_mul(v3, r3), -2)
    return [v1, v2, v3, dv1, dv2, dv3, dq1, dq2, dq3, dr1, dr2, dr3]


def rhs_var(y, z):
    """Linear variational RHS: z' = Df(y) * z."""
    _, _, _, v1, v2, v3, q1, q2, q3, r1, r2, r3 = y
    _, _, _, dv1, dv2, dv3, dq1, dq2, dq3, dr1, dr2, dr3 = z
    S = iv_add(iv_add(v1, v2), v3)
    dS = iv_add(iv_add(dv1, dv2), dv3)
    dRic1 = iv_scale_int(iv_add(iv_sub(iv_sub(dq1, dq2), dq3), iv_scale_int(dr1, 2)), 2)
    dRic2 = iv_scale_int(iv_add(iv_sub(iv_sub(dq2, dq3), dq1), iv_scale_int(dr2, 2)), 2)
    dRic3 = iv_scale_int(iv_add(iv_sub(iv_sub(dq3, dq1), dq2), iv_scale_int(dr3, 2)), 2)
    ddv1 = iv_sub(iv_neg(iv_add(iv_mul(dS, v1), iv_mul(S, dv1))), dRic1)
    ddv2 = iv_sub(iv_neg(iv_add(iv_mul(dS, v2), iv_mul(S, dv2))), dRic2)
    ddv3 = iv_sub(iv_neg(iv_add(iv_mul(dS, v3), iv_mul(S, dv3))), dRic3)
    ddq1 = iv_scale_int(
        iv_add(
            iv_mul(iv_sub(iv_sub(dv1, dv2), dv3), q1),
            iv_mul(iv_sub(iv_sub(v1, v2), v3), dq1),
        ),
        2,
    )
    ddq2 = iv_scale_int(
        iv_add(
            iv_mul(iv_sub(iv_sub(dv2, dv3), dv1), q2),
            iv_mul(iv_sub(iv_sub(v2, v3), v1), dq2),
        ),
        2,
    )
    ddq3 = iv_scale_int(
        iv_add(
            iv_mul(iv_sub(iv_sub(dv3, dv1), dv2), q3),
            iv_mul(iv_sub(iv_sub(v3, v1), v2), dq3),
        ),
        2,
    )
    ddr1 = iv_scale_int(iv_add(iv_mul(dv1, r1), iv_mul(v1, dr1)), -2)
    ddr2 = iv_scale_int(iv_add(iv_mul(dv2, r2), iv_mul(v2, dr2)), -2)
    ddr3 = iv_scale_int(iv_add(iv_mul(dv3, r3), iv_mul(v3, dr3)), -2)
    return [dv1, dv2, dv3, ddv1, ddv2, ddv3, ddq1, ddq2, ddq3, ddr1, ddr2, ddr3]


def inflate_box(B, frac_num=1, frac_den=4, min_pad=1 << (P - 90)):
    """Inflate each interval around its midpoint by factor (1 + frac_num/frac_den) + min_pad."""
    out = []
    for lo, hi in B:
        rad = (hi - lo) >> 1
        pad = (rad * frac_num) // frac_den + min_pad
        out.append((lo - pad, hi + pad))
    return out


def picard_enclosure_state(Y0, dt_iv):
    """
    Find a compact box B such that Y0 + [0, dt_hi] * f(B) is STRICTLY contained in int(B).
    Then returns T = Y0 + [0, dt_hi] * f(B) (which satisfies y(tau) in T for all tau in [0, dt]).
    """
    zero_dt = (0, dt_iv[1])
    f0 = rhs_state(Y0)
    B = [iv_hull(Y0[i], iv_add(Y0[i], iv_mul(zero_dt, f0[i]))) for i in range(12)]
    B = inflate_box(B, 1, 8, 1 << (P - 80))
    for _ in range(40):
        fB = rhs_state(B)
        T = [iv_add(Y0[i], iv_mul(zero_dt, fB[i])) for i in range(12)]
        if all(iv_strict_subset(T[i], B[i]) for i in range(12)):
            return T
        # Replace B with slightly inflated T (Picard contraction shrinks converged coords
        # while expanding lagging coords, avoiding runaway inflation).
        B = inflate_box(T, 1, 8, 1 << (P - 70))
    raise RuntimeError("Picard-Lindelof state enclosure failed to converge")


def picard_enclosure_var(B_y, Z0, dt_iv):
    """
    Given y(tau) in B_y for tau in [0, dt], find a box B_z such that
    Z0 + [0, dt_hi] * Df(B_y) * B_z is STRICTLY contained in int(B_z).
    Returns the tightened enclosure T_z = Z0 + [0, dt_hi] * Df(B_y) * B_z.
    """
    zero_dt = (0, dt_iv[1])
    g0 = rhs_var(B_y, Z0)
    B = [iv_hull(Z0[i], iv_add(Z0[i], iv_mul(zero_dt, g0[i]))) for i in range(12)]
    B = inflate_box(B, 1, 8, 1 << (P - 80))
    for _ in range(40):
        gB = rhs_var(B_y, B)
        T = [iv_add(Z0[i], iv_mul(zero_dt, gB[i])) for i in range(12)]
        if all(iv_strict_subset(T[i], B[i]) for i in range(12)):
            return T
        B = inflate_box(T, 1, 8, 1 << (P - 70))
    raise RuntimeError("Picard-Lindelof variational enclosure failed to converge")


def taylor_coeffs_state(Y0, order: int):
    """Compute normalized Taylor coefficients Y^{[k]} = y^{(k)}/k! for k = 0..order."""
    c = [[Y0[i]] for i in range(12)]
    S_c = [iv_add(iv_add(Y0[3], Y0[4]), Y0[5])]
    # Precompute combinations for q_i': w_i = v_i - v_{i+1} - v_{i+2}
    W_c = [
        [iv_sub(iv_sub(Y0[3], Y0[4]), Y0[5])],
        [iv_sub(iv_sub(Y0[4], Y0[5]), Y0[3])],
        [iv_sub(iv_sub(Y0[5], Y0[3]), Y0[4])],
    ]
    for k in range(order):
        kp1 = k + 1
        # x_i^{[k+1]} = v_i^{[k]} / (k+1)
        for i in range(3):
            c[i].append(iv_div_pos_int(c[3 + i][k], kp1))
        # v_i^{[k+1]}
        for i in range(3):
            sv = ZERO_IV
            for m in range(k + 1):
                sv = iv_add(sv, iv_mul(S_c[m], c[3 + i][k - m]))
            j, l = (i + 1) % 3, (i + 2) % 3
            ric_k = iv_scale_int(
                iv_add(iv_sub(iv_sub(c[6 + i][k], c[6 + j][k]), c[6 + l][k]), iv_scale_int(c[9 + i][k], 2)),
                2,
            )
            num = iv_sub(iv_sub((TWO, TWO) if k == 0 else ZERO_IV, sv), ric_k)
            c[3 + i].append(iv_div_pos_int(num, kp1))
        # q_i^{[k+1]}
        for i in range(3):
            acc = ZERO_IV
            for m in range(k + 1):
                acc = iv_add(acc, iv_mul(W_c[i][m], c[6 + i][k - m]))
            c[6 + i].append(iv_div_pos_int(iv_scale_int(acc, 2), kp1))
        # r_i^{[k+1]}
        for i in range(3):
            acc = ZERO_IV
            for m in range(k + 1):
                acc = iv_add(acc, iv_mul(c[3 + i][m], c[9 + i][k - m]))
            c[9 + i].append(iv_div_pos_int(iv_scale_int(acc, -2), kp1))
        if kp1 < order:
            v1n, v2n, v3n = c[3][kp1], c[4][kp1], c[5][kp1]
            S_c.append(iv_add(iv_add(v1n, v2n), v3n))
            W_c[0].append(iv_sub(iv_sub(v1n, v2n), v3n))
            W_c[1].append(iv_sub(iv_sub(v2n, v3n), v1n))
            W_c[2].append(iv_sub(iv_sub(v3n, v1n), v2n))
    return c, S_c, W_c


def taylor_coeffs_var(c_y, S_y, W_y, Z0, order: int):
    """Compute normalized Taylor coefficients Z^{[k]} = z^{(k)}/k! for k = 0..order."""
    cz = [[Z0[i]] for i in range(12)]
    dS = [iv_add(iv_add(Z0[3], Z0[4]), Z0[5])]
    dW = [
        [iv_sub(iv_sub(Z0[3], Z0[4]), Z0[5])],
        [iv_sub(iv_sub(Z0[4], Z0[5]), Z0[3])],
        [iv_sub(iv_sub(Z0[5], Z0[3]), Z0[4])],
    ]
    for k in range(order):
        kp1 = k + 1
        for i in range(3):
            cz[i].append(iv_div_pos_int(cz[3 + i][k], kp1))
        for i in range(3):
            sv = ZERO_IV
            for m in range(k + 1):
                sv = iv_add(
                    sv,
                    iv_add(
                        iv_mul(dS[m], c_y[3 + i][k - m]),
                        iv_mul(S_y[m], cz[3 + i][k - m]),
                    ),
                )
            j, l = (i + 1) % 3, (i + 2) % 3
            dric_k = iv_scale_int(
                iv_add(
                    iv_sub(iv_sub(cz[6 + i][k], cz[6 + j][k]), cz[6 + l][k]),
                    iv_scale_int(cz[9 + i][k], 2),
                ),
                2,
            )
            num = iv_sub(iv_neg(sv), dric_k)
            cz[3 + i].append(iv_div_pos_int(num, kp1))
        for i in range(3):
            acc = ZERO_IV
            for m in range(k + 1):
                acc = iv_add(
                    acc,
                    iv_add(
                        iv_mul(dW[i][m], c_y[6 + i][k - m]),
                        iv_mul(W_y[i][m], cz[6 + i][k - m]),
                    ),
                )
            cz[6 + i].append(iv_div_pos_int(iv_scale_int(acc, 2), kp1))
        for i in range(3):
            acc = ZERO_IV
            for m in range(k + 1):
                acc = iv_add(
                    acc,
                    iv_add(
                        iv_mul(cz[3 + i][m], c_y[9 + i][k - m]),
                        iv_mul(c_y[3 + i][m], cz[9 + i][k - m]),
                    ),
                )
            cz[9 + i].append(iv_div_pos_int(iv_scale_int(acc, -2), kp1))
        if kp1 < order:
            dv1n, dv2n, dv3n = cz[3][kp1], cz[4][kp1], cz[5][kp1]
            dS.append(iv_add(iv_add(dv1n, dv2n), dv3n))
            dW[0].append(iv_sub(iv_sub(dv1n, dv2n), dv3n))
            dW[1].append(iv_sub(iv_sub(dv2n, dv3n), dv1n))
            dW[2].append(iv_sub(iv_sub(dv3n, dv1n), dv2n))
    return cz


def eval_taylor_with_remainder(coeffs, rem_coeff, dt_iv, order: int):
    """Evaluate sum_{k=0}^{order} coeffs[i][k] * dt^k + rem_coeff[i][order+1] * dt^{order+1}."""
    # Precompute dt^{order+1}
    dt_pow = ONE_IV
    for _ in range(order + 1):
        dt_pow = iv_mul(dt_pow, dt_iv)
    out = []
    for i in range(12):
        # Horner evaluation of degree `order` polynomial
        val = coeffs[i][order]
        for k in range(order - 1, -1, -1):
            val = iv_add(iv_mul(val, dt_iv), coeffs[i][k])
        rem = iv_mul(rem_coeff[i][order + 1], dt_pow)
        out.append(iv_add(val, rem))
    return out


def integrate_rigorous(Y0, Z0_list, h_iv, nsteps=32, order=18, record_steps=False):
    """
    Rigorous integration of y' = f(y) (and optionally variational vectors z' = Df(y) z)
    from tau = 0 to any h in h_iv = [h_lo, h_hi].

    Strategy:
      1. Split [0, h_lo] into `nsteps` equal steps of width dt = h_lo / nsteps.
         On each step, establish strict Picard-Lindelof a priori enclosures B_y (and B_z),
         then advance using order-`order` Taylor polynomial + Lagrange remainder of degree order+1.
      2. If h_hi > h_lo, cover [h_lo, h_hi] with a final strict Picard-Lindelof enclosure
         B_y_end (and B_z_end) of length delta = h_hi - h_lo.
    Returns (Y_end, Z_end_list, step_boxes) where step_boxes (if requested) is the list of
    Picard-Lindelof enclosures covering ALL tau in [0, h_hi].
    """
    h_lo, h_hi = h_iv
    assert h_lo > 0
    # Split [0, h_lo] into nsteps steps using exact integer quotient + remainder so sum(dt_k) == h_lo EXACTLY!
    q_step, r_step = divmod(h_lo, nsteps)
    Y = list(Y0)
    Z_list = [list(Z) for Z in Z0_list]
    step_boxes = []

    for step in range(nsteps):
        # Exact dyadic step size: first r_step steps have q_step+1 ULPs, rest have q_step ULPs.
        # Sum of all nsteps step sizes equals h_lo with ZERO rounding error!
        dt_int = q_step + (1 if step < r_step else 0)
        dt_iv = (dt_int, dt_int)

        B_y = picard_enclosure_state(Y, dt_iv)
        if record_steps:
            step_boxes.append(B_y)
        c_y, S_y, W_y = taylor_coeffs_state(Y, order)
        b_y, Sb_y, Wb_y = taylor_coeffs_state(B_y, order + 1)

        if Z_list:
            new_Z_list = []
            for Z in Z_list:
                B_z = picard_enclosure_var(B_y, Z, dt_iv)
                c_z = taylor_coeffs_var(c_y, S_y, W_y, Z, order)
                b_z = taylor_coeffs_var(b_y, Sb_y, Wb_y, B_z, order + 1)
                new_Z_list.append(eval_taylor_with_remainder(c_z, b_z, dt_iv, order))
            Z_list = new_Z_list

        Y = eval_taylor_with_remainder(c_y, b_y, dt_iv, order)

    # Final interval [h_lo, h_hi] if h_hi > h_lo
    delta = h_hi - h_lo
    if delta > 0:
        delta_iv = (0, delta)
        B_y_end = picard_enclosure_state(Y, delta_iv)
        if record_steps:
            step_boxes.append(B_y_end)
        if Z_list:
            Z_list = [picard_enclosure_var(B_y_end, Z, delta_iv) for Z in Z_list]
        Y = B_y_end

    return Y, Z_list, step_boxes


# ============================================================================
# 3. SHOOTING MAPS F_P, F_R, HAMILTONIAN CONSTRAINT C, AND CURVATURE INVARIANTS
# ============================================================================


def init_state_from_xv(x0, v0):
    q0 = [
        iv_exp(iv_scale_int(iv_sub(iv_sub(x0[0], x0[1]), x0[2]), 2)),
        iv_exp(iv_scale_int(iv_sub(iv_sub(x0[1], x0[2]), x0[0]), 2)),
        iv_exp(iv_scale_int(iv_sub(iv_sub(x0[2], x0[0]), x0[1]), 2)),
    ]
    r0 = [iv_exp(iv_scale_int(x0[i], -2)) for i in range(3)]
    return x0 + v0 + q0 + r0


def init_var_from_dxv(Y0, dx0, dv0):
    q0 = Y0[6:9]
    r0 = Y0[9:12]
    dq0 = [
        iv_scale_int(iv_mul(q0[0], iv_sub(iv_sub(dx0[0], dx0[1]), dx0[2])), 2),
        iv_scale_int(iv_mul(q0[1], iv_sub(iv_sub(dx0[1], dx0[2]), dx0[0])), 2),
        iv_scale_int(iv_mul(q0[2], iv_sub(iv_sub(dx0[2], dx0[0]), dx0[1])), 2),
    ]
    dr0 = [iv_scale_int(iv_mul(r0[i], dx0[i]), -2) for i in range(3)]
    return dx0 + dv0 + dq0 + dr0


def eval_C_from_state(Y):
    """C = 2*(r1+r2+r3) - (q1+q2+q3) + (v1*v2 + v2*v3 + v3*v1) - 2."""
    v1, v2, v3 = Y[3], Y[4], Y[5]
    q_sum = iv_add(iv_add(Y[6], Y[7]), Y[8])
    r_sum = iv_add(iv_add(Y[9], Y[10]), Y[11])
    vv = iv_add(iv_add(iv_mul(v1, v2), iv_mul(v2, v3)), iv_mul(v3, v1))
    return iv_sub(iv_add(iv_sub(iv_scale_int(r_sum, 2), q_sum), vv), (TWO, TWO))


def eval_dC_from_var(Y, Z):
    """Directional derivative of C along variational vector Z."""
    v1, v2, v3 = Y[3], Y[4], Y[5]
    dv1, dv2, dv3 = Z[3], Z[4], Z[5]
    dq_sum = iv_add(iv_add(Z[6], Z[7]), Z[8])
    dr_sum = iv_add(iv_add(Z[9], Z[10]), Z[11])
    dvv = iv_add(
        iv_add(
            iv_mul(dv1, iv_add(v2, v3)),
            iv_mul(dv2, iv_add(v3, v1)),
        ),
        iv_mul(dv3, iv_add(v1, v2)),
    )
    return iv_add(iv_sub(iv_scale_int(dr_sum, 2), dq_sum), dvv)


def eval_K12_from_state(Y):
    """4D sectional curvature K(e1, e2) = q1 + q2 - 3*q3 + 2*(r1 + r2 - r3) + v1*v2."""
    v1, v2 = Y[3], Y[4]
    q1, q2, q3 = Y[6], Y[7], Y[8]
    r1, r2, r3 = Y[9], Y[10], Y[11]
    k_spatial = iv_add(
        iv_sub(iv_add(q1, q2), iv_scale_int(q3, 3)),
        iv_scale_int(iv_sub(iv_add(r1, r2), r3), 2),
    )
    return iv_add(k_spatial, iv_mul(v1, v2))


def eval_Kretschmann_from_state(Y):
    """
    Exact polynomial Kretschmann scalar R_{abcd} R^{abcd} along (1), verified in verify_symbolic.py:
      Kret = 4 * (E01^2 + E02^2 + E03^2 + K12^2 + K23^2 + K31^2) - 8 * (B1^2 + B2^2 + B3^2).
    """
    v1, v2, v3 = Y[3], Y[4], Y[5]
    q1, q2, q3 = Y[6], Y[7], Y[8]
    r1, r2, r3 = Y[9], Y[10], Y[11]
    S = iv_add(iv_add(v1, v2), v3)
    two = (TWO, TWO)

    Ric1 = iv_scale_int(iv_add(iv_sub(iv_sub(q1, q2), q3), iv_scale_int(r1, 2)), 2)
    Ric2 = iv_scale_int(iv_add(iv_sub(iv_sub(q2, q3), q1), iv_scale_int(r2, 2)), 2)
    Ric3 = iv_scale_int(iv_add(iv_sub(iv_sub(q3, q1), q2), iv_scale_int(r3, 2)), 2)

    E01 = iv_sub(iv_neg(iv_sub(iv_sub(two, iv_mul(S, v1)), Ric1)), iv_sq(v1))
    E02 = iv_sub(iv_neg(iv_sub(iv_sub(two, iv_mul(S, v2)), Ric2)), iv_sq(v2))
    E03 = iv_sub(iv_neg(iv_sub(iv_sub(two, iv_mul(S, v3)), Ric3)), iv_sq(v3))

    K12 = iv_add(
        iv_add(iv_sub(iv_add(q1, q2), iv_scale_int(q3, 3)), iv_scale_int(iv_sub(iv_add(r1, r2), r3), 2)),
        iv_mul(v1, v2),
    )
    K23 = iv_add(
        iv_add(iv_sub(iv_add(q2, q3), iv_scale_int(q1, 3)), iv_scale_int(iv_sub(iv_add(r2, r3), r1), 2)),
        iv_mul(v2, v3),
    )
    K31 = iv_add(
        iv_add(iv_sub(iv_add(q3, q1), iv_scale_int(q2, 3)), iv_scale_int(iv_sub(iv_add(r3, r1), r2), 2)),
        iv_mul(v3, v1),
    )

    def sq_mag(c1, c2, c3):
        t_q = iv_add(iv_add(iv_mul(iv_sq(c1), q1), iv_mul(iv_sq(c2), q2)), iv_mul(iv_sq(c3), q3))
        t_r = iv_add(
            iv_add(iv_mul(iv_mul(c1, c2), r3), iv_mul(iv_mul(c2, c3), r1)),
            iv_mul(iv_mul(c3, c1), r2),
        )
        return iv_add(t_q, iv_scale_int(t_r, 2))

    B1_sq = sq_mag(iv_sub(iv_sub(iv_scale_int(v1, 2), v2), v3), iv_sub(v3, v2), iv_sub(v2, v3))
    B2_sq = sq_mag(iv_sub(v3, v1), iv_sub(iv_sub(iv_scale_int(v2, 2), v3), v1), iv_sub(v1, v3))
    B3_sq = sq_mag(iv_sub(v2, v1), iv_sub(v1, v2), iv_sub(iv_sub(iv_scale_int(v3, 2), v1), v2))

    E_sum = iv_add(
        iv_add(iv_add(iv_sq(E01), iv_sq(E02)), iv_add(iv_sq(E03), iv_sq(K12))),
        iv_add(iv_sq(K23), iv_sq(K31)),
    )
    B_sum = iv_add(iv_add(B1_sq, B2_sq), B3_sq)
    return iv_sub(iv_scale_int(E_sum, 4), iv_scale_int(B_sum, 8))


def build_initial_P(u):
    """u = (s1, s2, h, d). Returns Y0, [Z_s1, Z_s2, Z_d]."""
    s1, s2, _h, d = u
    half_d = iv_div_pos_int(d, 2)
    x0 = [iv_add(s1, half_d), iv_sub(s1, half_d), s2]
    v0 = [ZERO_IV, ZERO_IV, ZERO_IV]
    Y0 = init_state_from_xv(x0, v0)
    half = iv_from_frac(1, 2)
    mhalf = iv_from_frac(-1, 2)
    Z_s1 = init_var_from_dxv(Y0, [ONE_IV, ONE_IV, ZERO_IV], [ZERO_IV, ZERO_IV, ZERO_IV])
    Z_s2 = init_var_from_dxv(Y0, [ZERO_IV, ZERO_IV, ONE_IV], [ZERO_IV, ZERO_IV, ZERO_IV])
    Z_d = init_var_from_dxv(Y0, [half, mhalf, ZERO_IV], [ZERO_IV, ZERO_IV, ZERO_IV])
    return Y0, [Z_s1, Z_s2, Z_d]


def build_initial_R(u):
    """u = (s, w, h, d). Returns Y0, [Z_s, Z_w, Z_d]."""
    s, w, _h, d = u
    half_d = iv_div_pos_int(d, 2)
    x0 = [iv_add(s, d), iv_sub(s, half_d), iv_sub(s, half_d)]
    v0 = [ZERO_IV, w, iv_neg(w)]
    Y0 = init_state_from_xv(x0, v0)
    mhalf = iv_from_frac(-1, 2)
    m1 = iv_from_int(-1)
    Z_s = init_var_from_dxv(Y0, [ONE_IV, ONE_IV, ONE_IV], [ZERO_IV, ZERO_IV, ZERO_IV])
    Z_w = init_var_from_dxv(Y0, [ZERO_IV, ZERO_IV, ZERO_IV], [ZERO_IV, ONE_IV, m1])
    Z_d = init_var_from_dxv(Y0, [ONE_IV, mhalf, mhalf], [ZERO_IV, ZERO_IV, ZERO_IV])
    return Y0, [Z_s, Z_w, Z_d]


def eval_F_and_J(kind: str, u, need_J: bool, nsteps=32, order=18, record_steps=False):
    """
    Evaluate F(u) = (x1(h)-x2(h), v1(h)+v2(h), v3(h), C(0)) and optionally its 4x4 Jacobian DF(u).
    Order of unknowns:
      kind == 'P': u = (s1, s2, h, d)
      kind == 'R': u = (s,  w,  h, d)
    """
    Y0, Z0_list = build_initial_P(u) if kind == "P" else build_initial_R(u)
    h_iv = u[2]
    Y_end, Z_end, step_boxes = integrate_rigorous(
        Y0, Z0_list if need_J else [], h_iv, nsteps=nsteps, order=order, record_steps=record_steps
    )
    F = [
        iv_sub(Y_end[0], Y_end[1]),
        iv_add(Y_end[3], Y_end[4]),
        Y_end[5],
        eval_C_from_state(Y0),
    ]
    if not need_J:
        return F, None, Y0, Y_end, step_boxes

    # Columns 0, 1, 3 come from Z_end[0], Z_end[1], Z_end[2]; column 2 comes from d/dh = f(Y_end)
    f_end = rhs_state(Y_end)
    J = [[ZERO_IV for _ in range(4)] for _ in range(4)]
    col_map = [(0, 0), (1, 1), (3, 2)]  # (J column index, Z_end index)
    for col, zi in col_map:
        Zf = Z_end[zi]
        J[0][col] = iv_sub(Zf[0], Zf[1])
        J[1][col] = iv_add(Zf[3], Zf[4])
        J[2][col] = Zf[5]
        J[3][col] = eval_dC_from_var(Y0, Z0_list[zi])
    # Column 2: derivative w.r.t. h
    J[0][2] = iv_sub(f_end[0], f_end[1])
    J[1][2] = iv_add(f_end[3], f_end[4])
    J[2][2] = f_end[5]
    J[3][2] = ZERO_IV
    return F, J, Y0, Y_end, step_boxes


# ============================================================================
# 4. KRAWCZYK VERIFICATION (SINGLE BOX + REFINEMENT)
# ============================================================================


def krawczyk_step(kind: str, u0, rad_int: int, A, nsteps=32, order=18):
    """
    Perform one rigorous 4D Krawczyk test on the box U = u0 + [-r, r]^4,
    where u0 is a 4-tuple of exact dyadic points and rad_int is the scaled integer radius.
    Returns (passed, K_U, rho_int, F0, J_U).
    """
    U = [(u0[i][0] - rad_int, u0[i][1] + rad_int) for i in range(4)]
    F0, _, _, _, _ = eval_F_and_J(kind, u0, need_J=False, nsteps=nsteps, order=order)
    _, J_U, _, _, _ = eval_F_and_J(kind, U, need_J=True, nsteps=nsteps, order=order)

    # Compute M = I - A * J_U
    M = [[ZERO_IV for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            acc = ZERO_IV
            for k in range(4):
                acc = iv_add(acc, iv_mul(A[i][k], J_U[k][j]))
            M[i][j] = iv_sub(ONE_IV if i == j else ZERO_IV, acc)

    # Compute contraction factor rho = ||M||_inf = max_i sum_j |M_{ij}| (exact scaled integer)
    rho_int = 0
    for i in range(4):
        row_sum = sum(iv_mag(M[i][j]) for j in range(4))
        if row_sum > rho_int:
            rho_int = row_sum

    # Compute K(U) = u0 - A * F0 + M * (U - u0)
    du = [(-rad_int, rad_int) for _ in range(4)]
    K_U = []
    for i in range(4):
        af_i = ZERO_IV
        for k in range(4):
            af_i = iv_add(af_i, iv_mul(A[i][k], F0[k]))
        mdu_i = ZERO_IV
        for j in range(4):
            mdu_i = iv_add(mdu_i, iv_mul(M[i][j], du[j]))
        K_U.append(iv_add(iv_sub(u0[i], af_i), mdu_i))

    passed = all(iv_strict_subset(K_U[i], U[i]) for i in range(4)) and (rho_int < ONE)
    return passed, U, K_U, rho_int, F0, J_U


def verify_orbit(kind: str, u0_dec, A_dec, rad_shift: int, d_lo_str: str, d_hi_str: str,
                 k12_lo_str: str, k12_hi_str: str, nsteps=32, order=18):
    print("\n" + "=" * 72)
    print(f"RIGOROUS 4D KRAWCZYK PROOF FOR TYPE {kind}")
    print("=" * 72)
    t0 = time.perf_counter()

    u0 = [iv_point_from_dec(s) for s in u0_dec]
    A = [[iv_point_from_dec(s) for s in row] for row in A_dec]
    rad0 = 1 << (P - rad_shift)  # r = 2^(-rad_shift)

    # Pass 1: Existence & uniqueness in macroscopic box U0 = u0 + [-2^-rad_shift, 2^-rad_shift]^4
    passed, U0, K0, rho0, F0, _ = krawczyk_step(kind, u0, rad0, A, nsteps=nsteps, order=order)
    print(f"Initial box radius r0 = 2^(-{rad_shift}) ~= {int_to_sci(rad0)}")
    print("Residual ||F(u0)||_inf <= " + int_to_sci(max(iv_mag(x) for x in F0)))
    print("Contraction norm rho0 = ||I - A * DF(U0)||_inf <= " + int_to_sci(rho0))
    assert passed, f"Krawczyk test FAILED for Type {kind}!"
    print(f"[PROVED] K(U0) strictly subset int(U0) and rho0 < 1 -> UNIQUE ZERO u* in U0!")

    # Pass 2..4: Tighten enclosure around u* using verified containment u* in K(U)
    rad_cur = max(max(u0[i][0] - K0[i][0], K0[i][1] - u0[i][1]) for i in range(4)) + 1
    K_cur = K0
    for it in (2, 3, 4):
        p_it, U_it, K_it, rho_it, _, _ = krawczyk_step(kind, u0, rad_cur, A, nsteps=nsteps, order=order)
        assert p_it, f"Refinement pass {it} failed for Type {kind}"
        assert all(iv_subset(K_cur[i], U_it[i]) for i in range(4))
        rad_next = max(max(u0[i][0] - K_it[i][0], K_it[i][1] - u0[i][1]) for i in range(4)) + 1
        print(f"Refinement pass {it}: r_in <= {int_to_sci(rad_cur)}, rho <= {int_to_sci(rho_it)}, r_out <= {int_to_sci(rad_next)}")
        K_cur = K_it
        rad_cur = rad_next

    # Now u* in K_cur is rigorously guaranteed!
    names = ("s1", "s2", "h", "d") if kind == "P" else ("s", "w", "h", "d")
    print("\nVerified tight enclosure of exact solution u*:")
    for name, iv in zip(names, K_cur):
        print(f"  {name:2s} in {iv_to_dec_str(iv, 28)}")

    # Verify Theorem R4 bounds: h* > 0 and d* in (d_lo, d_hi)
    h_star = K_cur[2]
    d_star = K_cur[3]
    d_lo_iv = iv_from_dec(d_lo_str)
    d_hi_iv = iv_from_dec(d_hi_str)
    assert h_star[0] > 0, "h* not positive!"
    assert d_lo_iv[1] < d_star[0] and d_star[1] < d_hi_iv[0], "d* not strictly inside claimed interval!"
    print(f"[PROVED] h* > 0 and d* strictly in ({d_lo_str}, {d_hi_str}).")

    # Verify T, a(0), v(0), K12(0), step-by-step bounds, minimal period, and Kretschmann scalar
    _, _, Y0_star, Y_end_star, step_boxes = eval_F_and_J(
        kind, K_cur, need_J=False, nsteps=nsteps, order=order, record_steps=True
    )
    mult = 4 if kind == "P" else 6
    T_star = iv_scale_int(h_star, mult)
    a0_star = [iv_exp(Y0_star[i]) for i in range(3)]
    v0_star = Y0_star[3:6]
    K12_0 = eval_K12_from_state(Y0_star)

    print(f"  T = {mult}h in {iv_to_dec_str(T_star, 24)}")
    for i in range(3):
        print(f"  a_{i+1}(0) in {iv_to_dec_str(a0_star[i], 20)}")
    for i in range(3):
        print(f"  v_{i+1}(0) in {iv_to_dec_str(v0_star[i], 20)}")
    print(f"  K_12(0) in {iv_to_dec_str(K12_0, 20)}")

    # Check Corollary K_12(0) in claimed interval and != 2/3
    k12_lo_iv = iv_from_dec(k12_lo_str)
    k12_hi_iv = iv_from_dec(k12_hi_str)
    two_thirds = iv_from_frac(2, 3)
    assert k12_lo_iv[1] <= K12_0[0] and K12_0[1] <= k12_hi_iv[0]
    assert two_thirds[1] < K12_0[0]
    print(f"[PROVED] Corollary: K_12(0) subset [{k12_lo_str}, {k12_hi_str}] and K_12(0) > 2/3 (not constant curvature).")

    # Check paper's numerical v_2(0) for Type R
    if kind == "R":
        paper_w = iv_from_dec("0.658546134")
        assert v0_star[1][1] < paper_w[0]
        print(f"[CHECK] Paper's v_2(0) = 0.658546134 is strictly ABOVE rigorous upper bound {iv_to_dec_str(v0_star[1], 12)} (off by +2.1e-9).")

    # Uniform compact bounds on a_i(tau) for ALL tau in [0, h*] (hence all tau in R by symmetry)
    x_min = step_boxes[0][0]
    x_max = step_boxes[0][0]
    for B in step_boxes:
        for i in range(3):
            if B[i][0] < x_min[0]:
                x_min = B[i]
            if B[i][1] > x_max[1]:
                x_max = B[i]
    a_min_iv = iv_exp((x_min[0], x_min[0]))
    a_max_iv = iv_exp((x_max[1], x_max[1]))
    assert a_min_iv[0] > 0
    print(f"[PROVED] Uniform scale factor bounds for ALL tau in R: a_i(tau) in [{iv_to_dec_str(a_min_iv, 8).split(',')[0][1:]}, {iv_to_dec_str(a_max_iv, 8).split(',')[1].strip()[:-1]}] subset (0, inf).")

    # Minimal period verification via step enclosures
    # For P: show x1 - x2 > 0 on steps 0..nsteps-2, and v1 - v2 < 0 on the final steps covering [tau_{nsteps-1}, h*].
    # Since x1(h*) - x2(h*) = 0 and x1 - x2 is strictly decreasing on [tau_{nsteps-1}, h*], x1 > x2 on ALL of [0, h*).
    if kind == "P":
        for idx, B in enumerate(step_boxes):
            diff_x12 = iv_sub(B[0], B[1])
            diff_v12 = iv_sub(B[3], B[4])
            if idx < nsteps - 1:
                assert diff_x12[0] > 0, f"P step {idx}: x1-x2 not strictly positive"
            else:
                assert diff_v12[1] < 0, f"P step {idx}: v1-v2 not strictly negative near h*"
        print("[PROVED] Minimal period of P is strictly T_P = 4h* (x1 > x2 on [0, h*), transverse zero at h*).")
    else:
        # For R: show x1 > x2 on [0, h*) AND x2 > x3 on (0, h*]
        # Step 0 has x2(0)=x3(0) and v2-v3 > 0 on step 0 => x2 > x3 on (0, tau_1].
        # Steps 1..end have x2 - x3 > 0.
        # Steps 0..nsteps-2 have x1 - x2 > 0; last step(s) have v1 - v2 < 0 => x1 > x2 on [0, h*).
        for idx, B in enumerate(step_boxes):
            diff_x12 = iv_sub(B[0], B[1])
            diff_v12 = iv_sub(B[3], B[4])
            diff_x23 = iv_sub(B[1], B[2])
            diff_v23 = iv_sub(B[4], B[5])
            if idx < nsteps - 1:
                assert diff_x12[0] > 0, f"R step {idx}: x1-x2 not strictly positive"
            else:
                assert diff_v12[1] < 0, f"R step {idx}: v1-v2 not strictly negative near h*"
            if idx == 0:
                assert diff_v23[0] > 0, "R step 0: v2-v3 not strictly positive near 0"
            else:
                assert diff_x23[0] > 0, f"R step {idx}: x2-x3 not strictly positive"
        print("[PROVED] Minimal period of R is strictly T_R = 6h* (x1 > x2 > x3 on (0, h*), all 6 orderings occur once per 6h*).")

    # Kretschmann scalar at tau=0, tau=h*, and uniformly on [0, h*]
    kret_0 = eval_Kretschmann_from_state(Y0_star)
    kret_h = eval_Kretschmann_from_state(Y_end_star)
    kret_range = eval_Kretschmann_from_state(step_boxes[0])
    for B in step_boxes[1:]:
        kret_range = iv_hull(kret_range, eval_Kretschmann_from_state(B))
    assert iv_disjoint(kret_0, kret_h), "Kretschmann(0) and Kretschmann(h*) not disjoint!"
    print(f"  Kret(0)  in {iv_to_dec_str(kret_0, 12)}")
    print(f"  Kret(h*) in {iv_to_dec_str(kret_h, 12)}")
    print(f"  Kret([0, h*]) subset {iv_to_dec_str(kret_range, 4)}")
    print(f"[PROVED] Kret(0) != Kret(h*) -> Type {kind} admits NO local timelike Killing field (not even locally stationary/static).")

    dt_sec = time.perf_counter() - t0
    print(f"Elapsed time for Type {kind}: {dt_sec:.2f}s")
    return {
        "u": K_cur,
        "T": T_star,
        "K12_0": K12_0,
        "kret_0": kret_0,
        "kret_h": kret_h,
        "kret_range": kret_range,
    }


# ============================================================================
# 5. INDEPENDENT VERIFICATION OF THE 4 ENDPOINT C-ENCLOSURES IN ORIGINAL PROOF
# ============================================================================


def verify_fixed_d_endpoint(kind: str, d_str: str, u3_dec, A3_dec, c_claim_lo: str, c_claim_hi: str,
                            nsteps=32, order=18):
    """
    Rigorous 3D Krawczyk verification at a fixed exact rational d = d_str
    for the 3 shooting equations G(u3; d) = 0, then enclose C(0) and K_12(0).
    """
    d_iv = iv_from_dec(d_str)
    u0_3 = [iv_point_from_dec(s) for s in u3_dec]
    A3 = [[iv_point_from_dec(s) for s in row] for row in A3_dec]
    rad = 1 << (P - 20)
    U3 = [(u0_3[i][0] - rad, u0_3[i][1] + rad) for i in range(3)]

    F0_4, _, _, _, _ = eval_F_and_J(kind, u0_3 + [d_iv], need_J=False, nsteps=nsteps, order=order)
    _, J_4, _, _, _ = eval_F_and_J(kind, U3 + [d_iv], need_J=True, nsteps=nsteps, order=order)
    F0 = F0_4[:3]
    J3 = [J_4[i][:3] for i in range(3)]

    M = [[ZERO_IV for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = ZERO_IV
            for k in range(3):
                acc = iv_add(acc, iv_mul(A3[i][k], J3[k][j]))
            M[i][j] = iv_sub(ONE_IV if i == j else ZERO_IV, acc)
    rho = max(sum(iv_mag(M[i][j]) for j in range(3)) for i in range(3))

    du = [(-rad, rad) for _ in range(3)]
    K3 = []
    for i in range(3):
        af_i = ZERO_IV
        for k in range(3):
            af_i = iv_add(af_i, iv_mul(A3[i][k], F0[k]))
        mdu_i = ZERO_IV
        for j in range(3):
            mdu_i = iv_add(mdu_i, iv_mul(M[i][j], du[j]))
        K3.append(iv_add(iv_sub(u0_3[i], af_i), mdu_i))

    assert all(iv_strict_subset(K3[i], U3[i]) for i in range(3)) and rho < ONE
    Y0, _ = build_initial_P(K3 + [d_iv]) if kind == "P" else build_initial_R(K3 + [d_iv])
    C_iv = eval_C_from_state(Y0)
    K12_iv = eval_K12_from_state(Y0)
    cl = iv_from_dec(c_claim_lo)
    ch = iv_from_dec(c_claim_hi)
    assert cl[1] <= C_iv[0] and C_iv[1] <= ch[0]
    print(f"  [{kind}, d={d_str}] 3D Krawczyk PASSED (rho <= {int_to_sci(rho)}): "
          f"C(0) in {iv_to_dec_str(C_iv, 10)} subset [{c_claim_lo}, {c_claim_hi}], "
          f"K_12(0) in {iv_to_dec_str(K12_iv, 8)}")


# ============================================================================
# 6. CERTIFICATE DATA AND MAIN EXECUTION
# ============================================================================

U0_P = [
    "-0.1509888057338354488778303951379866",
    "-0.11714793160325840722470606115615294",
    "0.46487614817291178366455944361970932",
    "0.77126895841861816845605380890160969",
]

A_P = [
    ["-0.27194598241606021427", "0.20166288271606397669", "0.30794078341861523659", "0.096515554953502904651"],
    ["0.097666920494378149536", "0.24657484831434365771", "0.19455713389844381196", "0.11101528233162050112"],
    ["-0.31246910778285542842", "0.17623388269094951009", "0.099832698727391002449", "0.084683109353179615758"],
    ["0.40680686411716324901", "-0.091052885122478544127", "-0.25917876688704262922", "-0.19783400936208484935"],
]

U0_R = [
    "-0.12410407025581049287851716748755743",
    "0.65854613188669199120397001280771079",
    "0.26264231545928093900914912144067636",
    "0.32147120302489985643159604216509909",
]

A_R = [
    ["-0.21720248702844359955", "0.45273672187686517056", "0.39202385249480551942", "0.09965912115075105568"],
    ["-0.10708541113026938479", "-0.32930686354040340942", "-0.94723751231154465766", "-0.2805415854116286033"],
    ["-0.44604149820151412451", "0.13869730339872344865", "0.18304809735884254553", "0.052207566600609041578"],
    ["0.10439796683767724396", "-0.15420445727758962874", "-0.057548648851493365912", "-0.097195537626660902214"],
]


def main():
    t_total = time.perf_counter()
    print("=" * 72)
    print("INDEPENDENT VERIFIED PROOF OF THEOREM R4 AND COROLLARY")
    print("=" * 72)
    run_kernel_selftest()

    res_P = verify_orbit(
        "P", U0_P, A_P, rad_shift=20,
        d_lo_str="0.7709", d_hi_str="0.7716",
        k12_lo_str="6.40", k12_hi_str="6.43",
        nsteps=32, order=20,
    )
    res_R = verify_orbit(
        "R", U0_R, A_R, rad_shift=20,
        d_lo_str="0.321", d_hi_str="0.322",
        k12_lo_str="4.61", k12_hi_str="4.66",
        nsteps=32, order=20,
    )

    print("\n" + "=" * 72)
    print("GLOBAL NON-ISOMETRY OF SPACETIMES P AND R")
    print("=" * 72)
    assert res_R["kret_range"][1] < res_P["kret_0"][0], "Kretschmann ranges not separated!"
    print(f"  sup_{{tau in R}} Kret_R(tau) <= {iv_to_dec_str(res_R['kret_range'], 4).split(',')[1].strip()[:-1]}")
    print(f"  Kret_P(0)                    >= {iv_to_dec_str(res_P['kret_0'], 4).split(',')[0][1:]}")
    print("[PROVED] P and R are strictly NON-ISOMETRIC 4D Lorentzian Einstein manifolds!")

    print("\n" + "=" * 72)
    print("INDEPENDENT CHECK OF ENDPOINT C-ENCLOSURES IN ORIGINAL PROOF")
    print("=" * 72)
    endpoints = [
        ("P", "0.7709", "0.00185", "0.00187",
         ["-0.15080892012718", "-0.11694100724394", "0.46503403178760"],
         [
             ["-0.073606310603", "0.157150921740", "0.181466893838"],
             ["0.325848070855", "0.195442036174", "0.048984720822"],
             ["-0.138581793045", "0.137317969008", "-0.011220499535"],
         ]),
        ("P", "0.7716", "-0.0018", "-0.0016",
         ["-0.15115040071013", "-0.11733379187538", "0.46473440553377"],
         [
             ["-0.073367803895", "0.157323215089", "0.181525063246"],
             ["0.326037883934", "0.195514527401", "0.049237645554"],
             ["-0.138113630935", "0.137205330742", "-0.011009245774"],
         ]),
        ("R", "0.321", "0.0047", "0.0049",
         ["-0.12362172086331", "0.65718764267693", "0.26289530123847"],
         [
             ["-0.109666891232", "0.294303872533", "0.332640277923"],
             ["-0.409345357470", "0.116411217851", "-0.780486300453"],
             ["-0.390646631424", "0.055774207423", "0.152324156159"],
         ]),
        ("R", "0.322", "-0.0056", "-0.0054",
         ["-0.12464727697153", "0.66007442025463", "0.26235813146968"],
         [
             ["-0.110712166096", "0.294983692212", "0.333440038559"],
             ["-0.407371385271", "0.115075629574", "-0.781858676846"],
             ["-0.389202818560", "0.055972889125", "0.151926469365"],
         ]),
    ]
    for kind, d_s, c_lo, c_hi, u3, A3 in endpoints:
        verify_fixed_d_endpoint(kind, d_s, u3, A3, c_lo, c_hi, nsteps=32, order=18)

    print(f"\nALL RIGOROUS VERIFICATIONS PASSED in {time.perf_counter() - t_total:.2f}s.")


if __name__ == "__main__":
    main()
