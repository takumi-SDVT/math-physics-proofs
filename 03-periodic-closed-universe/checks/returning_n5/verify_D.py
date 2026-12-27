# Written by Gemini (Google), 27 December 2026; only this line was added.
from fractions import Fraction
import time
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

def poly_clean(p):
    return {r: v for r, v in p.items() if v != 0}

def poly_add(p1, p2, s2=Fraction(1)):
    out = dict(p1)
    for r, v in p2.items():
        nv = out.get(r, Fraction(0)) + s2 * v
        if nv == 0:
            out.pop(r, None)
        else:
            out[r] = nv
    return out

def poly_scale(p, s):
    if s == 0:
        return {}
    return {r: v * s for r, v in p.items()}

def poly_mul(p1, p2):
    if not p1 or not p2:
        return {}
    out = {}
    for r1, v1 in p1.items():
        for r2, v2 in p2.items():
            r = r1 + r2
            nv = out.get(r, Fraction(0)) + v1 * v2
            if nv == 0:
                out.pop(r, None)
            else:
                out[r] = nv
    return out

def poly_mul_ym(p, k):
    res = p
    for _ in range(k):
        out = {}
        for r, v in res.items():
            out[r + 1] = out.get(r + 1, Fraction(0)) + v
            out[r - 1] = out.get(r - 1, Fraction(0)) - v
        res = poly_clean(out)
    return res

def poly_mul_yp(p):
    out = {}
    for r, v in p.items():
        out[r + 1] = out.get(r + 1, Fraction(0)) + v
        out[r - 1] = out.get(r - 1, Fraction(0)) + v
    return poly_clean(out)

class YRat:
    """Represents y^(j_flag*j) * P(y) / (y - y^-1)^d"""
    __slots__ = ('p', 'd')
    def __init__(self, p, d=0):
        self.p = poly_clean(p)
        self.d = d if self.p else 0

    def is_zero(self):
        return not self.p

    def scale(self, s):
        return YRat(poly_scale(self.p, s), self.d)

    def add(self, other, s2=Fraction(1)):
        if other.is_zero() or s2 == 0:
            return self
        if self.is_zero():
            return other.scale(s2)
        if self.d == other.d:
            return YRat(poly_add(self.p, other.p, s2), self.d)
        elif self.d < other.d:
            p1 = poly_mul_ym(self.p, other.d - self.d)
            return YRat(poly_add(p1, other.p, s2), other.d)
        else:
            p2 = poly_mul_ym(other.p, self.d - other.d)
            return YRat(poly_add(self.p, p2, s2), self.d)

    def mul(self, other):
        if self.is_zero() or other.is_zero():
            return ZERO_YRAT
        return YRat(poly_mul(self.p, other.p), self.d + other.d)

    def mul_z(self):
        if self.is_zero():
            return ZERO_YRAT
        if self.d >= 2:
            return YRat(poly_scale(self.p, Fraction(-1, 4)), self.d - 2)
        else:
            return YRat(poly_scale(poly_mul_ym(self.p, 2 - self.d), Fraction(-1, 4)), 0)

    def d_c(self, j_val):
        if self.is_zero():
            return ZERO_YRAT
        term1 = {r: (j_val + r) * v for r, v in self.p.items() if (j_val + r) != 0}
        num = poly_mul_ym(term1, 1)
        if self.d != 0:
            term2 = poly_mul_yp(self.p)
            num = poly_add(num, term2, Fraction(-self.d))
        return YRat(poly_scale(num, Fraction(2)), self.d + 2)

    def z_d_c(self, j_val):
        if self.is_zero():
            return ZERO_YRAT
        term1 = {r: (j_val + r) * v for r, v in self.p.items() if (j_val + r) != 0}
        if self.d == 0:
            num = poly_mul_ym(term1, 1)
            return YRat(poly_scale(num, Fraction(-1, 2)), 0)
        else:
            num = poly_mul_ym(term1, 1)
            term2 = poly_mul_yp(self.p)
            num = poly_add(num, term2, Fraction(-self.d))
            return YRat(poly_scale(num, Fraction(-1, 2)), self.d)

ZERO_YRAT = YRat({}, 0)
ONE_YRAT = YRat({0: Fraction(1)}, 0)
C_YRAT = YRat({1: Fraction(1, 2), -1: Fraction(1, 2)}, 0)

def poly_c_to_yrat(coeffs_by_deg):
    res = ZERO_YRAT
    cpow = ONE_YRAT
    maxd = max(coeffs_by_deg.keys())
    for d in range(maxd + 1):
        if d in coeffs_by_deg:
            res = res.add(cpow.scale(coeffs_by_deg[d]))
        if d < maxd:
            cpow = cpow.mul(C_YRAT)
    return res

b1_c = poly_c_to_yrat({4: Fraction(1), 2: Fraction(-1, 4), 0: Fraction(-1, 48)})
a1_c = poly_c_to_yrat({4: Fraction(5), 2: Fraction(-19, 4), 0: Fraction(23, 48)})
q2_val = Fraction(-35, 384)

b2_0 = poly_c_to_yrat({8: Fraction(-11, 38), 6: Fraction(-59, 152), 4: Fraction(2161, 6840),
                       2: Fraction(-3643, 36480), 0: Fraction(-18343, 437760)})
b2_2 = poly_c_to_yrat({8: Fraction(33, 2), 6: Fraction(-467, 24), 4: Fraction(4199, 720),
                       2: Fraction(-31297, 109440), 0: Fraction(-3899, 437760)})
a2_0 = poly_c_to_yrat({8: Fraction(-99, 38), 6: Fraction(113, 38), 4: Fraction(-4357, 5472),
                       2: Fraction(-277, 2280), 0: Fraction(20069, 437760)})
a2_2 = poly_c_to_yrat({8: Fraction(275, 2), 6: Fraction(-1487, 6), 4: Fraction(38869, 288),
                       2: Fraction(-77309, 3420), 0: Fraction(81019, 145920)})

def s_add(s1, s2, scale2=Fraction(1)):
    out = dict(s1)
    for key, val in s2.items():
        nv = out[key].add(val, scale2) if key in out else val.scale(scale2)
        if nv.is_zero():
            out.pop(key, None)
        else:
            out[key] = nv
    return out

def s_scale(s, c_val):
    if c_val == 0:
        return {}
    return {k: v.scale(c_val) for k, v in s.items()}

def s_mul(s1, s2, max_beta=2):
    out = {}
    for (d1, b1, m1), v1 in s1.items():
        for (d2, b2, m2), v2 in s2.items():
            d = d1 + d2
            if d > 1:
                continue
            b = b1 + b2
            if b > max_beta:
                continue
            key = (d, b, m1 + m2)
            prod = v1.mul(v2)
            nv = out[key].add(prod) if key in out else prod
            if nv.is_zero():
                out.pop(key, None)
            else:
                out[key] = nv
    return out

def s_exp(s, max_beta=2):
    res = {(0, 0, 0): ONE_YRAT}
    term = {(0, 0, 0): ONE_YRAT}
    for n in range(1, max_beta + 2):
        term = s_scale(s_mul(term, s, max_beta), Fraction(1, n))
        res = s_add(res, term)
    return res

def s_dtau_over_i(s, k_val):
    out = {}
    for (d, b, m), v in s.items():
        freq = (k_val + m) if d == 1 else Fraction(m)
        if freq != 0:
            out[(d, b, m)] = v.scale(freq)
    return out

def s_dc(s, j_val):
    out = {}
    for (d, b, m), v in s.items():
        nv = v.d_c(j_val if d == 1 else Fraction(0))
        if not nv.is_zero():
            out[(d, b, m)] = nv
    return out

def s_zdc(s, j_val):
    out = {}
    for (d, b, m), v in s.items():
        nv = v.z_d_c(j_val if d == 1 else Fraction(0))
        if not nv.is_zero():
            out[(d, b, m)] = nv
    return out

def s_mul_z(s):
    out = {}
    for key, v in s.items():
        nv = v.mul_z()
        if not nv.is_zero():
            out[key] = nv
    return out

def eval_E1_E3(a_s, b_s, q_s, W_s, j_val, k_val, max_beta=2):
    a_dot_i = s_dtau_over_i(a_s, k_val)
    b_dot_i = s_dtau_over_i(b_s, k_val)
    b_ddot = s_scale(s_dtau_over_i(b_dot_i, k_val), Fraction(-1))
    a_c = s_dc(a_s, j_val)
    b_c = s_dc(b_s, j_val)
    z_b_dot_c_i = s_zdc(b_dot_i, j_val)

    K_s = s_add({(0, 0, 0): C_YRAT}, s_zdc(b_s, j_val), Fraction(-1))
    q2_s = s_mul(q_s, q_s, max_beta)
    Ncal_s = s_mul(q2_s, s_exp(s_add(s_scale(a_s, Fraction(-2)), s_scale(b_s, Fraction(-2))), max_beta), max_beta)
    e2b_2a_s = s_exp(s_add(s_scale(b_s, Fraction(2)), s_scale(a_s, Fraction(-2))), max_beta)
    e2b_s = s_exp(s_scale(b_s, Fraction(2)), max_beta)

    NW_s = s_mul(Ncal_s, W_s, max_beta)
    bdot2_s = s_scale(s_mul(b_dot_i, b_dot_i, max_beta), Fraction(-1))
    bdot_adot_s = s_scale(s_mul(b_dot_i, a_dot_i, max_beta), Fraction(-1))

    h_s = {(0, 0, 0): ONE_YRAT}
    h_s = s_add(h_s, s_mul_z(s_mul(NW_s, bdot2_s, max_beta)))
    h_s = s_add(h_s, s_mul(e2b_2a_s, s_mul(K_s, K_s, max_beta), max_beta), Fraction(-1))
    h_s = s_add(h_s, s_scale(s_mul_z(e2b_s), Fraction(-2, 3)))

    ac_2bc_s = s_add(a_c, b_c, Fraction(2))

    E1_i = s_add(s_mul(K_s, s_add(b_dot_i, a_dot_i, Fraction(-1)), max_beta), z_b_dot_c_i, Fraction(-1))
    E1_i = s_add(E1_i, s_mul_z(s_mul(b_dot_i, ac_2bc_s, max_beta)))

    b_term = s_add(s_add(b_ddot, bdot2_s, Fraction(-1)), bdot_adot_s, Fraction(-1))
    E3 = s_scale(s_mul_z(s_mul(NW_s, b_term, max_beta)), Fraction(2))
    E3 = s_add(E3, s_scale(s_mul_z(s_mul(e2b_2a_s, s_mul(K_s, ac_2bc_s, max_beta), max_beta)), Fraction(2)))
    E3 = s_add(E3, h_s)
    E3 = s_add(E3, s_mul_z(Ncal_s))
    E3 = s_add(E3, s_scale(s_mul_z(e2b_s), Fraction(-4, 3)))

    return E1_i, E3

def apply_lin_op(a_y, b_y, j_val, freq):
    za_c = a_y.z_d_c(j_val)
    zb_c = b_y.z_d_c(j_val)
    e1 = C_YRAT.mul(b_y.add(a_y, Fraction(-1))).add(zb_c, Fraction(-1)).scale(freq)
    c2 = C_YRAT.mul(C_YRAT)
    e3 = b_y.mul_z().scale(Fraction(-40) * freq * freq - Fraction(6))
    e3 = e3.add(a_y.mul_z().scale(Fraction(-2)))
    e3 = e3.add(c2.mul(a_y.add(b_y, Fraction(-1))).scale(Fraction(2)))
    e3 = e3.add(C_YRAT.mul(za_c.add(zb_c, Fraction(3))).scale(Fraction(2)))
    return e1, e3

a_bg_s = {
    (0, 1, 1): a1_c.scale(Fraction(1, 2)),
    (0, 1, -1): a1_c.scale(Fraction(1, 2)),
    (0, 2, 0): a2_0,
    (0, 2, 2): a2_2.scale(Fraction(1, 2)),
    (0, 2, -2): a2_2.scale(Fraction(1, 2)),
}
b_bg_s = {
    (0, 1, 1): b1_c.scale(Fraction(1, 2)),
    (0, 1, -1): b1_c.scale(Fraction(1, 2)),
    (0, 2, 0): b2_0,
    (0, 2, 2): b2_2.scale(Fraction(1, 2)),
    (0, 2, -2): b2_2.scale(Fraction(1, 2)),
}
q_bg_s = {
    (0, 0, 0): ONE_YRAT,
    (0, 2, 0): YRat({0: q2_val}, 0),
}
W_bg_s = {
    (0, 0, 0): YRat({0: Fraction(20)}, 0),
}

def compute_a0_b0(j_val):
    psi = YRat({0: Fraction(1)}, 1)
    ydy_psi_num = poly_add(poly_mul_ym({0: j_val}, 1), poly_mul_yp({0: Fraction(1)}), Fraction(-1))
    cot_psix = YRat(poly_scale(poly_mul_yp(ydy_psi_num), Fraction(-1)), 3)
    b0 = psi.add(cot_psix)
    a0 = psi.scale(Fraction(2) - j_val * j_val).add(cot_psix, Fraction(-2))
    return a0, b0

def build_and_solve(cols_e1_e3, rhs_e1, rhs_e3):
    d1 = max([c[0].d for c in cols_e1_e3] + [rhs_e1.d])
    d3 = max([c[1].d for c in cols_e1_e3] + [rhs_e3.d])

    def to_poly(yr, d_target):
        if yr.is_zero():
            return {}
        return poly_mul_ym(yr.p, d_target - yr.d)

    c1_polys = [to_poly(c[0], d1) for c in cols_e1_e3]
    r1_poly = to_poly(rhs_e1, d1)
    c3_polys = [to_poly(c[1], d3) for c in cols_e1_e3]
    r3_poly = to_poly(rhs_e3, d3)

    powers1 = sorted(set().union(*[p.keys() for p in c1_polys], r1_poly.keys()))
    powers3 = sorted(set().union(*[p.keys() for p in c3_polys], r3_poly.keys()))

    n_cols = len(cols_e1_e3)
    rows_A = []
    rows_b = []
    for pw in powers1:
        rows_A.append([QQ(p.get(pw, Fraction(0)).numerator, p.get(pw, Fraction(0)).denominator) for p in c1_polys])
        rv = -r1_poly.get(pw, Fraction(0))
        rows_b.append([QQ(rv.numerator, rv.denominator)])
    for pw in powers3:
        rows_A.append([QQ(p.get(pw, Fraction(0)).numerator, p.get(pw, Fraction(0)).denominator) for p in c3_polys])
        rv = -r3_poly.get(pw, Fraction(0))
        rows_b.append([QQ(rv.numerator, rv.denominator)])

    M_aug = DomainMatrix([rA + rb for rA, rb in zip(rows_A, rows_b)], (len(rows_A), n_cols + 1), QQ)
    rref_aug, pivots_aug = M_aug.rref()
    consistent = (n_cols not in pivots_aug)
    rank_aug = len(pivots_aug)
    rank_A = rank_aug - (0 if consistent else 1)
    return consistent, rank_A, rank_aug, rref_aug, pivots_aug, len(rows_A)

def R_formula(K):
    D = (Fraction(27360) * K * (20*K + 1) * (4*K - 1)
         * (400*K*K - 1160*K + 361) * (6400*K*K - 4640*K + 121))
    P = (Fraction(6315008000000) * K**7
         - Fraction(16858112000000) * K**6
         + Fraction(31586266880000) * K**5
         - Fraction(21952220600000) * K**4
         + Fraction(1649933737200) * K**3
         + Fraction(533612622700) * K**2
         - Fraction(40506556863) * K
         + Fraction(5083507418))
    return -P / D

def check_point(j_val, k_val):
    assert j_val*j_val - 20*k_val*k_val == 5, f"Not on conic: ({j_val}, {k_val})"
    a0, b0 = compute_a0_b0(j_val)

    e1_0, e3_0 = apply_lin_op(a0, b0, j_val, k_val)
    assert e1_0.is_zero() and e3_0.is_zero(), "Failed beta^0 check!"

    a_s1 = dict(a_bg_s)
    b_s1 = dict(b_bg_s)
    a_s1[(1, 0, 0)] = a0
    b_s1[(1, 0, 0)] = b0
    E1_s1, E3_s1 = eval_E1_E3(a_s1, b_s1, q_bg_s, W_bg_s, j_val, k_val, max_beta=1)

    r_list_1 = list(range(-6, 7, 2))
    sol_1 = {}
    ranks_1 = {}
    compat_1 = {}
    for m_shift in [1, -1]:
        freq = k_val + m_shift
        cols = []
        for r in r_list_1:
            cols.append(apply_lin_op(YRat({r: Fraction(1)}, 3), ZERO_YRAT, j_val, freq))
        for r in r_list_1:
            cols.append(apply_lin_op(ZERO_YRAT, YRat({r: Fraction(1)}, 3), j_val, freq))
        rhs1 = E1_s1.get((1, 1, m_shift), ZERO_YRAT)
        rhs3 = E3_s1.get((1, 1, m_shift), ZERO_YRAT)
        cons, rA, rAug, rref_aug, pivs, nrows = build_and_solve(cols, rhs1, rhs3)
        compat_1[m_shift] = cons
        ranks_1[m_shift] = rA
        assert cons and rA == 14, f"Step 1 failed at ({j_val},{k_val}) m={m_shift}: cons={cons}, rA={rA}"
        a_dict, b_dict = {}, {}
        for idx, r in enumerate(r_list_1):
            val_a = rref_aug[idx, 14].element
            a_dict[r] = Fraction(int(val_a.numerator), int(val_a.denominator))
            val_b = rref_aug[idx + 7, 14].element
            b_dict[r] = Fraction(int(val_b.numerator), int(val_b.denominator))
        sol_1[m_shift] = (YRat(a_dict, 3), YRat(b_dict, 3))

    a_s2 = dict(a_s1)
    b_s2 = dict(b_s1)
    for m_shift in [1, -1]:
        a_s2[(1, 1, m_shift)] = sol_1[m_shift][0]
        b_s2[(1, 1, m_shift)] = sol_1[m_shift][1]
    E1_s2, E3_s2 = eval_E1_E3(a_s2, b_s2, q_bg_s, W_bg_s, j_val, k_val, max_beta=2)

    r_list_2 = list(range(-10, 11, 2))
    cols2 = []
    for r in r_list_2:
        cols2.append(apply_lin_op(YRat({r: Fraction(1)}, 3), ZERO_YRAT, j_val, k_val))
    for r in r_list_2:
        cols2.append(apply_lin_op(ZERO_YRAT, YRat({r: Fraction(1)}, 3), j_val, k_val))
    xi_col_e1 = ZERO_YRAT
    xi_col_e3 = b0.mul_z().scale(Fraction(-2) * k_val * k_val)
    cols2.append((xi_col_e1, xi_col_e3))

    rhs1_2 = E1_s2.get((1, 2, 0), ZERO_YRAT)
    rhs3_2 = E3_s2.get((1, 2, 0), ZERO_YRAT)
    cons2, rA2, rAug2, rref_aug2, pivs2, nrows2 = build_and_solve(cols2, rhs1_2, rhs3_2)

    xi_val = None
    if cons2 and 22 in pivs2:
        row_xi = list(pivs2).index(22)
        free_ok = all(rref_aug2[row_xi, c_idx].element == 0 for c_idx in range(23) if c_idx != 22)
        if free_ok:
            e = rref_aug2[row_xi, 23].element
            xi_val = Fraction(int(e.numerator), int(e.denominator))

    R_val = R_formula(k_val * k_val)
    return {
        'j': j_val, 'k': k_val,
        'compat_1p': compat_1[1], 'rank_1p': ranks_1[1],
        'compat_1m': compat_1[-1], 'rank_1m': ranks_1[-1],
        'compat_2': cons2, 'rank_2': rA2,
        'xi': xi_val, 'R': R_val, 'match': (xi_val == R_val),
    }

# Choose 22 distinct rational slopes t giving distinct K=k^2 values (excluding K=19^2 and K=341^2)
candidate_ts = [
    Fraction(1, 2), Fraction(1, 3), Fraction(2, 3), Fraction(3, 4),
    Fraction(1, 5), Fraction(2, 5), Fraction(3, 5), Fraction(4, 5),
    Fraction(1, 6), Fraction(5, 6), Fraction(1, 7), Fraction(2, 7),
    Fraction(3, 7), Fraction(4, 7), Fraction(5, 7), Fraction(6, 7),
    Fraction(1, 8), Fraction(3, 8), Fraction(5, 8), Fraction(7, 8),
    Fraction(1, 9), Fraction(4, 9), Fraction(5, 9),
    Fraction(-1, 2), Fraction(-1, 3), Fraction(-2, 3), Fraction(-1, 4),
    Fraction(3, 2), Fraction(5, 2),
]

points = []
seen_k2 = {Fraction(19*19), Fraction(341*341)}
for t_val in candidate_ts:
    if len(points) >= 22:
        break
    den = 20 * t_val * t_val - 1
    if den == 0:
        continue
    j_v = 5 * (20 * t_val * t_val - 8 * t_val + 1) / den
    k_v = (-20 * t_val * t_val + 10 * t_val - 1) / den
    if k_v in (0, 1, -1, Fraction(1, 2), Fraction(-1, 2)):
        continue
    if (k_v * k_v) in seen_k2:
        continue
    seen_k2.add(k_v * k_v)
    points.append((f"t={t_val}", j_v, k_v))

points.append(("specified", Fraction(85), Fraction(19)))
points.append(("specified", Fraction(1525), Fraction(341)))

print(f"=== ITEM D ({len(points)} points: {len(points)-2} chosen rational + 2 specified) ===")
t0 = time.time()
all_ok = True
for idx, (label, j_v, k_v) in enumerate(points, 1):
    res = check_point(j_v, k_v)
    ok = (res['compat_1p'] and res['compat_1m'] and res['compat_2']
          and res['rank_1p'] == 14 and res['rank_1m'] == 14 and res['rank_2'] == 22
          and res['match'])
    if not ok:
        all_ok = False
    print(f"[{idx:02d}] ({label:>9s}) j={str(j_v):>8s}, k={str(k_v):>7s} | "
          f"d*b(+1): compat={res['compat_1p']}, rank={res['rank_1p']} | "
          f"d*b(-1): compat={res['compat_1m']}, rank={res['rank_1m']} | "
          f"d*b^2(0): compat={res['compat_2']}, rank={res['rank_2']} | "
          f"xi==R(k^2): {res['match']}")
    if label == "specified" or not res['match']:
        print(f"     xi = {res['xi']}")
        print(f"     R  = {res['R']}")

print(f"\nAll {len(points)} points passed (compatible, ranks 14/14/22, xi==R(k^2))? {all_ok}")
print(f"Elapsed: {time.time() - t0:.2f}s")
