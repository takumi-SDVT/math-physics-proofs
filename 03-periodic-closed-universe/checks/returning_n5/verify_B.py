# Written by Gemini (Google), 27 December 2026; only this line was added.
import sympy as sp
from sympy import symbols, diff, expand, Rational, Poly

print("=== ITEM B ===")
c, beta, T = symbols('c beta T')
I = sp.I
z = 1 - c**2

def cos_n(n):
    return (T**n + T**(-n)) / 2

def d_tau(expr):
    return expand(I * T * diff(expr, T))

b1 = expand((c**4 - Rational(1, 4)*c**2 - Rational(1, 48)) * cos_n(1))
a1 = expand((5*c**4 - Rational(19, 4)*c**2 + Rational(23, 48)) * cos_n(1))
q2 = Rational(-35, 384)
W2_given = Rational(110063, 229824)

b2 = expand(Rational(-11, 38)*c**8 - Rational(59, 152)*c**6 + Rational(2161, 6840)*c**4
            - Rational(3643, 36480)*c**2 - Rational(18343, 437760)
            + (Rational(33, 2)*c**8 - Rational(467, 24)*c**6 + Rational(4199, 720)*c**4
               - Rational(31297, 109440)*c**2 - Rational(3899, 437760)) * cos_n(2))
a2 = expand(Rational(-99, 38)*c**8 + Rational(113, 38)*c**6 - Rational(4357, 5472)*c**4
            - Rational(277, 2280)*c**2 + Rational(20069, 437760)
            + (Rational(275, 2)*c**8 - Rational(1487, 6)*c**6 + Rational(38869, 288)*c**4
               - Rational(77309, 3420)*c**2 + Rational(81019, 145920)) * cos_n(2))

print("beta normalization check: -4 * coeff(c^2 cos(tau) in b1) =",
      -4 * Poly(c**4 - Rational(1, 4)*c**2 - Rational(1, 48), c).nth(2))

def mul_series(c1, c2, n):
    out = [sp.S(0)] * (n + 1)
    for i in range(n + 1):
        if c1[i] == 0:
            continue
        for j in range(n + 1 - i):
            if c2[j] == 0:
                continue
            out[i + j] = expand(out[i + j] + c1[i] * c2[j])
    return out

def exp_series(cs, n):
    assert cs[0] == 0
    res = [sp.S(0)] * (n + 1)
    res[0] = sp.S(1)
    term = [sp.S(0)] * (n + 1)
    term[0] = sp.S(1)
    for k in range(1, n + 1):
        term = [expand(x / k) for x in mul_series(term, cs, n)]
        for j in range(n + 1):
            res[j] = expand(res[j] + term[j])
    return res

def add_series(c1, c2, scale2=1):
    return [expand(c1[i] + scale2 * c2[i]) for i in range(len(c1))]

def scale_series(cs, factor):
    return [expand(factor * x) for x in cs]

def diff_series(cs, var):
    return [expand(diff(x, var)) for x in cs]

def dtau_series(cs):
    return [d_tau(x) for x in cs]

N_ord = 3
W2_sym = symbols('W2_sym')
a_s = [sp.S(0), a1, a2, sp.S(0)]
b_s = [sp.S(0), b1, b2, sp.S(0)]
W_s = [sp.S(20), sp.S(0), W2_sym, sp.S(0)]
q_s = [sp.S(1), sp.S(0), q2, sp.S(0)]
q2_s = mul_series(q_s, q_s, N_ord)

a_dot_s = dtau_series(a_s)
b_dot_s = dtau_series(b_s)
b_ddot_s = dtau_series(b_dot_s)
a_c_s = diff_series(a_s, c)
b_c_s = diff_series(b_s, c)
b_dot_c_s = diff_series(b_dot_s, c)

K_s = add_series([c, sp.S(0), sp.S(0), sp.S(0)], scale_series(b_c_s, -z))
Ncal_s = mul_series(q2_s, exp_series(add_series(scale_series(a_s, -2), scale_series(b_s, -2)), N_ord), N_ord)
e2b_2a_s = exp_series(add_series(scale_series(b_s, 2), scale_series(a_s, -2)), N_ord)
e2b_s = exp_series(scale_series(b_s, 2), N_ord)

NW_s = mul_series(Ncal_s, W_s, N_ord)
bdot2_s = mul_series(b_dot_s, b_dot_s, N_ord)
h_s = [sp.S(1), sp.S(0), sp.S(0), sp.S(0)]
h_s = add_series(h_s, scale_series(mul_series(NW_s, bdot2_s, N_ord), z))
h_s = add_series(h_s, mul_series(e2b_2a_s, mul_series(K_s, K_s, N_ord), N_ord), -1)
h_s = add_series(h_s, scale_series(e2b_s, -Rational(2, 3) * z))

ac_2bc_s = add_series(a_c_s, scale_series(b_c_s, 2))
E1_s = add_series(mul_series(K_s, add_series(b_dot_s, a_dot_s, -1), N_ord), scale_series(b_dot_c_s, -z))
E1_s = add_series(E1_s, scale_series(mul_series(b_dot_s, ac_2bc_s, N_ord), z))

b_term_s = add_series(add_series(b_ddot_s, bdot2_s, -1), mul_series(b_dot_s, a_dot_s, N_ord), -1)
E3_s = scale_series(mul_series(NW_s, b_term_s, N_ord), 2*z)
E3_s = add_series(E3_s, scale_series(mul_series(e2b_2a_s, mul_series(K_s, ac_2bc_s, N_ord), N_ord), 2*z))
E3_s = add_series(E3_s, h_s)
E3_s = add_series(E3_s, scale_series(Ncal_s, z))
E3_s = add_series(E3_s, scale_series(e2b_s, -Rational(4, 3) * z))

E2_s = add_series(mul_series(K_s, h_s, N_ord), scale_series(diff_series(h_s, c), -z))
E2_s = add_series(E2_s, scale_series(mul_series(Ncal_s, K_s, N_ord), -z))

for k in range(3):
    print(f"Order beta^{k}: E1={E1_s[k]}, E3={E3_s[k]}, E2={E2_s[k]}")

# Order beta^3: cos(tau) harmonic (T^1)
E1_3_T1 = expand(E1_s[3]).coeff(T, 1)
E3_3_T1 = expand(E3_s[3]).coeff(T, 1)

deg_max = 12
b_coeffs = sp.symbols(f'bc0:{deg_max//2 + 1}')
a_coeffs = sp.symbols(f'ac0:{deg_max//2 + 1}')
B_poly = sum(b_coeffs[k] * c**(2*k) for k in range(deg_max//2 + 1))
A_poly = sum(a_coeffs[k] * c**(2*k) for k in range(deg_max//2 + 1))

L1 = I * (c * (B_poly - A_poly) - z * diff(B_poly, c))
L3 = (-40*z*B_poly + 2*z*c*(diff(A_poly, c) + 2*diff(B_poly, c))
      + 2*c**2*(A_poly - B_poly) + 2*c*z*diff(B_poly, c) - Rational(4, 3)*z*B_poly
      + z*(-2*A_poly - 2*B_poly) - Rational(8, 3)*z*B_poly)

eq1_poly = Poly(expand((L1 + E1_3_T1) / I), c)
eq3_poly = Poly(expand(L3 + E3_3_T1), c)

eqs = list(eq1_poly.coeffs()) + list(eq3_poly.coeffs())
unknowns = list(b_coeffs) + list(a_coeffs) + [W2_sym]
sol = list(sp.linsolve(eqs, unknowns))
print("beta^3 cos(tau) polynomial system: #solution families =", len(sol))
W2_computed = sol[0][-1]
print("W2 computed:", W2_computed)
print("W2 given:   ", W2_given)
print("W2 matches?", W2_computed == W2_given)

# Also check cos(3*tau) harmonic (T^3) at beta^3 is solvable as polynomials in c
E1_3_T3 = expand(E1_s[3]).coeff(T, 3)
E3_3_T3 = expand(E3_s[3]).coeff(T, 3)
L1_3 = 3 * I * (c * (B_poly - A_poly) - z * diff(B_poly, c))
L3_3 = (-40*9*z*B_poly + 2*z*c*(diff(A_poly, c) + 2*diff(B_poly, c))
        + 2*c**2*(A_poly - B_poly) + 2*c*z*diff(B_poly, c) - Rational(4, 3)*z*B_poly
        + z*(-2*A_poly - 2*B_poly) - Rational(8, 3)*z*B_poly)
eqs_3 = list(Poly(expand((L1_3 + E1_3_T3) / I), c).coeffs()) + list(Poly(expand(L3_3 + E3_3_T3), c).coeffs())
sol_3 = list(sp.linsolve(eqs_3, list(b_coeffs) + list(a_coeffs)))
print("beta^3 cos(3*tau) polynomial system: #solution families =", len(sol_3))
