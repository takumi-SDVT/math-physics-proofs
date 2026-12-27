# Written by Gemini (Google), 27 December 2026; only this line was added.
import sympy as sp
from sympy import symbols, Function, exp, sin, cos, cot, diff, simplify, cancel, expand, Rational

print("=== ITEM C ===")
x, m, W, nu = symbols('x m W nu')
psi_fn = Function('psi')(x)
b_lin_x = psi_fn + cot(x) * diff(psi_fn, x)
a_lin_x = (2 - nu**2) * psi_fn - 2 * cot(x) * diff(psi_fn, x)

# Linearized equations around a=b=0, q=1 with time factor e^{i m tau} and omega^2 = W
# E1 / (i*m) = cos(x)*(b - a) + sin(x)*b_x
E1_C = cos(x)*(b_lin_x - a_lin_x) + sin(x)*diff(b_lin_x, x)
# h_lin = 2*cos(x)^2*(a - b) - 2*cos(x)*sin(x)*b_x - (4/3)*sin(x)^2*b
h_lin_C = 2*cos(x)**2*(a_lin_x - b_lin_x) - 2*cos(x)*sin(x)*diff(b_lin_x, x) - Rational(4, 3)*sin(x)**2*b_lin_x
# E3_lin
E3_C = (-2*sin(x)**2*W*m**2*b_lin_x - 2*sin(x)*cos(x)*(diff(a_lin_x, x) + 2*diff(b_lin_x, x))
        + h_lin_C - 2*sin(x)**2*(a_lin_x + b_lin_x) - Rational(8, 3)*sin(x)**2*b_lin_x)
# E2_lin
K1_C = sin(x)*diff(b_lin_x, x)
E2_C = cos(x)*h_lin_C + K1_C*Rational(1, 3)*sin(x)**2 + sin(x)*diff(h_lin_C, x) - sin(x)**2*(-2*(a_lin_x + b_lin_x)*cos(x) + K1_C)

for s_sign in [1, -1]:
    psi_expr = exp(s_sign * sp.I * nu * x) / sin(x)
    # Substitute and cancel out exp(s_sign*I*nu*x)
    e1_val = simplify(expand(E1_C.subs(psi_fn, psi_expr).doit().subs(W*m**2, nu**2 - 5) / exp(s_sign * sp.I * nu * x)))
    e3_val = simplify(expand(E3_C.subs(psi_fn, psi_expr).doit().subs(W*m**2, nu**2 - 5) / exp(s_sign * sp.I * nu * x)))
    e2_val = simplify(expand(E2_C.subs(psi_fn, psi_expr).doit().subs(W*m**2, nu**2 - 5) / exp(s_sign * sp.I * nu * x)))
    print(f"sign={s_sign:+d}: E1_lin/(i*m*e^(+-i*nu*x))={e1_val}, E3_lin/e^(+-i*nu*x)={e3_val}, E2_lin/e^(+-i*nu*x)={e2_val}")

print("\n=== ITEM E ===")
K_sym, u_sym = symbols('K u')
W2_given = Rational(110063, 229824)
D_K = 27360 * K_sym * (20*K_sym + 1) * (4*K_sym - 1) * (400*K_sym**2 - 1160*K_sym + 361) * (6400*K_sym**2 - 4640*K_sym + 121)
P_K = (6315008000000*K_sym**7 - 16858112000000*K_sym**6 + 31586266880000*K_sym**5
       - 21952220600000*K_sym**4 + 1649933737200*K_sym**3 + 533612622700*K_sym**2
       - 40506556863*K_sym + 5083507418)

D_u = sp.Poly(expand(D_K.subs(K_sym, 361 + u_sym)), u_sym)
num_diff_u = sp.Poly(expand((-P_K - W2_given * D_K).subs(K_sym, 361 + u_sym)), u_sym)

print("D(361+u) coefficients (u^7 down to u^0):")
for deg in range(D_u.degree(), -1, -1):
    print(f"  u^{deg}: {D_u.nth(deg)}")
print("All D(361+u) coeffs > 0?", all(D_u.nth(deg) > 0 for deg in range(D_u.degree() + 1)))

print("-P(361+u) - W2*D(361+u) coefficients (u^7 down to u^0):")
for deg in range(num_diff_u.degree(), -1, -1):
    print(f"  u^{deg}: {num_diff_u.nth(deg)}")
print("All (-P - W2*D)(361+u) coeffs < 0?", all(num_diff_u.nth(deg) < 0 for deg in range(num_diff_u.degree() + 1)))

print("\n=== ITEM F ===")
tau = symbols('tau')
B_x = cos(x)**4 - cos(x)**2 / 4 - Rational(1, 48)
B_x_target = Rational(11, 48) + Rational(3, 8)*cos(2*x) + Rational(1, 8)*cos(4*x)
print("B(x) - (11/48 + 3/8 cos(2x) + 1/8 cos(4x)) =", simplify(B_x - B_x_target))

# Exact averages using y = e^{ix} and T = e^{i tau}
y, T = symbols('y T')
c_y = (y + 1/y) / 2
cos_t = (T + 1/T) / 2
cos_2t = (T**2 + 1/T**2) / 2
b1_yT = (c_y**4 - Rational(1, 4)*c_y**2 - Rational(1, 48)) * cos_t
b2_yT = (Rational(-11, 38)*c_y**8 - Rational(59, 152)*c_y**6 + Rational(2161, 6840)*c_y**4
         - Rational(3643, 36480)*c_y**2 - Rational(18343, 437760)
         + (Rational(33, 2)*c_y**8 - Rational(467, 24)*c_y**6 + Rational(4199, 720)*c_y**4
            - Rational(31297, 109440)*c_y**2 - Rational(3899, 437760)) * cos_2t)
q2 = Rational(-35, 384)

def const_term_yT(expr):
    e = expand(expr)
    return e.coeff(T, 0).coeff(y, 0)

avg_b2 = const_term_yT(b2_yT)
avg_b1_sq = const_term_yT(b1_yT**2)
avg_comb = q2 - 2*avg_b2 + 2*avg_b1_sq

print("<b_2> =", avg_b2, "given: -76087/437760, match?", avg_b2 == Rational(-76087, 437760))
print("<b_1^2> =", avg_b1_sq, "given: 301/4608, match?", avg_b1_sq == Rational(301, 4608))
print("<q_2 - 2b_2 + 2b_1^2> =", avg_comb, "given: 7061/18240, match?", avg_comb == Rational(7061, 18240))

B0, B2, B4 = Rational(11, 48), Rational(3, 8), Rational(1, 8)
s20 = sp.sqrt(20)
terms = [
    (0, 1, -2*B0),
    (2, 1, -B2),
    (2, -1, -B2),
    (4, 1, -B4),
    (4, -1, -B4),
]
u1 = sum(C / (n + s20*m_k) * sin(n*x + m_k*tau) for n, m_k, C in terms)
h1 = -2 * B_x_target * cos(tau)
pde_check = simplify(diff(u1, x) + s20 * diff(u1, tau) - h1)
print("PDE check (d_x + sqrt(20) d_tau) u_1 - h_1 =", pde_check)
avg_u1_dh1 = simplify(sum(Rational(1, 2) * C**2 * (-s20 * m_k) / (n + s20 * m_k) for n, m_k, C in terms))
print("<u_1 sqrt(20) d_tau h_1> =", avg_u1_dh1, "given: -827/2304, match?", avg_u1_dh1 == Rational(-827, 2304))

total_F = simplify(avg_comb + avg_u1_dh1)
print("Sum =", total_F, "given: 6167/218880, match?", total_F == Rational(6167, 218880))

final_F = simplify(W2_given / 40 + total_F)
print("W_2/40 + sum =", final_F, "given: 369077/9192960, match?", final_F == Rational(369077, 9192960))
