# Written by Gemini (Google), 27 December 2026; only this line was added.
import sympy as sp
from sympy import symbols, Function, exp, sin, cos, diff, expand, factor, cancel, Rational, Matrix, Poly

print("=== ITEM A ===")
t, x, theta, phi_ang = symbols('t x theta phi_ang', real=True)
omega, q = symbols('omega q', positive=True)
a_fn = Function('a')(t, x)
b_fn = Function('b')(t, x)

A_m = exp(a_fn)
R_m = sin(x) * exp(b_fn)
N_m = A_m * R_m**2 / (q * sin(x)**2)

coords = [t, x, theta, phi_ang]
g = Matrix([
    [-N_m**2, 0, 0, 0],
    [0, A_m**2, 0, 0],
    [0, 0, R_m**2, 0],
    [0, 0, 0, R_m**2 * sin(theta)**2]
])
g_inv = Matrix([
    [-1/N_m**2, 0, 0, 0],
    [0, 1/A_m**2, 0, 0],
    [0, 0, 1/R_m**2, 0],
    [0, 0, 0, 1/(R_m**2 * sin(theta)**2)]
])

# Christoffel symbols Gamma^k_{ij}
Gamma = [[[sp.S(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
for k in range(4):
    for i in range(4):
        for j in range(i, 4):
            val = sp.S(0)
            for l in range(4):
                if g_inv[k, l] != 0:
                    val += Rational(1, 2) * g_inv[k, l] * (
                        diff(g[l, i], coords[j]) + diff(g[l, j], coords[i]) - diff(g[i, j], coords[l])
                    )
            val = cancel(expand(val))
            Gamma[k][i][j] = val
            Gamma[k][j][i] = val

# Ricci tensor R_{ij}
Ric = Matrix.zeros(4, 4)
for i, j in [(0, 0), (0, 1), (1, 1), (2, 2), (3, 3)]:
    val = sp.S(0)
    for k in range(4):
        val += diff(Gamma[k][i][j], coords[k]) - diff(Gamma[k][i][k], coords[j])
        for l in range(4):
            val += Gamma[k][k][l] * Gamma[l][i][j] - Gamma[k][j][l] * Gamma[l][i][k]
    val = cancel(expand(val))
    Ric[i, j] = val
    Ric[j, i] = val

R_scalar = cancel(expand(sum(g_inv[i, i] * Ric[i, i] for i in range(4))))
G_tx = Ric[0, 1]
G_xx = cancel(expand(Ric[1, 1] - Rational(1, 2) * R_scalar * g[1, 1]))

# Scalar field phi = t => d_a phi = (1, 0, 0, 0)
# T_{ab} = d_a phi d_b phi - (1/2) g_{ab} g^{tt}
grad_phi_sq = g_inv[0, 0]
T_tx = sp.S(0)
T_xx = -Rational(1, 2) * g[1, 1] * grad_phi_sq

# S_{ab} = G_{ab} + 2 g_{ab} - 2 T_{ab}
S_tx = cancel(expand(G_tx + 2 * g[0, 1] - 2 * T_tx))
S_xx = cancel(expand(G_xx + 2 * g[1, 1] - 2 * T_xx))

# Also verify Box(phi) = 0
sqrt_neg_g = N_m * A_m * R_m**2 * sin(theta)
box_phi = cancel(diff(sqrt_neg_g * g_inv[0, 0], t) / sqrt_neg_g)

# E1 and E3 in (t, x) coordinates:
# tau = omega*t => d_tau = (1/omega) d_t
# c = cos(x) => d_c = (-1/sin(x)) d_x, z = sin(x)^2
def d_tau(expr):
    return diff(expr, t) / omega

def d_c(expr):
    return -diff(expr, x) / sin(x)

c_expr = cos(x)
z_expr = sin(x)**2
a_dot = d_tau(a_fn)
b_dot = d_tau(b_fn)
b_ddot = d_tau(b_dot)
a_c = d_c(a_fn)
b_c = d_c(b_fn)
b_dot_c = d_c(b_dot)

K_expr = c_expr - z_expr * b_c
Ncal_expr = q**2 * exp(-2*a_fn - 2*b_fn)
h_expr = 1 + z_expr * Ncal_expr * omega**2 * b_dot**2 - exp(2*b_fn - 2*a_fn) * K_expr**2 - Rational(2, 3) * z_expr * exp(2*b_fn)

E1_expr = K_expr * (b_dot - a_dot) - z_expr * b_dot_c + z_expr * b_dot * (a_c + 2*b_c)
E3_expr = (2 * z_expr * Ncal_expr * omega**2 * (b_ddot - b_dot**2 - b_dot*a_dot)
           + 2 * z_expr * exp(2*b_fn - 2*a_fn) * K_expr * (a_c + 2*b_c)
           + h_expr + z_expr * Ncal_expr - Rational(4, 3) * z_expr * exp(2*b_fn))

# Algebraic normalization modulo cos(x)^2 + sin(x)^2 = 1
sx, cx, ea, eb = symbols('sx cx ea eb')
at, ax, bt, bx, btt, btx, bxx, axx = symbols('at ax bt bx btt btx bxx axx')
subs_map = {
    diff(b_fn, t, 2): btt,
    diff(b_fn, t, x): btx,
    diff(b_fn, x, 2): bxx,
    diff(a_fn, x, 2): axx,
    diff(a_fn, t): at,
    diff(a_fn, x): ax,
    diff(b_fn, t): bt,
    diff(b_fn, x): bx,
    sin(x): sx,
    cos(x): cx,
}

def to_alg(expr):
    e = expand(expr).subs(subs_map)
    e = e.replace(exp, lambda arg: ea**(expand(arg).coeff(a_fn)) * eb**(expand(arg).coeff(b_fn)))
    num, den = sp.fraction(cancel(e))
    num = Poly(expand(num), cx).rem(Poly(cx**2 - (1 - sx**2), cx)).as_expr()
    den = Poly(expand(den), cx).rem(Poly(cx**2 - (1 - sx**2), cx)).as_expr()
    return cancel(num / den)

S_tx_a = to_alg(S_tx)
E1_a = to_alg(E1_expr)
ratio_tx = factor(cancel(S_tx_a / E1_a))
diff_tx = cancel(S_tx_a - ratio_tx * E1_a)

S_xx_a = to_alg(S_xx)
E3_a = to_alg(E3_expr)
ratio_xx = factor(cancel(S_xx_a / E3_a))
diff_xx = cancel(S_xx_a - ratio_xx * E3_a)

print("Box(phi) =", box_phi)
print("S_tx / E1 =", ratio_tx, " (sx=sin(x), ea=e^a, eb=e^b)")
print("S_tx - ratio_tx * E1 =", diff_tx)
print("S_xx / E3 =", ratio_xx)
print("S_xx - ratio_xx * E3 =", diff_xx)
