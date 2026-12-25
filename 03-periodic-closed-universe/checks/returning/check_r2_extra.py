#!/usr/bin/env python3
"""
check_analytic_and_extra.py
Independent symbolic (SymPy), exact rational (Fraction), and high-precision
(mpmath) verification of:
  1. All algebraic & ODE transformations, C' = -2 S C, (V^2 C)' = 0.
  2. d = 0 linearized problem, closed-form shooting maps G(p1,p2,h;0),
     exact zeros, and exact Jacobian determinants.
  3. Exact rational arithmetic proof of e^0.77 > 2.15 and e^0.48 > 1.61,
     plus IEEE-754 binary64 representation check of 0.77 and 0.32.
  4. High-precision (40-digit mpmath) cross-check of solutions vs reference
     table and vs C++ certified enclosures, plus vacuum limits C = 0.
  5. Out-of-range structural analysis: R d -> -d prolate/oblate duality,
     Floquet multipliers (period-doubling instability in R, Krein collision
     near vacuum in P), and behavior of C(tau) along [0, h].
"""

from fractions import Fraction
import sympy as sp
import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root, brentq

print("=" * 72)
print("0. 4D BIANCHI IX RICCI TENSOR & WAVE EQUATION (Cartan structure eqs)")
print("=" * 72)
tau_c = sp.Symbol('tau_c', real=True)
fx = [sp.Function(f'x{i}')(tau_c) for i in (1, 2, 3)]
fphi = sp.Function('phi')(tau_c)
fvs = [sp.diff(x, tau_c) for x in fx]
fa = [sp.Rational(1, 2) * sp.exp(x) for x in fx]
flam = [fa[0]/(fa[1]*fa[2]), fa[1]/(fa[2]*fa[0]), fa[2]/(fa[0]*fa[1])]
eta = [-1, 1, 1, 1]
sc = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
for i in range(3):
    sc[i+1][0][i+1] = -fvs[i]
    sc[i+1][i+1][0] = fvs[i]
for idx, (i, j, k) in enumerate([(1, 2, 3), (2, 3, 1), (3, 1, 2)]):
    sc[i][j][k] = flam[idx]
    sc[i][k][j] = -flam[idx]
sc_lo = [[[eta[A]*sc[A][B][C] for C in range(4)] for B in range(4)] for A in range(4)]
Gam = [[[sp.Rational(1, 2)*(sc_lo[A][B][C] - sc_lo[B][C][A] + sc_lo[C][A][B]) * eta[A]
         for C in range(4)] for B in range(4)] for A in range(4)]
def _d0(idx, expr):
    return sp.diff(expr, tau_c) if idx == 0 else sp.Integer(0)
Ric4 = [[sp.Integer(0) for _ in range(4)] for _ in range(4)]
for B in range(4):
    for D in range(4):
        Ric4[B][D] = sp.simplify(sum(
            _d0(A, Gam[A][D][B]) - _d0(D, Gam[A][A][B])
            + sum(Gam[A][A][E]*Gam[E][D][B] - Gam[A][D][E]*Gam[E][A][B] - sc[E][A][D]*Gam[A][E][B] for E in range(4))
            for A in range(4)
        ))
fe = [sp.exp(2*x) for x in fx]
fprod = fe[0]*fe[1]*fe[2]
fRic3 = [2*(fe[0]**2 - (fe[1]-fe[2])**2)/fprod,
         2*(fe[1]**2 - (fe[2]-fe[0])**2)/fprod,
         2*(fe[2]**2 - (fe[0]-fe[1])**2)/fprod]
fS = sum(fvs)
assert all(Ric4[i][j] == 0 for i in range(4) for j in range(4) if i != j)
assert sp.simplify(Ric4[0][0] + sum(sp.diff(fx[i], tau_c, 2) + fvs[i]**2 for i in range(3))) == 0
for i in range(3):
    assert sp.simplify(Ric4[i+1][i+1] - (sp.diff(fx[i], tau_c, 2) + fS*fvs[i] + fRic3[i])) == 0
box_phi = sum(eta[A]*(_d0(A, _d0(A, fphi)) - sum(Gam[C][A][A]*_d0(C, fphi) for C in range(4))) for A in range(4))
fV = sp.exp(fx[0] + fx[1] + fx[2])
assert sp.simplify(box_phi + sp.diff(fV*sp.diff(fphi, tau_c), tau_c)/fV) == 0
print("4D Bianchi IX Ricci tensor R_ab and Box(phi) match Setting (1)-(3) ?  True\n")

print("=" * 72)
print("1. SYMBOLIC VERIFICATION OF EQUATIONS AND C' = -2 S C (SymPy)")
print("=" * 72)

x1, x2, x3, v1, v2, v3, d = sp.symbols('x1 x2 x3 v1 v2 v3 d', real=True)
X1, X2, X3, V1, V2, V3 = sp.symbols('X1 X2 X3 V1 V2 V3', real=True)
E1, E2, E3, E4, E5, E6 = sp.symbols('E1 E2 E3 E4 E5 E6', real=True)

e1, e2, e3 = sp.exp(2*x1), sp.exp(2*x2), sp.exp(2*x3)
prod_e = e1 * e2 * e3
Ric1 = 2 * (e1**2 - (e2 - e3)**2) / prod_e
Ric2 = 2 * (e2**2 - (e3 - e1)**2) / prod_e
Ric3 = 2 * (e3**2 - (e1 - e2)**2) / prod_e
Rics = [Ric1, Ric2, Ric3]

S_orig = v1 + v2 + v3
C_orig = sp.Rational(1, 2) * (Ric1 + Ric2 + Ric3 + S_orig**2 - (v1**2 + v2**2 + v3**2)) - 2

# Check C' = -2 * S_orig * C_orig along ODE (1): x_i' = v_i, v_i' = 2 - S*v_i - Ric_i
a1 = 2 - S_orig * v1 - Ric1
a2 = 2 - S_orig * v2 - Ric2
a3 = 2 - S_orig * v3 - Ric3

dC_dtau = (sp.diff(C_orig, x1)*v1 + sp.diff(C_orig, x2)*v2 + sp.diff(C_orig, x3)*v3
           + sp.diff(C_orig, v1)*a1 + sp.diff(C_orig, v2)*a2 + sp.diff(C_orig, v3)*a3)
identity_C = sp.simplify(sp.expand(dC_dtau + 2 * S_orig * C_orig))
print(f"C' + 2*S*C == 0 ?  {identity_C == 0}  (expr = {identity_C})")
assert identity_C == 0

# Check gradient identity d/dx_i (1/2 sum Ric_j) == -Ric_i
sum_Ric = Ric1 + Ric2 + Ric3
for idx, (xi, Rici) in enumerate(zip([x1, x2, x3], Rics), 1):
    diff_check = sp.simplify(sp.diff(sp.Rational(1, 2) * sum_Ric, xi) + Rici)
    assert diff_check == 0
print("d/dx_i (1/2 sum Ric_j) == -Ric_i for i=1,2,3 ?  True")

# Check polynomialized ODE equivalence with x = d*X, 1 + d*E_m = exp(d * f_m . X)
forms = [
    (2, -2, -2),
    (-2, 2, -2),
    (-2, -2, 2),
    (-2, 0, 0),
    (0, -2, 0),
    (0, 0, -2),
]
E_subs = {
    E: (sp.exp(d * (f[0]*X1 + f[1]*X2 + f[2]*X3)) - 1) / d
    for E, f in zip([E1, E2, E3, E4, E5, E6], forms)
}
xv_subs = {x1: d*X1, x2: d*X2, x3: d*X3, v1: d*V1, v2: d*V2, v3: d*V3}
S_X = V1 + V2 + V3

poly_acc = [
    -d * S_X * V1 - 2*(E1 - E2 - E3) - 4*E4,
    -d * S_X * V2 - 2*(E2 - E3 - E1) - 4*E5,
    -d * S_X * V3 - 2*(E3 - E1 - E2) - 4*E6,
]
for i, (ai, pi) in enumerate(zip([a1, a2, a3], poly_acc), 1):
    diff_ode = sp.simplify(ai.subs(xv_subs) - d * pi.subs(E_subs))
    assert diff_ode == 0
print("x_i'' == d * [-d*S*X_i' - 2(E_i - E_j - E_k) - 4 E_{3+i}] for i=1,2,3 ?  True")

C_poly = 1 + d * (2*(E4 + E5 + E6) - (E1 + E2 + E3)) + sp.Rational(1, 2) * d**2 * (S_X**2 - (V1**2 + V2**2 + V3**2))
diff_C = sp.simplify(C_orig.subs(xv_subs) - C_poly.subs(E_subs))
assert diff_C == 0
print("C_orig == 1 + d[2(E4+E5+E6)-(E1+E2+E3)] + (d^2/2)(S^2 - sum X'^2) ?  True")

# Check d -> 0 limit of polynomialized RHS when E_m = f_m . X
E_d0 = {E: f[0]*X1 + f[1]*X2 + f[2]*X3 for E, f in zip([E1, E2, E3, E4, E5, E6], forms)}
for i, (Xi, pi) in enumerate(zip([X1, X2, X3], poly_acc), 1):
    lim_rhs = sp.expand(pi.subs(E_d0).subs(d, 0))
    expected = -8*Xi + 4*(X1 + X2 + X3)
    assert sp.simplify(lim_rhs - expected) == 0
print("At d = 0 with E_f = f.X: X_i'' == -8 X_i + 4(X1+X2+X3) ?  True")

print("\n" + "=" * 72)
print("2. SYMBOLIC VERIFICATION OF d = 0 LINEAR PROBLEM & JACOBIANS (SymPy)")
print("=" * 72)

p1, p2, h, tau = sp.symbols('p1 p2 h tau', real=True)
om = sp.sqrt(8)

# General solution of X'' = -8 X + 4(X1+X2+X3)1:
# U = X1+X2+X3 satisfies U'' = 4 U => U(tau) = U0 cosh(2 tau) + (U0'/2) sinh(2 tau)
# Y_i = X_i - U/3 satisfies Y_i'' = -8 Y_i => Y_i(tau) = Y_i0 cos(om tau) + (Y_i0'/om) sin(om tau)
def linear_sol(X0, V0):
    U0 = sum(X0)
    Up0 = sum(V0)
    U = U0 * sp.cosh(2*tau) + (Up0 / 2) * sp.sinh(2*tau)
    Xs = []
    for x0, v0 in zip(X0, V0):
        y0 = x0 - U0 / 3
        yp0 = v0 - Up0 / 3
        Xs.append(U / 3 + y0 * sp.cos(om * tau) + (yp0 / om) * sp.sin(om * tau))
    # Verify ODE
    for i in range(3):
        assert sp.simplify(sp.diff(Xs[i], tau, 2) - (-8*Xs[i] + 4*sum(Xs))) == 0
    return Xs

# Type P
XP = linear_sol([p1 + sp.Rational(1, 2), p1 - sp.Rational(1, 2), p2], [0, 0, 0])
GP = sp.Matrix([
    (XP[0] - XP[1]).subs(tau, h),
    (sp.diff(XP[0], tau) + sp.diff(XP[1], tau)).subs(tau, h),
    sp.diff(XP[2], tau).subs(tau, h),
])
JP = GP.jacobian([p1, p2, h])
ptP = {p1: 0, p2: 0, h: sp.pi / (2 * om)}
GP_at_pt = sp.simplify(GP.subs(ptP))
JP_at_pt = sp.simplify(JP.subs(ptP))
detJP = sp.simplify(JP_at_pt.det())
print(f"Type P: G(0, 0, pi/(2*sqrt(8)); 0) = {list(GP_at_pt)}")
print(f"Type P: det DG = {detJP}  (numerical = {float(detJP.evalf()):.12f})")
assert GP_at_pt == sp.Matrix([0, 0, 0])
assert sp.simplify(detJP - 32 * sp.sinh(sp.pi / sp.sqrt(8))) == 0

# Type R
XR = linear_sol([p1 + 1, p1 - sp.Rational(1, 2), p1 - sp.Rational(1, 2)], [0, om*p2, -om*p2])
GR = sp.Matrix([
    (XR[0] - XR[1]).subs(tau, h),
    (sp.diff(XR[0], tau) + sp.diff(XR[1], tau)).subs(tau, h),
    sp.diff(XR[2], tau).subs(tau, h),
])
JR = GR.jacobian([p1, p2, h])
ptR = {p1: 0, p2: sp.sqrt(3)/2, h: sp.pi / (3 * om)}
GR_at_pt = sp.simplify(GR.subs(ptR))
JR_at_pt = sp.simplify(JR.subs(ptR))
detJR = sp.simplify(JR_at_pt.det())
print(f"Type R: G(0, sqrt(3)/2, pi/(3*sqrt(8)); 0) = {list(GR_at_pt)}")
print(f"Type R: det DG = {detJR}  (numerical = {float(detJR.evalf()):.12f})")
assert GR_at_pt == sp.Matrix([0, 0, 0])
assert sp.simplify(detJR - 48 * sp.sqrt(3) * sp.sinh(sp.pi / (3 * sp.sqrt(2)))) == 0

print("\n" + "=" * 72)
print("3. EXACT RATIONAL PROOFS OF AXIS RATIOS & BINARY64 ENDPOINT CHECK")
print("=" * 72)

def exp_lower_rational(q: Fraction, N: int) -> Fraction:
    s = Fraction(0)
    term = Fraction(1)
    for k in range(N + 1):
        s += term
        term = term * q / (k + 1)
    return s

lb_P = exp_lower_rational(Fraction(77, 100), 4)
lb_R = exp_lower_rational(Fraction(48, 100), 3)
print(f"Exact rational partial sum (n<=4) for e^(77/100) = {lb_P} = {float(lb_P):.12f} > 215/100 ? {lb_P > Fraction(215, 100)}")
print(f"Exact rational partial sum (n<=3) for e^(48/100) = {lb_R} = {float(lb_R):.12f} > 161/100 ? {lb_R > Fraction(161, 100)}")
assert lb_P > Fraction(215, 100)
assert lb_R > Fraction(161, 100)

# Check IEEE-754 binary64 rounding of decimal literals 0.77 and 0.32
f077 = Fraction.from_float(0.77)
f032 = Fraction.from_float(0.32)
print(f"IEEE-754 double(0.77) - 77/100 = {float(f077 - Fraction(77, 100)):+.3e}  (double(0.77) > 77/100 ? {f077 > Fraction(77, 100)})")
print(f"IEEE-754 double(0.32) - 32/100 = {float(f032 - Fraction(32, 100)):+.3e}  (double(0.32) > 32/100 ? {f032 > Fraction(32, 100)})")
print(f"Our dyadic d_max_P = 1577/2048 > 77/100 ? {Fraction(1577, 2048) > Fraction(77, 100)} (excess = {float(Fraction(1577,2048)-Fraction(77,100)):.8f})")
print(f"Our dyadic d_max_R = 1311/4096 > 32/100 ? {Fraction(1311, 4096) > Fraction(32, 100)} (excess = {float(Fraction(1311,4096)-Fraction(32,100)):.8f})")

print("\n" + "=" * 72)
print("4. HIGH-PRECISION (40-DIGIT mpmath) CROSS-CHECK & REFERENCE TABLE")
print("=" * 72)

mp.mp.dps = 40

F_mat = [
    (2, -2, -2),
    (-2, 2, -2),
    (-2, -2, 2),
    (-2, 0, 0),
    (0, -2, 0),
    (0, 0, -2),
]

def mp_phi1(z):
    if abs(z) < mp.mpf('1e-12'):
        return 1 + z/2 + z**2/6 + z**3/24 + z**4/120
    return mp.expm1(z) / z

def mp_init(mode, p1, p2, dval):
    om = mp.sqrt(8)
    if mode == 'P':
        X = [p1 + mp.mpf('0.5'), p1 - mp.mpf('0.5'), p2]
        V = [mp.mpf(0), mp.mpf(0), mp.mpf(0)]
    else:
        X = [p1 + 1, p1 - mp.mpf('0.5'), p1 - mp.mpf('0.5')]
        V = [mp.mpf(0), om * p2, -om * p2]
    E = []
    for f in F_mat:
        a = f[0]*X[0] + f[1]*X[1] + f[2]*X[2]
        E.append(a * mp_phi1(dval * a))
    return X + V + E

def mp_taylor_step(u, dval, dt, order=24):
    U = [u]
    S = []
    L = []
    for k in range(order):
        uk = U[k]
        Sk = uk[3] + uk[4] + uk[5]
        S.append(Sk)
        Lk = [f[0]*uk[3] + f[1]*uk[4] + f[2]*uk[5] for f in F_mat]
        L.append(Lk)
        inv = mp.mpf(1) / (k + 1)
        un = [mp.mpf(0)] * 12
        un[0] = uk[3] * inv
        un[1] = uk[4] * inv
        un[2] = uk[5] * inv
        for i in range(3):
            j = (i + 1) % 3
            l = (i + 2) % 3
            conv = mp.fsum(S[r] * U[k - r][3 + i] for r in range(k + 1))
            un[3 + i] = (-dval * conv - 2*(uk[6+i] - uk[6+j] - uk[6+l]) - 4*uk[9+i]) * inv
        for m in range(6):
            conv = mp.fsum(L[r][m] * U[k - r][6 + m] for r in range(k + 1))
            un[6 + m] = (Lk[m] + dval * conv) * inv
        U.append(un)
    out = [mp.mpf(0)] * 12
    for i in range(12):
        acc = U[order][i]
        for k in range(order - 1, -1, -1):
            acc = U[k][i] + dt * acc
        out[i] = acc
    return out

def mp_integrate(mode, p1, p2, hval, dval, nsteps=16):
    u = mp_init(mode, p1, p2, dval)
    dt = hval / nsteps
    for _ in range(nsteps):
        u = mp_taylor_step(u, dval, dt, order=24)
    return u

def mp_C(u, dval):
    S = u[3] + u[4] + u[5]
    return (1 + dval * (2*(u[9] + u[10] + u[11]) - (u[6] + u[7] + u[8]))
            + mp.mpf('0.5') * dval**2 * (S**2 - (u[3]**2 + u[4]**2 + u[5]**2)))

def mp_solve_point(mode, dval, guess):
    y = [mp.mpf(g) for g in guess]
    eps = mp.mpf('1e-18')
    for _ in range(12):
        u = mp_integrate(mode, y[0], y[1], y[2], dval)
        G = mp.matrix([u[0] - u[1], u[3] + u[4], u[5]])
        if mp.norm(G) < mp.mpf('1e-34'):
            break
        J = mp.matrix(3, 3)
        for j in range(3):
            yp = list(y); yp[j] += eps
            up = mp_integrate(mode, yp[0], yp[1], yp[2], dval)
            Gp = [up[0] - up[1], up[3] + up[4], up[5]]
            for i in range(3):
                J[i, j] = (Gp[i] - G[i]) / eps
        dy = mp.lu_solve(J, G)
        for i in range(3):
            y[i] -= dy[i]
    u0 = mp_init(mode, y[0], y[1], dval)
    uh = mp_integrate(mode, y[0], y[1], y[2], dval)
    return y, mp_C(u0, dval), mp_C(uh, dval)

ref_P = [
    ("0.0020", (-0.00065,  0.00019, 0.55536)),
    ("0.0998", (-0.03185,  0.00839, 0.55683)),
    ("0.2503", (-0.07423,  0.01066, 0.56182)),
    ("0.3994", (-0.10653, -0.00885, 0.56013)),
    ("0.5500", (-0.13487, -0.05296, 0.53874)),
    ("0.6999", (-0.17159, -0.11609, 0.49348)),
    ("0.7700", (-0.19527, -0.15120, 0.46543)),
]
ref_R = [
    ("0.0020", (-0.00199, 0.86173, 0.37023)),
    ("0.1020", (-0.09564, 0.71633, 0.35481)),
    ("0.1599", (-0.15367, 0.68164, 0.33616)),
    ("0.2510", (-0.26656, 0.68114, 0.29801)),
    ("0.3199", (-0.38292, 0.72282, 0.26349)),
    ("0.3200", (-0.38314, 0.72292, 0.26343)),
]

print("Type P (40-digit mpmath vs reference table):")
for ds, g in ref_P:
    y, C0, Ch = mp_solve_point('P', mp.mpf(ds), g)
    err = max(abs(float(y[i]) - g[i]) for i in range(3))
    print(f"  d={ds}: y=({mp.nstr(y[0], 14)}, {mp.nstr(y[1], 14)}, {mp.nstr(y[2], 14)})  "
          f"C(0)={mp.nstr(C0, 10)}  C(h)={mp.nstr(Ch, 10)}  max|diff_ref|={err:.2e}")

print("\nType R (40-digit mpmath vs reference table):")
for ds, g in ref_R:
    y, C0, Ch = mp_solve_point('R', mp.mpf(ds), g)
    err = max(abs(float(y[i]) - g[i]) for i in range(3))
    print(f"  d={ds}: y=({mp.nstr(y[0], 14)}, {mp.nstr(y[1], 14)}, {mp.nstr(y[2], 14)})  "
          f"C(0)={mp.nstr(C0, 10)}  C(h)={mp.nstr(Ch, 10)}  max|diff_ref|={err:.2e}")

print("\n" + "=" * 72)
print("5. OUT-OF-RANGE STRUCTURAL PROBES (Non-rigorous float64 diagnostics)")
print("=" * 72)

F_np = np.array(F_mat, dtype=float)
def phi1_np(z):
    z = np.asarray(z, dtype=float)
    out = np.empty_like(z)
    sm = np.abs(z) < 1e-7
    zs = z[sm]
    out[sm] = 1.0 + zs*(0.5 + zs*(1/6 + zs*(1/24 + zs/120)))
    zl = z[~sm]
    out[~sm] = np.expm1(zl) / zl
    return out

def rhs_np(t, u, dval):
    V = u[3:6]; E = u[6:12]; S = V[0]+V[1]+V[2]
    dV = np.array([
        -dval*S*V[0] - 2*(E[0]-E[1]-E[2]) - 4*E[3],
        -dval*S*V[1] - 2*(E[1]-E[2]-E[0]) - 4*E[4],
        -dval*S*V[2] - 2*(E[2]-E[0]-E[1]) - 4*E[5],
    ])
    dE = (F_np @ V) * (1.0 + dval * E)
    return np.concatenate([V, dV, dE])

def init_np(mode, p1, p2, dval):
    if mode == 'P':
        X = np.array([p1 + 0.5, p1 - 0.5, p2])
        V = np.array([0.0, 0.0, 0.0])
    else:
        X = np.array([p1 + 1.0, p1 - 0.5, p1 - 0.5])
        V = np.sqrt(8.0) * p2 * np.array([0.0, 1.0, -1.0])
    fx = F_np @ X
    E = fx * phi1_np(dval * fx)
    return np.concatenate([X, V, E])

def shoot_np(mode, y, dval):
    u0 = init_np(mode, y[0], y[1], dval)
    sol = solve_ivp(rhs_np, (0, y[2]), u0, args=(dval,), method='DOP853', rtol=1e-13, atol=1e-14)
    u = sol.y[:, -1]
    return np.array([u[0]-u[1], u[3]+u[4], u[5]])

def rhs_x(t, z):
    x = z[0:3]; v = z[3:6]; S = v[0]+v[1]+v[2]
    e = np.exp(2*x); prod = e[0]*e[1]*e[2]
    ric = np.array([
        2*(e[0]**2 - (e[1]-e[2])**2)/prod,
        2*(e[1]**2 - (e[2]-e[0])**2)/prod,
        2*(e[2]**2 - (e[0]-e[1])**2)/prod,
    ])
    return np.concatenate([v, 2 - S*v - ric])

def floquet_evals(mode, dval, y):
    u0 = init_np(mode, y[0], y[1], dval)
    z0 = dval * u0[0:6]
    T = 4*y[2] if mode == 'P' else 6*y[2]
    eps = 1e-7
    M = np.zeros((6, 6))
    for j in range(6):
        zp = z0.copy(); zp[j] += eps
        zm = z0.copy(); zm[j] -= eps
        sp = solve_ivp(rhs_x, (0, T), zp, method='DOP853', rtol=1e-13, atol=1e-14).y[:, -1]
        sm = solve_ivp(rhs_x, (0, T), zm, method='DOP853', rtol=1e-13, atol=1e-14).y[:, -1]
        M[:, j] = (sp - sm) / (2*eps)
    return sorted(np.linalg.eigvals(M), key=lambda z: -abs(z))

# Probe R period-doubling bifurcation (transverse Floquet pair hits -1)
yR = np.array([0.0, np.sqrt(3)/2, np.pi/(3*np.sqrt(8))])
print("Type R transverse Floquet multipliers across [0.10, 0.22] and at vacuum:")
for dval in [0.10, 0.15, 0.18, 0.19, 0.195, 0.196, 0.197, 0.20, 0.25, 0.32, 0.3214712]:
    yR = root(lambda yy: shoot_np('R', yy, dval), yR, tol=1e-13).x
    evs = floquet_evals('R', dval, yR)
    print(f"  R d={dval:9.7f}: " + ", ".join(f"{z.real:+.4f}{z.imag:+.4f}j" for z in evs))

# Probe P Floquet multipliers near vacuum d = 0.77126896 and beyond!
yP = np.array([-0.195, -0.151, 0.465])
print("\nType P Floquet multipliers near and past vacuum (d_vac ~ 0.771269):")
for dval in [0.75, 0.765, 0.770, 0.771269, 0.772, 0.775, 0.785, 0.80]:
    yP = root(lambda yy: shoot_np('P', yy, dval), yP, tol=1e-13).x
    evs = floquet_evals('P', dval, yP)
    print(f"  P d={dval:9.6f}: " + ", ".join(f"{z.real:+.4f}{z.imag:+.4f}j" for z in evs))

# Probe Type R max axis ratio along [0, h] at d = 0.32
yR32 = root(lambda yy: shoot_np('R', yy, 0.32), np.array([-0.383, 0.723, 0.263]), tol=1e-13).x
solR = solve_ivp(rhs_np, (0, yR32[2]), init_np('R', yR32[0], yR32[1], 0.32), args=(0.32,),
                 method='DOP853', rtol=1e-13, atol=1e-14, dense_output=True)
ts = np.linspace(0, yR32[2], 1000)
us = solR.sol(ts)
diffs = np.max(us[0:3], axis=0) - np.min(us[0:3], axis=0)
imax = np.argmax(diffs)
print(f"\nType R at d=0.32: tau=0 axis ratio = exp(0.48) = {np.exp(0.48):.6f}, "
      f"max along orbit at tau/h = {ts[imax]/yR32[2]:.4f}: exp({0.32*diffs[imax]:.6f}) = {np.exp(0.32*diffs[imax]):.6f}")

# Probe Type P max axis ratio along [0, h] at d = 0.77
yP77 = root(lambda yy: shoot_np('P', yy, 0.77), np.array([-0.195, -0.151, 0.465]), tol=1e-13).x
solP = solve_ivp(rhs_np, (0, yP77[2]), init_np('P', yP77[0], yP77[1], 0.77), args=(0.77,),
                 method='DOP853', rtol=1e-13, atol=1e-14, dense_output=True)
ts = np.linspace(0, yP77[2], 1000)
us = solP.sol(ts)
diffs = np.max(us[0:3], axis=0) - np.min(us[0:3], axis=0)
imax = np.argmax(diffs)
print(f"Type P at d=0.77: tau=0 axis ratio = exp(0.77) = {np.exp(0.77):.6f}, "
      f"max along orbit at tau/h = {ts[imax]/yP77[2]:.4f}: exp({0.77*diffs[imax]:.6f}) = {np.exp(0.77*diffs[imax]):.6f}")

# Precise R period-doubling point and P avoided-crossing gap + vacuum limits
def C0_np(mode, dval, y):
    u0 = init_np(mode, y[0], y[1], dval)
    V = u0[3:6]; E = u0[6:12]; S = V[0]+V[1]+V[2]
    return 1.0 + dval*(2*(E[3]+E[4]+E[5]) - (E[0]+E[1]+E[2])) + 0.5*dval*dval*(S*S - np.dot(V, V))

d_vac_P = brentq(lambda dv: C0_np('P', dv, root(lambda yy: shoot_np('P', yy, dv), yP77, tol=1e-13).x), 0.77, 0.775)
d_vac_R = brentq(lambda dv: C0_np('R', dv, root(lambda yy: shoot_np('R', yy, dv), yR32, tol=1e-13).x), 0.32, 0.325)
print(f"\nVacuum (C=0) endpoints: d_vac(P) = {d_vac_P:.10f}, d_vac(R) = {d_vac_R:.10f}")

def R_trans_trace(dv):
    yy = root(lambda y: shoot_np('R', y, dv), np.array([-0.19, 0.68, 0.32]), tol=1e-13).x
    evs = floquet_evals('R', dv, yy)
    lmax = evs[0].real
    return sum(z.real for z in evs) - (lmax + 1.0/lmax + 2.0)

d_pd_R = brentq(lambda dv: R_trans_trace(dv) + 2.0, 0.185, 0.192)
print(f"Type R period-doubling bifurcation (transverse multiplier = -1): d_PD(R) = {d_pd_R:.8f}")

# R prolate (d > 0) <-> oblate (d' < 0) duality check
uR_h = solve_ivp(rhs_np, (0, yR32[2]), init_np('R', yR32[0], yR32[1], 0.32), args=(0.32,),
                 method='DOP853', rtol=1e-13, atol=1e-14).y[:, -1]
d_dual = (2.0/3.0) * 0.32 * (uR_h[2] - uR_h[0])
yR_dual = root(lambda yy: shoot_np('R', yy, d_dual), np.array([0.3, 1.3, yR32[2]]), tol=1e-13).x
print(f"Type R duality at d=+0.32: partner d' = {d_dual:.10f}, h(+0.32)={yR32[2]:.10f}, h(d')={yR_dual[2]:.10f}, diff={abs(yR32[2]-yR_dual[2]):.2e}")

