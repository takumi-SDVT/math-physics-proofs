import numpy as np
from scipy.integrate import solve_bvp, solve_ivp, cumulative_trapezoid, simpson

print("=" * 70)
print("PART A TEST: Identity theta = -2 J dE0 on the graph (N = 3)")
print("=" * 70)

k_A = 0.5
alpha_A = 0.5

def B_func(x):
    return 1.0 / (1.0 + np.exp(x))

def Bp_func(x):
    ex = np.exp(x)
    return -ex / (1.0 + ex)**2

def Q_func(z1, z2):
    return (np.exp(z1) - 1.0)**2 + (np.exp(z2) - 1.0)**2 + (np.exp(-z1 - z2) - 1.0)**2

def gradQ_func(z1, z2):
    e1 = np.exp(z1)
    e2 = np.exp(z2)
    e3 = np.exp(-z1 - z2)
    dQ1 = 2.0 * (e1 - 1.0) * e1 - 2.0 * (e3 - 1.0) * e3
    dQ2 = 2.0 * (e2 - 1.0) * e2 - 2.0 * (e3 - 1.0) * e3
    return dQ1, dQ2

def gradV_func(x, z1, z2):
    eax = np.exp(alpha_A * x)
    dVx = Bp_func(x) + alpha_A * eax * Q_func(z1, z2)
    dQ1, dQ2 = gradQ_func(z1, z2)
    return np.array([dVx, eax * dQ1, eax * dQ2])

def ode_A(y, w):
    # w = [x, z1, z2, u, q, p1, p2]
    x, z1, z2, u, q, p1, p2 = w
    eax = np.exp(alpha_A * x)
    dQ1, dQ2 = gradQ_func(z1, z2)
    Q = Q_func(z1, z2)
    dx = q
    dz1 = p1
    dz2 = p2
    du = 2.0 * (q**2 + p1**2 + p2**2)
    dq = 4.0 * k_A * u * q + Bp_func(x) + alpha_A * eax * Q
    dp1 = 4.0 * k_A * u * p1 + eax * dQ1
    dp2 = 4.0 * k_A * u * p2 + eax * dQ2
    return np.vstack([dx, dz1, dz2, du, dq, dp1, dp2])

def solve_bvp_A(t_vec, Y, prev_sol=None):
    # t_vec = [x0, z10, z20, u0], e = (q(Y), z1(Y), z2(Y)) = (0, 0, 0)
    x0, z10, z20, u0 = t_vec
    def bc(wa, wb):
        return np.array([
            wa[0] - x0,
            wa[1] - z10,
            wa[2] - z20,
            wa[3] - u0,
            wb[4],       # q(Y) = 0
            wb[1],       # z1(Y) = 0
            wb[2],       # z2(Y) = 0
        ])
    if prev_sol is None:
        y_grid = np.linspace(0.0, Y, 200)
        w_init = np.zeros((7, y_grid.size))
        w_init[0] = x0
        w_init[1] = z10 * np.exp(-3.0 * y_grid)
        w_init[2] = z20 * np.exp(-3.0 * y_grid)
        w_init[3] = u0
        w_init[5] = -3.0 * z10 * np.exp(-3.0 * y_grid)
        w_init[6] = -3.0 * z20 * np.exp(-3.0 * y_grid)
    else:
        y_grid = np.linspace(0.0, Y, max(300, int(60 * Y)))
        y_clip = np.minimum(y_grid, prev_sol.x[-1])
        w_init = prev_sol.sol(y_clip)
    sol = solve_bvp(ode_A, bc, y_grid, w_init, tol=1e-11, max_nodes=20000)
    if not sol.success:
        raise RuntimeError(f"BVP failed for Y={Y}: {sol.message}")
    return sol

def compute_J_omega(sol, Y):
    def rhs(y, z):
        u_val = float(sol.sol(y)[3])
        omega = np.exp(-4.0 * k_A * z[0])
        return np.array([u_val, omega])
    ivp = solve_ivp(rhs, (0.0, Y), np.array([0.0, 0.0]), method='DOP853', rtol=1e-13, atol=1e-14)
    int_u_Y, J_Y = ivp.y[:, -1]
    omega_Y = np.exp(-4.0 * k_A * int_u_Y)
    return J_Y, omega_Y

t0 = np.array([4.0, 0.02, -0.015, 1.0])
eps_fd = 1e-6
prev = None
for Y in [2.0, 4.0, 6.0, 8.0]:
    sol0 = solve_bvp_A(t0, Y, prev)
    prev = sol0
    J_Y, omega_Y = compute_J_omega(sol0, Y)

    p0 = sol0.sol(0.0)[4:7]
    gV0 = gradV_func(t0[0], t0[1], t0[2])
    max_resid_exact = 0.0
    max_resid_limit = 0.0
    print(f"\nY = {Y:.1f}: Sigma_Y(t0) = {p0}, J_Y = {J_Y:.10f}, omega(Y) = {omega_Y:.3e}")
    names = ["dx", "dz1", "dz2", "du"]
    for j in range(4):
        dt = np.zeros(4)
        dt[j] = 1.0
        sol_p = solve_bvp_A(t0 + eps_fd * dt, Y, sol0)
        sol_m = solve_bvp_A(t0 - eps_fd * dt, Y, sol0)
        dp0 = (sol_p.sol(0.0)[4:7] - sol_m.sol(0.0)[4:7]) / (2.0 * eps_fd)
        dwY = (sol_p.sol(Y) - sol_m.sol(Y)) / (2.0 * eps_fd)
        dphi0 = dt[:3]
        du0 = dt[3]
        theta0 = du0 - 2.0 * np.dot(p0, dphi0)
        dE0 = np.dot(p0, dp0) - np.dot(gV0, dphi0) - 2.0 * k_A * t0[3] * du0
        thetaY = dwY[3] - 2.0 * np.dot(sol0.sol(Y)[4:7], dwY[0:3])
        resid_limit = theta0 + 2.0 * J_Y * dE0
        resid_exact = resid_limit - omega_Y * thetaY
        max_resid_limit = max(max_resid_limit, abs(resid_limit))
        max_resid_exact = max(max_resid_exact, abs(resid_exact))
        print(f"  dir {names[j]:>3s}: theta0={theta0:+.8e}, -2 J_Y dE0={-2*J_Y*dE0:+.8e}, "
              f"theta0+2J_YdE0={resid_limit:+.3e}, exact_err={resid_exact:+.3e}")
    print(f"  max |theta0 + 2 J_Y dE0| = {max_resid_limit:.3e}, max exact err = {max_resid_exact:.3e}")

print("\n" + "=" * 70)
print("PART B TEST 1: Identity (7) with mu < 0 (off constraint E != 0)")
print("=" * 70)

k_B = 0.5
def V_B(phi):
    return -0.5 * (phi[0]**2 + phi[1]**2) + 0.1 * np.sin(phi[0]) * np.cos(phi[1])

def gradV_B(phi):
    return np.array([
        -phi[0] + 0.1 * np.cos(phi[0]) * np.cos(phi[1]),
        -phi[1] - 0.1 * np.sin(phi[0]) * np.sin(phi[1]),
    ])

def U_B(phi, c):
    return 1.5 + 0.2 * (phi[0]**2 + phi[1]**2) + c * (1.0 + 0.1 * np.sin(phi[0]))

def gradU_B(phi, c):
    return np.array([
        0.4 * phi[0] + 0.1 * c * np.cos(phi[0]),
        0.4 * phi[1],
    ])

def dUc_B(phi, c):
    return 1.0 + 0.1 * np.sin(phi[0])

def integrate_B(phi0, c, mu, s_end):
    u0 = U_B(phi0, c)
    p0 = 0.5 * gradU_B(phi0, c)
    P0 = p0 / u0
    ell0 = np.log(u0)
    y0 = np.array([phi0[0], phi0[1], P0[0], P0[1], ell0, 0.0, 0.0])
    def rhs(s, y):
        phi = y[0:2]
        P = y[2:4]
        ell = y[4]
        beta = (mu / k_B) * np.exp(2.0 * k_B * s - 2.0 * ell)
        g = np.exp(-2.0 * ell) * gradV_B(phi)
        P2 = np.dot(P, P)
        dphi = P
        dP = (4.0 * k_B - 2.0 * P2 - beta) * P + g
        dell = 2.0 * P2 + beta
        dI = np.exp(-2.0 * k_B * s - ell)
        dJ = np.exp(-4.0 * k_B * s - ell)
        return np.array([dphi[0], dphi[1], dP[0], dP[1], dell, dI, dJ])
    sol = solve_ivp(rhs, (0.0, s_end), y0, method='DOP853', rtol=1e-13, atol=1e-14)
    if not sol.success:
        raise RuntimeError(sol.message)
    yf = sol.y[:, -1]
    E0 = 0.5 * np.dot(p0, p0) - V_B(phi0) - k_B * u0**2 + mu / k_B
    uf = np.exp(yf[4])
    pf = uf * yf[2:4]
    Ef = 0.5 * np.dot(pf, pf) - V_B(yf[0:2]) - k_B * uf**2 + (mu / k_B) * np.exp(2.0 * k_B * s_end)
    return yf, E0, Ef

params0 = np.array([0.3, -0.4, 0.2, -0.05])
s_test = 1.8
yf0, E0_val, Ef_val = integrate_B(params0[:2], params0[2], params0[3], s_test)
print(f"Base: mu = {params0[3]}, s = {s_test}, E(0) = {E0_val:.10f}, E(s) = {Ef_val:.10f}, |E(s)-E(0)| = {abs(Ef_val-E0_val):.2e}")

h_fd = 1e-6
pnames = ["dphi1", "dphi2", "dc", "dmu"]
u_s = np.exp(yf0[4])
P_s = yf0[2:4]
I_s = yf0[5]
J_s = yf0[6]
dUc0 = dUc_B(params0[:2], params0[2])
for j in range(4):
    dp = np.zeros(4)
    dp[j] = 1.0
    yp, E0p, _ = integrate_B((params0 + h_fd * dp)[:2], (params0 + h_fd * dp)[2], (params0 + h_fd * dp)[3], s_test)
    ym, E0m, _ = integrate_B((params0 - h_fd * dp)[:2], (params0 - h_fd * dp)[2], (params0 - h_fd * dp)[3], s_test)
    dy = (yp - ym) / (2.0 * h_fd)
    dE = (E0p - E0m) / (2.0 * h_fd)
    dc_v = dp[2]
    dmu_v = dp[3]
    lhs = dUc0 * dc_v
    rhs = (1.0 / k_B) * (I_s * dmu_v - params0[3] * dy[5]) \
          + np.exp(-4.0 * k_B * s_test) * u_s * (dy[4] - 2.0 * np.dot(P_s, dy[0:2])) \
          - 2.0 * J_s * dE
    print(f"  dir {pnames[j]:>5s}: LHS={lhs:+.10f}, RHS={rhs:+.10f}, err={abs(lhs - rhs):.3e}")

print("\n" + "=" * 70)
print("PART B TEST 2: Trap of Step 4 with mu < 0")
print("=" * 70)

C_V = 1.5
B_val = max(1.0, k_B**(-0.5))
kappa_max = k_B**(1.5) / C_V
kappa = 0.5 * kappa_max

for label, P2_0, X_0, abeta_0 in [
    ("Boundary (|P|^2=k, |beta|=k/4)", k_B, 0.8 * kappa, k_B / 4.0),
    ("Interior (|P|^2=1.2k, |beta|=0.2k)", 1.2 * k_B, 0.5 * kappa, 0.2 * k_B),
]:
    phi_init = np.array([0.5, -0.3])
    r_phi = np.linalg.norm(phi_init)
    ell_init = 0.5 * np.log((B_val + r_phi)**2 / X_0)
    mu_val = -abeta_0 * k_B * np.exp(2.0 * ell_init)
    g_init = np.exp(-2.0 * ell_init) * gradV_B(phi_init)
    P_dir = -g_init / np.linalg.norm(g_init)
    P_init = np.sqrt(P2_0) * P_dir

    y0_trap = np.array([phi_init[0], phi_init[1], P_init[0], P_init[1], ell_init, 0.0])
    def rhs_trap(s, y):
        phi = y[0:2]
        P = y[2:4]
        ell = y[4]
        beta = (mu_val / k_B) * np.exp(2.0 * k_B * s - 2.0 * ell)
        g = np.exp(-2.0 * ell) * gradV_B(phi)
        P2 = np.dot(P, P)
        dphi = P
        dP = (4.0 * k_B - 2.0 * P2 - beta) * P + g
        dell = 2.0 * P2 + beta
        dy_ds = np.exp(-ell)
        return np.array([dphi[0], dphi[1], dP[0], dP[1], dell, dy_ds])

    sol_t = solve_ivp(rhs_trap, (0.0, 10.0), y0_trap, method='DOP853', rtol=1e-12, atol=1e-13, max_step=0.05)
    s_arr = sol_t.t
    phi_arr = sol_t.y[0:2]
    P_arr = sol_t.y[2:4]
    ell_arr = sol_t.y[4]
    y_arr = sol_t.y[5]

    P2_arr = np.sum(P_arr**2, axis=0)
    X_arr = (B_val + np.linalg.norm(phi_arr, axis=0))**2 * np.exp(-2.0 * ell_arr)
    abeta_arr = (abs(mu_val) / k_B) * np.exp(2.0 * k_B * s_arr - 2.0 * ell_arr)
    dell_arr = 2.0 * P2_arr - abeta_arr
    dP2_0 = 2.0 * P2_0 * (4.0 * k_B - 2.0 * P2_0 + abeta_0) + 2.0 * np.dot(P_init, g_init)

    print(f"\n{label}:")
    print(f"  initial (|P|^2)_s = {dP2_0:+.6f} (> 0 expected at boundary)")
    print(f"  min |P|^2 on [0,10] = {P2_arr.min():.6f} (k = {k_B})")
    print(f"  max dX = {np.diff(X_arr).max():.3e} (<= 0 expected), X(0)={X_arr[0]:.4e} -> X(10)={X_arr[-1]:.4e}")
    print(f"  max d|beta| = {np.diff(abeta_arr).max():.3e} (<= 0 expected), |beta|(0)={abeta_arr[0]:.4e} -> |beta|(10)={abeta_arr[-1]:.4e}")
    print(f"  min ell_s = {dell_arr.min():.6f} (>= 7k/4 = {1.75*k_B:.6f} expected)")
    print(f"  y(s=10) = {y_arr[-1]:.8f} (finite!), u(s=0)={np.exp(ell_arr[0]):.4f} -> u(s=10)={np.exp(ell_arr[-1]):.3e}")
