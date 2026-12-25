#!/usr/bin/env python3
"""
Auxiliary numerical check (float64 / DOP853) of the linear stability
(Floquet multipliers of the 6x6 monodromy matrix over one full period T)
and volume/Hubble/anisotropy diagnostics for periodic solutions P and R.
Note: This script is an exploratory/structural diagnostic (NOT part of the
rigorous proof of Theorem R4, which is performed in verify_r4.py).
"""
import numpy as np
from scipy.integrate import solve_ivp


def rhs_with_var(tau, Y):
    x1, x2, x3, v1, v2, v3 = Y[:6]
    e1, e2, e3 = np.exp(2 * x1), np.exp(2 * x2), np.exp(2 * x3)
    q1, q2, q3 = e1 / (e2 * e3), e2 / (e3 * e1), e3 / (e1 * e2)
    r1, r2, r3 = 1.0 / e1, 1.0 / e2, 1.0 / e3
    S = v1 + v2 + v3
    Ric1 = 2 * (q1 - q2 - q3 + 2 * r1)
    Ric2 = 2 * (q2 - q3 - q1 + 2 * r2)
    Ric3 = 2 * (q3 - q1 - q2 + 2 * r3)
    dy = np.array([v1, v2, v3, 2 - S * v1 - Ric1, 2 - S * v2 - Ric2, 2 - S * v3 - Ric3])

    # Jacobian of 6D ODE (x1,x2,x3,v1,v2,v3)
    # dRic_i / dx_j:
    # q1 = exp(2(x1-x2-x3)) => dq1 = 2*q1*(dx1 - dx2 - dx3)
    # r1 = exp(-2*x1) => dr1 = -2*r1*dx1
    dq = np.array([
        [2 * q1, -2 * q1, -2 * q1],
        [-2 * q2, 2 * q2, -2 * q2],
        [-2 * q3, -2 * q3, 2 * q3],
    ])
    dr = np.diag([-2 * r1, -2 * r2, -2 * r3])
    dRic = np.zeros((3, 3))
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        dRic[i, :] = 2 * (dq[i, :] - dq[j, :] - dq[l, :] + 2 * dr[i, :])

    J = np.zeros((6, 6))
    J[:3, 3:] = np.eye(3)
    J[3:, :3] = -dRic
    for i in range(3):
        for j in range(3):
            J[3 + i, 3 + j] = -v1 if i == 0 else (-v2 if i == 1 else -v3)
        J[3 + i, 3 + i] -= S

    Phi = Y[6:].reshape(6, 6)
    dPhi = J @ Phi
    return np.concatenate([dy, dPhi.ravel()])


def analyze_orbit(name, x0, v0, T):
    Y0 = np.concatenate([x0, v0, np.eye(6).ravel()])
    sol = solve_ivp(rhs_with_var, [0.0, T], Y0, method="DOP853", rtol=1e-13, atol=1e-15, dense_output=True)
    Yf = sol.y[:, -1]
    err_period = np.linalg.norm(Yf[:6] - Y0[:6])
    M = Yf[6:].reshape(6, 6)
    eigs = np.linalg.eigvals(M)
    # Sort by |eig| descending
    idx = np.argsort(-np.abs(eigs))
    eigs = eigs[idx]

    # Sample volume V = exp(x1+x2+x3) and S = v1+v2+v3 over [0, T]
    ts = np.linspace(0.0, T, 2001)
    ys = sol.sol(ts)
    V = np.exp(ys[0] + ys[1] + ys[2])
    S = ys[3] + ys[4] + ys[5]

    print(f"=== {name} (T = {T:.12f}) ===")
    print(f"  Period closure error ||y(T) - y(0)||_2 = {err_period:.3e}")
    print(f"  det(Monodromy) = {np.linalg.det(M):.12f} (exact theoretical = 1)")
    print("  Floquet multipliers (eigenvalues of 6x6 monodromy matrix M):")
    for k, ev in enumerate(eigs):
        lyap = np.log(abs(ev)) / T
        print(f"    mu_{k+1} = {ev.real:+.10f} {ev.imag:+.10f}j   (|mu| = {abs(ev):.10f}, Re(lambda) = {lyap:+.6f})")
    print(f"  Volume factor a1*a2*a3 range: [{V.min():.8f}, {V.max():.8f}] (ratio max/min = {V.max()/V.min():.6f})")
    print(f"  Hubble trace S = v1+v2+v3 range: [{S.min():.8f}, {S.max():.8f}]")


def main():
    print("=" * 72)
    print("FLOQUET STABILITY AND VOLUME DIAGNOSTICS (FLOAT64 AUXILIARY CHECK)")
    print("=" * 72)
    s1, s2, hP, dP = -0.15098880573383545, -0.11714793160325841, 0.4648761481729118, 0.7712689584186182
    analyze_orbit("Type P", [s1 + dP / 2, s1 - dP / 2, s2], [0.0, 0.0, 0.0], 4 * hP)

    sR, wR, hR, dR = -0.12410407025581049, 0.6585461318866920, 0.26264231545928094, 0.32147120302489986
    analyze_orbit("Type R", [sR + dR, sR - dR / 2, sR - dR / 2], [0.0, wR, -wR], 6 * hR)


if __name__ == "__main__":
    main()
