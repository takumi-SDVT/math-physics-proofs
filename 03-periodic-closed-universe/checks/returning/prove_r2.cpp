// prove_r2.cpp
// Independent, self-contained, computer-assisted proof of Theorem R2
// using IEEE-754 SSE2 directed-rounding interval arithmetic (FE_UPWARD).
//
// Compile:
//   g++ -O3 -std=c++17 -Wall -Wextra -frounding-math -fno-fast-math -ffp-contract=off -msse2 -mfpmath=sse prove_r2.cpp -o prove_r2
//
// Run:
//   ./prove_r2

#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

// GCC uses -frounding-math -ffp-contract=off and asm volatile SSE2 instructions
// rather than #pragma STDC FENV_ACCESS (which GCC ignores with a warning).

// ============================================================================
// PART 1: Hardware-directed IEEE-754 SSE2 Interval Arithmetic (FE_UPWARD)
// ============================================================================
// All rigorous verification runs with MXCSR rounding mode locked to FE_UPWARD.
// Every arithmetic operation uses inline SSE2 instructions marked `asm volatile`
// so the compiler cannot constant-fold, reassociate, fuse into FMA, or reorder
// across rounding-mode boundaries. Zero libm transcendental functions are used
// in the rigorous verification phase.

static inline double add_up(double a, double b) {
    double r;
    asm volatile("addsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
    return r;
}
static inline double sub_up(double a, double b) {
    double r;
    asm volatile("subsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
    return r;
}
static inline double mul_up(double a, double b) {
    double r;
    asm volatile("mulsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
    return r;
}
static inline double div_up(double a, double b) {
    double r;
    asm volatile("divsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
    return r;
}
static inline double sqrt_up(double a) {
    double r;
    asm volatile("sqrtsd %1, %0" : "=x"(r) : "x"(a));
    return r;
}

static inline double add_dn(double a, double b) { return -add_up(-a, -b); }
static inline double sub_dn(double a, double b) { return -sub_up(b, a); }
static inline double mul_dn(double a, double b) { return -mul_up(-a, b); }
static inline double div_dn(double a, double b) { return -div_up(-a, b); }

struct Iv {
    double lo;
    double hi;

    Iv() : lo(0.0), hi(0.0) {}
    explicit Iv(double x) : lo(x), hi(x) {}
    Iv(double l, double h) : lo(l), hi(h) {}

    bool ok() const {
        return std::isfinite(lo) && std::isfinite(hi) && lo <= hi;
    }
    double abs_max() const {
        return std::max(std::fabs(lo), std::fabs(hi));
    }
    double width_up() const {
        return sub_up(hi, lo);
    }
    double mid_in() const {
        double m = 0.5 * (lo + hi);
        if (m < lo) m = lo;
        if (m > hi) m = hi;
        assert(lo <= m && m <= hi);
        return m;
    }
};

static inline Iv operator-(const Iv& a) { return Iv(-a.hi, -a.lo); }

static inline Iv operator+(const Iv& a, const Iv& b) {
    return Iv(add_dn(a.lo, b.lo), add_up(a.hi, b.hi));
}
static inline Iv operator-(const Iv& a, const Iv& b) {
    return Iv(sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo));
}
static inline Iv operator*(const Iv& a, const Iv& b) {
    double d1 = mul_dn(a.lo, b.lo), d2 = mul_dn(a.lo, b.hi);
    double d3 = mul_dn(a.hi, b.lo), d4 = mul_dn(a.hi, b.hi);
    double u1 = mul_up(a.lo, b.lo), u2 = mul_up(a.lo, b.hi);
    double u3 = mul_up(a.hi, b.lo), u4 = mul_up(a.hi, b.hi);
    return Iv(std::min(std::min(d1, d2), std::min(d3, d4)),
              std::max(std::max(u1, u2), std::max(u3, u4)));
}
static inline Iv operator/(const Iv& a, const Iv& b) {
    if (!(b.lo > 0.0 || b.hi < 0.0)) {
        return Iv(NAN, NAN);
    }
    double d1 = div_dn(a.lo, b.lo), d2 = div_dn(a.lo, b.hi);
    double d3 = div_dn(a.hi, b.lo), d4 = div_dn(a.hi, b.hi);
    double u1 = div_up(a.lo, b.lo), u2 = div_up(a.lo, b.hi);
    double u3 = div_up(a.hi, b.lo), u4 = div_up(a.hi, b.hi);
    return Iv(std::min(std::min(d1, d2), std::min(d3, d4)),
              std::max(std::max(u1, u2), std::max(u3, u4)));
}
static inline Iv operator*(double c, const Iv& a) { return Iv(c) * a; }
static inline Iv operator*(const Iv& a, double c) { return a * Iv(c); }
static inline Iv operator/(const Iv& a, double c) { return a / Iv(c); }

static inline Iv iv_sqr(const Iv& a) {
    if (a.lo >= 0.0) return Iv(mul_dn(a.lo, a.lo), mul_up(a.hi, a.hi));
    if (a.hi <= 0.0) return Iv(mul_dn(a.hi, a.hi), mul_up(a.lo, a.lo));
    return Iv(0.0, std::max(mul_up(a.lo, a.lo), mul_up(a.hi, a.hi)));
}

static inline Iv iv_hull(const Iv& a, const Iv& b) {
    return Iv(std::min(a.lo, b.lo), std::max(a.hi, b.hi));
}

static inline bool iv_intersect(const Iv& a, const Iv& b, Iv& out) {
    double l = std::max(a.lo, b.lo);
    double h = std::min(a.hi, b.hi);
    if (!(std::isfinite(l) && std::isfinite(h) && l <= h)) return false;
    out = Iv(l, h);
    return true;
}

static inline bool iv_strict_subset(const Iv& a, const Iv& b) {
    return a.ok() && b.ok() && (b.lo < a.lo) && (a.hi < b.hi);
}

static inline bool iv_subset(const Iv& a, const Iv& b) {
    return a.ok() && b.ok() && (b.lo <= a.lo) && (a.hi <= b.hi);
}

// Self-verified enclosure of sqrt(n) for an exact positive double n.
static Iv iv_sqrt_exact(double n) {
    assert(n > 0.0);
    double hi = sqrt_up(n);
    double lo = std::nextafter(hi, 0.0);
    while (mul_up(lo, lo) > n) {
        lo = std::nextafter(lo, 0.0);
    }
    while (mul_dn(hi, hi) < n) {
        hi = std::nextafter(hi, INFINITY);
    }
    // Self-verification: lo^2 <= n <= hi^2 strictly.
    if (!(lo > 0.0 && mul_up(lo, lo) <= n && mul_dn(hi, hi) >= n)) {
        std::cerr << "FATAL: iv_sqrt_exact failed for " << n << "\n";
        std::exit(1);
    }
    return Iv(lo, hi);
}

// Self-verified enclosure of arctan(1/m) for integer m >= 2 via alternating series.
static Iv iv_atan_inv_int(int m, int N) {
    Iv x = Iv(1.0) / Iv(double(m));
    Iv x2 = iv_sqr(x);
    Iv sum(0.0);
    Iv p = x;
    for (int k = 0; k < N; ++k) {
        Iv term = p / Iv(double(2 * k + 1));
        if (k % 2 == 0) sum = sum + term;
        else sum = sum - term;
        p = p * x2;
    }
    // By Leibniz's alternating series theorem, |remainder| <= x^(2N+1) / (2N+1).
    Iv rem_bound = p / Iv(double(2 * N + 1));
    double r = rem_bound.hi;
    Iv res = sum + Iv(-r, r);
    assert(res.ok());
    return res;
}

// Self-verified enclosure of pi via Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239).
static Iv iv_pi() {
    Iv a5 = iv_atan_inv_int(5, 16);
    Iv a239 = iv_atan_inv_int(239, 6);
    Iv res = Iv(16.0) * a5 - Iv(4.0) * a239;
    assert(res.ok());
    return res;
}

// Point evaluation of phi1(z) = (e^z - 1)/z = sum_{n=0}^{infty} z^n / (n+1)!
// using Horner's method + geometric tail bound.
static Iv iv_phi1_pt(double z) {
    const int N = 32;
    double M = std::fabs(z);
    assert(M < 12.0);
    // Horner form: 1 + (z/2)*(1 + (z/3)*(...*(1 + z/N)...))
    Iv zv(z);
    Iv acc(1.0);
    for (int k = N; k >= 2; --k) {
        acc = Iv(1.0) + (zv / Iv(double(k))) * acc;
    }
    // Remainder: sum_{n=N}^{infty} M^n / (n+1)! <= (M^N / (N+1)!) / (1 - M/(N+2))
    double term = 1.0;
    for (int k = 1; k <= N; ++k) {
        term = mul_up(term, M);
        term = div_up(term, double(k + 1));
    }
    double ratio = div_up(M, double(N + 2));
    double denom_dn = sub_dn(1.0, ratio);
    assert(denom_dn > 0.0);
    double rem = div_up(term, denom_dn);
    Iv res = acc + Iv(-rem, rem);
    assert(res.ok());
    return res;
}

// Since phi1(z) = int_0^1 e^{t z} dt is strictly increasing for all real z,
// its exact image on [z.lo, z.hi] is [phi1(z.lo), phi1(z.hi)].
static Iv iv_phi1(const Iv& z) {
    assert(z.ok());
    Iv lo_iv = iv_phi1_pt(z.lo);
    Iv hi_iv = iv_phi1_pt(z.hi);
    Iv res(lo_iv.lo, hi_iv.hi);
    assert(res.ok());
    return res;
}

// Point evaluation of phi1'(z) = sum_{n=0}^{infty} ((n+1)/(n+2)!) z^n.
static Iv iv_phi1_prime_pt(double z) {
    const int N = 32;
    double M = std::fabs(z);
    assert(M < 12.0);
    // Compute sum_{n=0}^{N-1} ((n+1)/(n+2)!) z^n using exact iterative term t_n = z^n / (n+1)!:
    // term_n = (n+1)/(n+2) * (z^n / (n+1)!)
    Iv zv(z);
    Iv sum(0.0);
    Iv zn_over_fact(1.0); // z^0 / 1!
    for (int n = 0; n < N; ++n) {
        Iv coeff = Iv(double(n + 1)) / Iv(double(n + 2));
        sum = sum + coeff * zn_over_fact;
        zn_over_fact = (zn_over_fact * zv) / Iv(double(n + 2));
    }
    // Tail: sum_{n=N}^{infty} ((n+1)/(n+2)!) M^n <= sum_{n=N}^{infty} M^n / (n+1)!
    double term = 1.0;
    for (int k = 1; k <= N; ++k) {
        term = mul_up(term, M);
        term = div_up(term, double(k + 1));
    }
    double ratio = div_up(M, double(N + 2));
    double denom_dn = sub_dn(1.0, ratio);
    assert(denom_dn > 0.0);
    double rem = div_up(term, denom_dn);
    Iv res = sum + Iv(-rem, rem);
    assert(res.ok());
    return res;
}

// Since phi1'(z) = int_0^1 t e^{t z} dt is strictly increasing for all real z,
// its exact image on [z.lo, z.hi] is [phi1'(z.lo), phi1'(z.hi)].
static Iv iv_phi1_prime(const Iv& z) {
    assert(z.ok());
    Iv lo_iv = iv_phi1_prime_pt(z.lo);
    Iv hi_iv = iv_phi1_prime_pt(z.hi);
    Iv res(lo_iv.lo, hi_iv.hi);
    assert(res.ok());
    return res;
}

// Certified exp(z) = 1 + z * phi1(z), evaluated at endpoints since exp is strictly increasing.
static Iv iv_exp_pt(double z) {
    Iv res = Iv(1.0) + Iv(z) * iv_phi1_pt(z);
    assert(res.ok());
    return res;
}
static Iv iv_exp(const Iv& z) {
    assert(z.ok());
    Iv res(iv_exp_pt(z.lo).lo, iv_exp_pt(z.hi).hi);
    assert(res.ok());
    return res;
}

// ============================================================================
// PART 2: The Polynomialized Bianchi IX + Scalar Field ODE System
// ============================================================================
// State u in R^12:
//   u[0..2] = X_1, X_2, X_3
//   u[3..5] = V_1, V_2, V_3  (= X_1', X_2', X_3')
//   u[6..11] = E_1, ..., E_6
// Forms f_m (m = 0..5):
//   f_0 = ( 2, -2, -2)
//   f_1 = (-2,  2, -2)
//   f_2 = (-2, -2,  2)
//   f_3 = (-2,  0,  0)
//   f_4 = ( 0, -2,  0)
//   f_5 = ( 0,  0, -2)

enum class Mode { P, R };

static constexpr int DIM = 12;
static constexpr int TAYLOR_K = 12; // Degree 11 Taylor polynomial + order 12 Lagrange remainder

using Vec12 = std::array<Iv, DIM>;
using Vec3 = std::array<Iv, 3>;
using Mat3 = std::array<std::array<Iv, 3>, 3>;

static inline std::array<Iv, 6> apply_F_forms(const Iv& a0, const Iv& a1, const Iv& a2) {
    return {
        Iv(2.0) * (a0 - a1 - a2),
        Iv(2.0) * (a1 - a2 - a0),
        Iv(2.0) * (a2 - a0 - a1),
        Iv(-2.0) * a0,
        Iv(-2.0) * a1,
        Iv(-2.0) * a2
    };
}

// ODE RHS: u' = F(u, d)
static Vec12 ode_rhs(const Vec12& u, const Iv& d) {
    Vec12 du;
    Iv S = u[3] + u[4] + u[5];
    du[0] = u[3];
    du[1] = u[4];
    du[2] = u[5];
    du[3] = -(d * S * u[3]) - Iv(2.0) * (u[6] - u[7] - u[8]) - Iv(4.0) * u[9];
    du[4] = -(d * S * u[4]) - Iv(2.0) * (u[7] - u[8] - u[6]) - Iv(4.0) * u[10];
    du[5] = -(d * S * u[5]) - Iv(2.0) * (u[8] - u[6] - u[7]) - Iv(4.0) * u[11];
    auto L = apply_F_forms(u[3], u[4], u[5]);
    for (int m = 0; m < 6; ++m) {
        du[6 + m] = L[m] * (Iv(1.0) + d * u[6 + m]);
    }
    return du;
}

// Linear variational ODE RHS: w' = D_u F(u, d) w + delta_d * dF/dd(u, d)
static Vec12 var_rhs(const Vec12& u, const Vec12& w, const Iv& d, double delta_d) {
    Vec12 dw;
    Iv S = u[3] + u[4] + u[5];
    Iv dS = w[3] + w[4] + w[5];
    dw[0] = w[3];
    dw[1] = w[4];
    dw[2] = w[5];

    Iv dd(delta_d);
    for (int i = 0; i < 3; ++i) {
        int j = (i + 1) % 3;
        int k = (i + 2) % 3;
        Iv term_v = -(d * (dS * u[3 + i] + S * w[3 + i]));
        if (delta_d != 0.0) {
            term_v = term_v - dd * (S * u[3 + i]);
        }
        dw[3 + i] = term_v - Iv(2.0) * (w[6 + i] - w[6 + j] - w[6 + k]) - Iv(4.0) * w[9 + i];
    }

    auto L = apply_F_forms(u[3], u[4], u[5]);
    auto dL = apply_F_forms(w[3], w[4], w[5]);
    for (int m = 0; m < 6; ++m) {
        Iv t = dL[m] * (Iv(1.0) + d * u[6 + m]) + L[m] * (d * w[6 + m]);
        if (delta_d != 0.0) {
            t = t + dd * (L[m] * u[6 + m]);
        }
        dw[6 + m] = t;
    }
    return dw;
}

// Initial state u(0) and its partial derivatives du/dp1, du/dp2, du/dd
struct InitData {
    Vec12 u0;
    Vec12 dp1;
    Vec12 dp2;
    Vec12 dd;
};

static InitData make_init_data(Mode mode, const Iv& p1, const Iv& p2, const Iv& d, const Iv& omega) {
    InitData id;
    for (int i = 0; i < DIM; ++i) {
        id.u0[i] = Iv(0.0);
        id.dp1[i] = Iv(0.0);
        id.dp2[i] = Iv(0.0);
        id.dd[i] = Iv(0.0);
    }
    if (mode == Mode::P) {
        id.u0[0] = p1 + Iv(0.5);
        id.u0[1] = p1 - Iv(0.5);
        id.u0[2] = p2;
        id.dp1[0] = Iv(1.0); id.dp1[1] = Iv(1.0);
        id.dp2[2] = Iv(1.0);
    } else {
        id.u0[0] = p1 + Iv(1.0);
        id.u0[1] = p1 - Iv(0.5);
        id.u0[2] = p1 - Iv(0.5);
        id.u0[4] = omega * p2;
        id.u0[5] = -(omega * p2);
        id.dp1[0] = Iv(1.0); id.dp1[1] = Iv(1.0); id.dp1[2] = Iv(1.0);
        id.dp2[4] = omega;   id.dp2[5] = -omega;
    }
    auto a = apply_F_forms(id.u0[0], id.u0[1], id.u0[2]);
    auto da_p1 = apply_F_forms(id.dp1[0], id.dp1[1], id.dp1[2]);
    auto da_p2 = apply_F_forms(id.dp2[0], id.dp2[1], id.dp2[2]);
    for (int m = 0; m < 6; ++m) {
        Iv z = d * a[m];
        Iv ph1 = iv_phi1(z);
        Iv ph1p = iv_phi1_prime(z);
        id.u0[6 + m] = a[m] * ph1;
        // 1 + d * E_m(0) = e^{d a_m}; use intersection of 1 + d*E_m and iv_exp(z) for max sharpness
        Iv ez1 = Iv(1.0) + d * id.u0[6 + m];
        Iv ez2 = iv_exp(z);
        Iv ez;
        bool ok_ez = iv_intersect(ez1, ez2, ez);
        assert(ok_ez); (void)ok_ez;
        id.dp1[6 + m] = da_p1[m] * ez;
        id.dp2[6 + m] = da_p2[m] * ez;
        id.dd[6 + m] = iv_sqr(a[m]) * ph1p;
    }
    return id;
}

// Shooting projection G = P(u) = (X_1 - X_2, V_1 + V_2, V_3)
static inline Vec3 project_G(const Vec12& u) {
    return { u[0] - u[1], u[3] + u[4], u[5] };
}

// Evaluate C(0) and its gradient wrt (p1, p2, d) at (p1, p2, d)
static void eval_C0_and_grad(Mode mode, const Iv& p1, const Iv& p2, const Iv& d, const Iv& omega,
                             Iv& C0, Iv& dC_dp1, Iv& dC_dp2, Iv& dC_dd) {
    InitData id = make_init_data(mode, p1, p2, d, omega);
    Iv sumE_345 = id.u0[9] + id.u0[10] + id.u0[11];
    Iv sumE_012 = id.u0[6] + id.u0[7] + id.u0[8];
    Iv Q = Iv(2.0) * sumE_345 - sumE_012;

    Iv dQ_p1 = Iv(2.0) * (id.dp1[9] + id.dp1[10] + id.dp1[11]) - (id.dp1[6] + id.dp1[7] + id.dp1[8]);
    Iv dQ_p2 = Iv(2.0) * (id.dp2[9] + id.dp2[10] + id.dp2[11]) - (id.dp2[6] + id.dp2[7] + id.dp2[8]);
    Iv dQ_d  = Iv(2.0) * (id.dd[9]  + id.dd[10]  + id.dd[11])  - (id.dd[6]  + id.dd[7]  + id.dd[8]);

    if (mode == Mode::P) {
        C0 = Iv(1.0) + d * Q;
        dC_dp1 = d * dQ_p1;
        dC_dp2 = d * dQ_p2;
        dC_dd  = Q + d * dQ_d;
    } else {
        // For R: S(0) = 0, sum V_i(0)^2 = 16 p2^2, so (d^2/2)(S^2 - sum V^2) = -8 d^2 p2^2.
        Iv d2 = iv_sqr(d);
        Iv p2_2 = iv_sqr(p2);
        C0 = Iv(1.0) + d * Q - Iv(8.0) * d2 * p2_2;
        dC_dp1 = d * dQ_p1;
        dC_dp2 = d * dQ_p2 - Iv(16.0) * d2 * p2;
        dC_dd  = Q + d * dQ_d - Iv(16.0) * d * p2_2;
    }
}

// Sharp enclosure of C(0) on a box (p1, p2, d) using intersection of direct & MVF
static Iv enclose_C0_sharp(Mode mode, const Iv& p1, const Iv& p2, const Iv& d, const Iv& omega) {
    Iv C_dir, g1, g2, gd;
    eval_C0_and_grad(mode, p1, p2, d, omega, C_dir, g1, g2, gd);
    double p1m = p1.mid_in(), p2m = p2.mid_in(), dm = d.mid_in();
    Iv C_mid, dummy1, dummy2, dummyd;
    eval_C0_and_grad(mode, Iv(p1m), Iv(p2m), Iv(dm), omega, C_mid, dummy1, dummy2, dummyd);
    Iv C_mvf = C_mid + g1 * (p1 - Iv(p1m)) + g2 * (p2 - Iv(p2m)) + gd * (d - Iv(dm));
    Iv res;
    bool ok_c = iv_intersect(C_dir, C_mvf, res);
    assert(ok_c); (void)ok_c;
    return res;
}

// ============================================================================
// PART 3: Validated Taylor Integrator with Picard Enclosure & MVF Wrapping Control
// ============================================================================

static bool vec_ok(const Vec12& v) {
    for (int i = 0; i < DIM; ++i) if (!v[i].ok()) return false;
    return true;
}

static bool vec_strict_subset(const Vec12& a, const Vec12& b) {
    for (int i = 0; i < DIM; ++i) if (!iv_strict_subset(a[i], b[i])) return false;
    return true;
}

// Picard rough enclosure for u' = F(u, d) on time interval dt_hull (must contain 0).
static bool picard_u(const Vec12& u0, const Iv& d, const Iv& dt_hull, Vec12& W) {
    Vec12 f0 = ode_rhs(u0, d);
    if (!vec_ok(f0)) return false;
    const double eps = 1e-13;
    for (int i = 0; i < DIM; ++i) {
        Iv rough = u0[i] + dt_hull * f0[i];
        if (!rough.ok()) return false;
        double c = rough.mid_in();
        double rad = add_up(mul_up(1.5, add_up(sub_up(rough.hi, c), sub_up(c, rough.lo))), eps);
        W[i] = Iv(sub_dn(c, rad), add_up(c, rad));
    }
    for (int iter = 0; iter < 25; ++iter) {
        Vec12 fw = ode_rhs(W, d);
        if (!vec_ok(fw)) return false;
        Vec12 Y;
        for (int i = 0; i < DIM; ++i) Y[i] = u0[i] + dt_hull * fw[i];
        if (!vec_ok(Y)) return false;
        if (vec_strict_subset(Y, W)) return true;
        // Inflate failing components
        for (int i = 0; i < DIM; ++i) {
            if (!iv_strict_subset(Y[i], W[i])) {
                Iv h = iv_hull(W[i], Y[i]);
                double c = h.mid_in();
                double rad = add_up(mul_up(1.5, std::max(sub_up(h.hi, c), sub_up(c, h.lo))), eps);
                W[i] = Iv(sub_dn(c, rad), add_up(c, rad));
            }
        }
    }
    return false;
}

// Picard rough enclosure for variational equation w' = D_u F(u, d) w + delta_d dF/dd
// given already-certified rough enclosure Wu for u.
static bool picard_var(const Vec12& Wu, const Vec12& w0, const Iv& d, double delta_d,
                       const Iv& dt_hull, Vec12& Ww) {
    Vec12 f0 = var_rhs(Wu, w0, d, delta_d);
    if (!vec_ok(f0)) return false;
    const double eps = 1e-13;
    for (int i = 0; i < DIM; ++i) {
        Iv rough = w0[i] + dt_hull * f0[i];
        if (!rough.ok()) return false;
        double c = rough.mid_in();
        double rad = add_up(mul_up(1.5, add_up(sub_up(rough.hi, c), sub_up(c, rough.lo))), eps);
        Ww[i] = Iv(sub_dn(c, rad), add_up(c, rad));
    }
    for (int iter = 0; iter < 25; ++iter) {
        Vec12 fw = var_rhs(Wu, Ww, d, delta_d);
        if (!vec_ok(fw)) return false;
        Vec12 Y;
        for (int i = 0; i < DIM; ++i) Y[i] = w0[i] + dt_hull * fw[i];
        if (!vec_ok(Y)) return false;
        if (vec_strict_subset(Y, Ww)) return true;
        for (int i = 0; i < DIM; ++i) {
            if (!iv_strict_subset(Y[i], Ww[i])) {
                Iv h = iv_hull(Ww[i], Y[i]);
                double c = h.mid_in();
                double rad = add_up(mul_up(1.5, std::max(sub_up(h.hi, c), sub_up(c, h.lo))), eps);
                Ww[i] = Iv(sub_dn(c, rad), add_up(c, rad));
            }
        }
    }
    return false;
}

// Compute Taylor jets u^[0..order] for u' = F(u, d)
static void taylor_jet_u(const Vec12& u0, const Iv& d, int order,
                         std::array<Vec12, TAYLOR_K + 1>& U) {
    U[0] = u0;
    std::array<Iv, TAYLOR_K + 1> S;
    std::array<std::array<Iv, 6>, TAYLOR_K + 1> L;
    for (int k = 0; k < order; ++k) {
        const Vec12& uk = U[k];
        S[k] = uk[3] + uk[4] + uk[5];
        L[k] = apply_F_forms(uk[3], uk[4], uk[5]);
        Iv inv_kp1 = Iv(1.0) / Iv(double(k + 1));

        U[k + 1][0] = uk[3] * inv_kp1;
        U[k + 1][1] = uk[4] * inv_kp1;
        U[k + 1][2] = uk[5] * inv_kp1;

        for (int i = 0; i < 3; ++i) {
            int j = (i + 1) % 3;
            int l = (i + 2) % 3;
            Iv conv(0.0);
            for (int r = 0; r <= k; ++r) {
                conv = conv + S[r] * U[k - r][3 + i];
            }
            Iv rhs = -(d * conv) - Iv(2.0) * (uk[6 + i] - uk[6 + j] - uk[6 + l]) - Iv(4.0) * uk[9 + i];
            U[k + 1][3 + i] = rhs * inv_kp1;
        }
        for (int m = 0; m < 6; ++m) {
            Iv conv(0.0);
            for (int r = 0; r <= k; ++r) {
                conv = conv + L[r][m] * U[k - r][6 + m];
            }
            Iv rhs = L[k][m] + d * conv;
            U[k + 1][6 + m] = rhs * inv_kp1;
        }
    }
}

// Compute Taylor jets w^[0..order] for variational ODE given already computed u^[0..order]
static void taylor_jet_var(const std::array<Vec12, TAYLOR_K + 1>& U, const Vec12& w0,
                           const Iv& d, double delta_d, int order,
                           std::array<Vec12, TAYLOR_K + 1>& W) {
    W[0] = w0;
    std::array<Iv, TAYLOR_K + 1> S, dS;
    std::array<std::array<Iv, 6>, TAYLOR_K + 1> L, dL;
    Iv dd(delta_d);
    for (int k = 0; k < order; ++k) {
        const Vec12& uk = U[k];
        const Vec12& wk = W[k];
        S[k] = uk[3] + uk[4] + uk[5];
        dS[k] = wk[3] + wk[4] + wk[5];
        L[k] = apply_F_forms(uk[3], uk[4], uk[5]);
        dL[k] = apply_F_forms(wk[3], wk[4], wk[5]);
        Iv inv_kp1 = Iv(1.0) / Iv(double(k + 1));

        W[k + 1][0] = wk[3] * inv_kp1;
        W[k + 1][1] = wk[4] * inv_kp1;
        W[k + 1][2] = wk[5] * inv_kp1;

        for (int i = 0; i < 3; ++i) {
            int j = (i + 1) % 3;
            int l = (i + 2) % 3;
            Iv conv_var(0.0);
            Iv conv_sv(0.0);
            for (int r = 0; r <= k; ++r) {
                conv_var = conv_var + dS[r] * U[k - r][3 + i] + S[r] * W[k - r][3 + i];
                if (delta_d != 0.0) {
                    conv_sv = conv_sv + S[r] * U[k - r][3 + i];
                }
            }
            Iv rhs = -(d * conv_var) - Iv(2.0) * (wk[6 + i] - wk[6 + j] - wk[6 + l]) - Iv(4.0) * wk[9 + i];
            if (delta_d != 0.0) {
                rhs = rhs - dd * conv_sv;
            }
            W[k + 1][3 + i] = rhs * inv_kp1;
        }
        for (int m = 0; m < 6; ++m) {
            Iv conv_var(0.0);
            Iv conv_le(0.0);
            for (int r = 0; r <= k; ++r) {
                conv_var = conv_var + dL[r][m] * U[k - r][6 + m] + L[r][m] * W[k - r][6 + m];
                if (delta_d != 0.0) {
                    conv_le = conv_le + L[r][m] * U[k - r][6 + m];
                }
            }
            Iv rhs = dL[k][m] + d * conv_var;
            if (delta_d != 0.0) {
                rhs = rhs + dd * conv_le;
            }
            W[k + 1][6 + m] = rhs * inv_kp1;
        }
    }
}

// Horner evaluation of sum_{k=0}^{K-1} C[k] * dt^k + Rem[K] * dt^K
static Vec12 eval_taylor_horner(const std::array<Vec12, TAYLOR_K + 1>& C,
                                const Vec12& remK, const Iv& dt) {
    Vec12 acc = remK;
    for (int k = TAYLOR_K - 1; k >= 0; --k) {
        for (int i = 0; i < DIM; ++i) {
            acc[i] = C[k][i] + dt * acc[i];
        }
    }
    return acc;
}

// Single rigorous Taylor step for u alone.
static bool step_u(Vec12& u, const Iv& d, const Iv& dt, Vec12& Wu_out) {
    Iv dt_hull = iv_hull(Iv(0.0), dt);
    if (!picard_u(u, d, dt_hull, Wu_out)) return false;
    std::array<Vec12, TAYLOR_K + 1> U, U_rem;
    taylor_jet_u(u, d, TAYLOR_K - 1, U);
    taylor_jet_u(Wu_out, d, TAYLOR_K, U_rem);
    u = eval_taylor_horner(U, U_rem[TAYLOR_K], dt);
    return vec_ok(u);
}

// Single rigorous Taylor step for u + Nvar variational vectors.
template <int Nvar>
static bool step_u_and_vars(Vec12& u, std::array<Vec12, Nvar>& ws,
                            const std::array<double, Nvar>& delta_ds,
                            const Iv& d, const Iv& dt, Vec12& Wu_out) {
    Iv dt_hull = iv_hull(Iv(0.0), dt);
    if (!picard_u(u, d, dt_hull, Wu_out)) return false;
    std::array<Vec12, Nvar> Ww_out;
    for (int v = 0; v < Nvar; ++v) {
        if (!picard_var(Wu_out, ws[v], d, delta_ds[v], dt_hull, Ww_out[v])) return false;
    }
    std::array<Vec12, TAYLOR_K + 1> U, U_rem;
    taylor_jet_u(u, d, TAYLOR_K - 1, U);
    taylor_jet_u(Wu_out, d, TAYLOR_K, U_rem);
    Vec12 u_next = eval_taylor_horner(U, U_rem[TAYLOR_K], dt);
    if (!vec_ok(u_next)) return false;

    std::array<Vec12, Nvar> ws_next;
    for (int v = 0; v < Nvar; ++v) {
        std::array<Vec12, TAYLOR_K + 1> W, W_rem;
        taylor_jet_var(U, ws[v], d, delta_ds[v], TAYLOR_K - 1, W);
        taylor_jet_var(U_rem, Ww_out[v], d, delta_ds[v], TAYLOR_K, W_rem);
        ws_next[v] = eval_taylor_horner(W, W_rem[TAYLOR_K], dt);
        if (!vec_ok(ws_next[v])) return false;
    }
    u = u_next;
    ws = ws_next;
    return true;
}

// Build time grid 0 = t_0 < t_1 < ... < t_N = t_end with N steps, returning exact interval step sizes.
static std::vector<Iv> make_time_steps(double t_end, int nsteps) {
    std::vector<double> ts(nsteps + 1);
    ts[0] = 0.0;
    for (int k = 1; k < nsteps; ++k) {
        // Note: any double grid with 0 = t_0 < t_1 < ... < t_N = t_end is valid!
        ts[k] = (t_end * double(k)) / double(nsteps);
    }
    ts[nsteps] = t_end;
    std::vector<Iv> dts(nsteps);
    for (int k = 0; k < nsteps; ++k) {
        dts[k] = Iv(sub_dn(ts[k + 1], ts[k]), sub_up(ts[k + 1], ts[k]));
        assert(dts[k].lo > 0.0 && dts[k].ok());
    }
    return dts;
}

// ============================================================================
// PART 4: Certificate Data Structures & Full Independent Verifier (FE_UPWARD)
// ============================================================================

struct SegmentCert {
    double d_lo;
    double d_hi;
    double d_m;                   // explicit expansion point in [d_lo, d_hi]
    std::array<double, 3> y0;     // value at d_m
    std::array<double, 3> y1;     // slope dy/dd
    std::array<double, 3> r;      // Krawczyk box radii around y*(d) = y0 + y1*(d - d_m)
    std::array<std::array<double, 3>, 3> A; // approximate inverse of DG
    int nsteps;
};

struct JunctionCert {
    double d_pt;
    std::array<double, 3> y0;
    std::array<double, 3> r;
    std::array<std::array<double, 3>, 3> A;
    int nsteps;
};

struct SegmentVerifyResult {
    bool ok = false;
    double max_q = 1.0;
    Vec3 K_tight;          // tight proven offset y(d) - y*(d) in K_tight subset int([-r, r])
    double C0_lo = -1.0;
    double Cmin_tau_lo = -1.0; // lower bound on min_{tau in R} C(tau; d)
    double h_lo = -1.0;
    bool minimal_period_ok = false;
    std::string err;
};

// Verify a single interval segment [d_lo, d_hi] with Krawczyk + C > 0 + minimal period.
static SegmentVerifyResult verify_segment(Mode mode, const SegmentCert& seg, const Iv& omega) {
    SegmentVerifyResult res;
    if (std::fegetround() != FE_UPWARD) { res.err = "Rounding mode not FE_UPWARD"; return res; }
    if (!(seg.d_lo < seg.d_hi && seg.d_lo <= seg.d_m && seg.d_m <= seg.d_hi)) {
        res.err = "Invalid d interval or d_m"; return res;
    }

    double d_m = seg.d_m;
    Iv d_I(seg.d_lo, seg.d_hi);
    Iv delta_I = d_I - Iv(d_m);
    if (!delta_I.ok()) { res.err = "Invalid delta_I"; return res; }

    Iv y0_iv[3] = { Iv(seg.y0[0]), Iv(seg.y0[1]), Iv(seg.y0[2]) };
    Iv y1_iv[3] = { Iv(seg.y1[0]), Iv(seg.y1[1]), Iv(seg.y1[2]) };
    for (int i = 0; i < 3; ++i) {
        if (!(seg.r[i] > 0.0 && std::isfinite(seg.r[i]))) {
            res.err = "Invalid radius"; return res;
        }
    }

    // Check h > 0 on the entire box Z_hull
    Iv h_lin_I = y0_iv[2] + y1_iv[2] * delta_I;
    Iv h_box = h_lin_I + Iv(-seg.r[2], seg.r[2]);
    if (!(h_box.lo > 0.0 && seg.y0[2] > 0.0)) {
        res.err = "h_box not strictly positive"; return res;
    }
    res.h_lo = h_box.lo;

    auto dts = make_time_steps(seg.y0[2], seg.nsteps);

    // ------------------------------------------------------------------------
    // STEP A: Enclose G(y*(d); d) for ALL d in [d_lo, d_hi] via MVF in d
    // ------------------------------------------------------------------------
    // Integrate midpoint trajectory u_mid(tau) = u(tau; p0, d_m) AND
    // box trajectory u(tau; p*(I), I) together with directional derivative W = d/dd u(tau; p*(d), d).
    InitData id_mid = make_init_data(mode, y0_iv[0], y0_iv[1], Iv(d_m), omega);
    Vec12 u_mid = id_mid.u0;
    std::vector<Vec12> u_mid_hist(seg.nsteps + 1);
    u_mid_hist[0] = u_mid;
    for (int s = 0; s < seg.nsteps; ++s) {
        Vec12 Wu_m;
        if (!step_u(u_mid, Iv(d_m), dts[s], Wu_m)) {
            res.err = "Step A midpoint ODE step failed"; return res;
        }
        u_mid_hist[s + 1] = u_mid;
    }
    Vec3 g0 = project_G(u_mid);

    Iv p1_lin_I = y0_iv[0] + y1_iv[0] * delta_I;
    Iv p2_lin_I = y0_iv[1] + y1_iv[1] * delta_I;
    InitData id_lin = make_init_data(mode, p1_lin_I, p2_lin_I, d_I, omega);
    Vec12 u_lin = id_lin.u0;
    std::array<Vec12, 1> W_lin;
    for (int i = 0; i < DIM; ++i) {
        W_lin[0][i] = id_lin.dp1[i] * y1_iv[0] + id_lin.dp2[i] * y1_iv[1] + id_lin.dd[i];
    }
    const std::array<double, 1> dd_one = { 1.0 };

    for (int s = 0; s < seg.nsteps; ++s) {
        Vec12 Wu_tmp;
        if (!step_u_and_vars<1>(u_lin, W_lin, dd_one, d_I, dts[s], Wu_tmp)) {
            res.err = "Step A variational ODE step failed"; return res;
        }
        // Intersect u_lin with 1D MVF: u_mid(t_{s+1}) + W_lin * delta_I
        for (int i = 0; i < DIM; ++i) {
            Iv mvf = u_mid_hist[s + 1][i] + W_lin[0][i] * delta_I;
            Iv inter;
            if (!iv_intersect(u_lin[i], mvf, inter)) {
                res.err = "Step A MVF intersection empty"; return res;
            }
            u_lin[i] = inter;
        }
    }
    // Final two-sided step from h0 to h*(I) = h0 + y1[2] * delta_I
    Iv dh_lin = y1_iv[2] * delta_I;
    Vec12 u_lin_h = u_lin;
    std::array<Vec12, 1> W_lin_h = W_lin;
    {
        Vec12 Wu_tmp;
        if (!step_u_and_vars<1>(u_lin_h, W_lin_h, dd_one, d_I, dh_lin, Wu_tmp)) {
            res.err = "Step A final h-step failed"; return res;
        }
    }
    Vec12 fu_lin_h = ode_rhs(u_lin_h, d_I);
    Vec12 total_du_dd;
    for (int i = 0; i < DIM; ++i) {
        total_du_dd[i] = W_lin_h[0][i] + fu_lin_h[i] * y1_iv[2];
    }
    Vec3 g_prime = project_G(total_du_dd);
    Vec3 g_I;
    for (int i = 0; i < 3; ++i) {
        g_I[i] = g0[i] + g_prime[i] * delta_I;
        if (!g_I[i].ok()) { res.err = "Step A g_I invalid"; return res; }
    }

    // ------------------------------------------------------------------------
    // STEP B: Enclose DG(y; d) on Z_hull = (p1_box, p2_box, h_box) x d_I
    //         Also track U_max = max_{tau in [0, h]} (X1+X2+X3) and minimal period!
    // ------------------------------------------------------------------------
    Iv dp1_box = y1_iv[0] * delta_I + Iv(-seg.r[0], seg.r[0]);
    Iv dp2_box = y1_iv[1] * delta_I + Iv(-seg.r[1], seg.r[1]);
    Iv dh_box  = y1_iv[2] * delta_I + Iv(-seg.r[2], seg.r[2]);

    Iv p1_box = y0_iv[0] + dp1_box;
    Iv p2_box = y0_iv[1] + dp2_box;

    InitData id_box = make_init_data(mode, p1_box, p2_box, d_I, omega);
    Vec12 u_box = id_box.u0;
    std::array<Vec12, 3> vars_box = { id_box.dp1, id_box.dp2, id_box.dd };
    const std::array<double, 3> dd_three = { 0.0, 0.0, 1.0 };

    // Track U = X0 + X1 + X2 along [0, h] for rigorous lower bound on min_{tau in R} C(tau)
    Iv U0_box = id_box.u0[0] + id_box.u0[1] + id_box.u0[2];
    double U_max_hi = U0_box.hi;

    // Minimal period check:
    // For P: X0 - X1 > 0 on [0, t_s] and V0 - V1 < 0 on [t_s, h] => X0 > X1 on [0, h).
    // For R: additionally V1 - V2 > 0 on [0, t_s] and X1 - X2 > 0 on [t_s, h] => X0 > X1 > X2 on (0, h).
    int split_step = seg.nsteps / 2;
    bool per_ok = true;
    // Verify split time t_{split_step} lies strictly below h_box.lo so [t_split, h(d)] is valid
    double t_split_hi = 0.0;
    for (int s = 0; s < split_step; ++s) t_split_hi = add_up(t_split_hi, dts[s].hi);
    if (!(t_split_hi < h_box.lo)) per_ok = false;

    for (int s = 0; s < seg.nsteps; ++s) {
        Vec12 Wu_step;
        if (!step_u_and_vars<3>(u_box, vars_box, dd_three, d_I, dts[s], Wu_step)) {
            res.err = "Step B ODE step failed"; return res;
        }
        // Track U_max on this time step's Picard box Wu_step
        Iv U_step = Wu_step[0] + Wu_step[1] + Wu_step[2];
        U_max_hi = std::max(U_max_hi, U_step.hi);

        // Minimal period sign checks on Wu_step
        if (s < split_step) {
            if (!((Wu_step[0] - Wu_step[1]).lo > 0.0)) per_ok = false;
            if (mode == Mode::R && !((Wu_step[4] - Wu_step[5]).lo > 0.0)) per_ok = false;
        } else {
            if (!((Wu_step[3] - Wu_step[4]).hi < 0.0)) per_ok = false;
            if (mode == Mode::R && !((Wu_step[1] - Wu_step[2]).lo > 0.0)) per_ok = false;
        }

        // Intersect u_box with 3-parameter MVF around (p0, d_m)
        for (int i = 0; i < DIM; ++i) {
            Iv mvf = u_mid_hist[s + 1][i]
                   + vars_box[0][i] * dp1_box
                   + vars_box[1][i] * dp2_box
                   + vars_box[2][i] * delta_I;
            Iv inter;
            if (!iv_intersect(u_box[i], mvf, inter)) {
                res.err = "Step B MVF intersection empty"; return res;
            }
            u_box[i] = inter;
        }
    }
    // Final two-sided step from h0 to h_box = h0 + dh_box
    {
        Vec12 Wu_fin;
        if (!step_u_and_vars<3>(u_box, vars_box, dd_three, d_I, dh_box, Wu_fin)) {
            res.err = "Step B final h-step failed"; return res;
        }
        Iv U_fin = Wu_fin[0] + Wu_fin[1] + Wu_fin[2];
        U_max_hi = std::max(U_max_hi, U_fin.hi);
        if (!((Wu_fin[3] - Wu_fin[4]).hi < 0.0)) per_ok = false;
        if (mode == Mode::R && !((Wu_fin[1] - Wu_fin[2]).lo > 0.0)) per_ok = false;
    }
    res.minimal_period_ok = per_ok;

    // Assemble Jacobian enclosure M = DG(Z_hull; d_I)
    Vec3 col0 = project_G(vars_box[0]);
    Vec3 col1 = project_G(vars_box[1]);
    Vec12 fu_box = ode_rhs(u_box, d_I);
    Vec3 col2 = project_G(fu_box);

    Mat3 M;
    for (int i = 0; i < 3; ++i) {
        M[i][0] = col0[i];
        M[i][1] = col1[i];
        M[i][2] = col2[i];
    }

    // ------------------------------------------------------------------------
    // STEP C: Krawczyk Test: a + (I - A M) B_r subset int(B_r)
    // ------------------------------------------------------------------------
    Vec3 a;
    for (int i = 0; i < 3; ++i) {
        Iv s(0.0);
        for (int j = 0; j < 3; ++j) {
            s = s + Iv(seg.A[i][j]) * g_I[j];
        }
        a[i] = -s;
    }

    Mat3 E;
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            Iv s(0.0);
            for (int k = 0; k < 3; ++k) {
                s = s + Iv(seg.A[i][k]) * M[k][j];
            }
            E[i][j] = (i == j ? Iv(1.0) : Iv(0.0)) - s;
        }
    }

    double max_q = 0.0;
    Vec3 K;
    for (int i = 0; i < 3; ++i) {
        Iv eb(0.0);
        double row_sum_up = 0.0;
        for (int j = 0; j < 3; ++j) {
            double eabs = E[i][j].abs_max();
            row_sum_up = add_up(row_sum_up, mul_up(eabs, seg.r[j]));
            eb = eb + E[i][j] * Iv(-seg.r[j], seg.r[j]);
        }
        double qi = div_up(row_sum_up, seg.r[i]);
        max_q = std::max(max_q, qi);
        K[i] = a[i] + eb;
        if (!iv_strict_subset(K[i], Iv(-seg.r[i], seg.r[i]))) {
            res.err = "Krawczyk inclusion failed";
            res.max_q = max_q;
            return res;
        }
    }
    if (!(max_q < 1.0)) {
        res.err = "Contraction factor q >= 1";
        res.max_q = max_q;
        return res;
    }
    res.max_q = max_q;

    // Tighten proven offset box K_tight by iterating K_{m+1} = (a + E * K_m) intersect K_m.
    // Valid because every fixed point delta = y(d) - y*(d) in K_m satisfies
    // delta = -A G(y*(d);d) + (I - A DG(xi;d)) delta in a + E * K_m.
    Vec3 K_tight = K;
    for (int it = 0; it < 6; ++it) {
        Vec3 K_next;
        for (int i = 0; i < 3; ++i) {
            Iv s = a[i];
            for (int j = 0; j < 3; ++j) s = s + E[i][j] * K_tight[j];
            if (!iv_intersect(K_tight[i], s, K_next[i])) {
                res.err = "K_tight intersection unexpectedly empty"; return res;
            }
        }
        K_tight = K_next;
    }
    res.K_tight = K_tight;

    // ------------------------------------------------------------------------
    // STEP D: Rigorous positivity of C(0; d) and min_{tau in R} C(tau; d)
    // ------------------------------------------------------------------------
    // Subdivide d_I into 16 subintervals (purely algebraic, negligible cost)
    // using the tight proven enclosure y(d) in y*(d) + K_tight.
    const int nsub = 16;
    double C0_lo = INFINITY;
    double Cmin_tau_lo = INFINITY;
    double prev_s_hi = seg.d_lo;
    for (int sub = 0; sub < nsub; ++sub) {
        double s_lo = (sub == 0) ? seg.d_lo : add_dn(seg.d_lo, mul_dn(sub_dn(seg.d_hi, seg.d_lo), div_dn(double(sub), double(nsub))));
        double s_hi = (sub == nsub - 1) ? seg.d_hi : add_up(seg.d_lo, mul_up(sub_up(seg.d_hi, seg.d_lo), div_up(double(sub + 1), double(nsub))));
        if (s_hi < s_lo) s_hi = s_lo;
        assert(prev_s_hi >= s_lo);
        prev_s_hi = s_hi;
        // Ensure exact cover: sub-interval [s_lo, s_hi] with s_lo rounded down and s_hi rounded up
        // guarantees union covers [d_lo, d_hi].
        Iv d_sub(s_lo, s_hi);
        Iv dd_sub = d_sub - Iv(d_m);
        Iv p1_sub = y0_iv[0] + y1_iv[0] * dd_sub + K_tight[0];
        Iv p2_sub = y0_iv[1] + y1_iv[1] * dd_sub + K_tight[1];
        Iv C0_sub = enclose_C0_sharp(mode, p1_sub, p2_sub, d_sub, omega);
        if (!(C0_sub.ok() && C0_sub.lo > 0.0)) {
            res.err = "C(0) > 0 verification failed";
            res.C0_lo = C0_sub.lo;
            return res;
        }
        C0_lo = std::min(C0_lo, C0_sub.lo);

        // Compute U(0) on this tight sub-box for C(tau) = C(0) * exp(2 d (U(0) - U(tau)))
        Iv U0_sub = (mode == Mode::P) ? (Iv(2.0) * p1_sub + p2_sub) : (Iv(3.0) * p1_sub);
        // Since U(tau) <= U_max_hi on [0, h] (and hence on all of R by symmetry),
        // U(0) - U(tau) >= U0_sub.lo - U_max_hi.
        Iv exponent = Iv(2.0) * d_sub * Iv(sub_dn(U0_sub.lo, U_max_hi), sub_up(U0_sub.hi, U_max_hi));
        Iv factor = iv_exp(exponent);
        Iv Ctau_sub = C0_sub * factor;
        if (!(Ctau_sub.ok() && Ctau_sub.lo > 0.0)) {
            res.err = "C(tau) > 0 lower bound failed";
            return res;
        }
        Cmin_tau_lo = std::min(Cmin_tau_lo, Ctau_sub.lo);
    }

    res.C0_lo = C0_lo;
    res.Cmin_tau_lo = Cmin_tau_lo;
    res.ok = true;
    return res;
}

// Verify a point-Krawczyk junction box at exact d = d_pt, and check it lies inside
// the strict interior of both neighboring moving boxes Z_left(d_pt) and Z_right(d_pt).
static bool verify_junction(Mode mode, const JunctionCert& jc,
                            const SegmentCert& left, const SegmentCert& right,
                            const Iv& omega, double& max_q_out, std::string& err) {
    if (std::fegetround() != FE_UPWARD) { err = "Rounding mode not FE_UPWARD"; return false; }
    if (!(left.d_hi == jc.d_pt && right.d_lo == jc.d_pt)) {
        err = "Junction d_pt mismatch with neighbor endpoints"; return false;
    }
    for (int i = 0; i < 3; ++i) {
        if (!(jc.r[i] > 0.0 && std::isfinite(jc.r[i]))) {
            err = "Invalid junction radius"; return false;
        }
    }
    if (!(sub_dn(jc.y0[2], jc.r[2]) > 0.0)) {
        err = "Junction h box not strictly positive"; return false;
    }

    Iv d_iv(jc.d_pt);
    Iv y0[3] = { Iv(jc.y0[0]), Iv(jc.y0[1]), Iv(jc.y0[2]) };

    // 1. Check Z_junc subset int(Z_left(d_pt)) and Z_junc subset int(Z_right(d_pt))
    auto check_inside = [&](const SegmentCert& seg, const char* side) -> bool {
        double dm = seg.d_m;
        Iv dd = d_iv - Iv(dm);
        for (int i = 0; i < 3; ++i) {
            Iv c = Iv(seg.y0[i]) + Iv(seg.y1[i]) * dd;
            // Guaranteed inner subset of [c - r, c + r] for ALL real c in [c.lo, c.hi]:
            // [sub_up(c.hi, r), add_dn(c.lo, r)]
            double inner_lo = sub_up(c.hi, seg.r[i]);
            double inner_hi = add_dn(c.lo, seg.r[i]);
            Iv zj(sub_dn(jc.y0[i], jc.r[i]), add_up(jc.y0[i], jc.r[i]));
            if (!(inner_lo < zj.lo && zj.hi < inner_hi)) {
                std::ostringstream oss;
                oss << "Junction box not strictly inside " << side << " box in coord " << i;
                err = oss.str();
                return false;
            }
        }
        return true;
    };
    if (!check_inside(left, "left")) return false;
    if (!check_inside(right, "right")) return false;

    // 2. Run point-Krawczyk at d = d_pt on Z_junc
    auto dts = make_time_steps(jc.y0[2], jc.nsteps);

    // Midpoint G(y0; d_pt)
    InitData id_mid = make_init_data(mode, y0[0], y0[1], d_iv, omega);
    Vec12 u_mid = id_mid.u0;
    std::vector<Vec12> u_mid_hist(jc.nsteps + 1);
    u_mid_hist[0] = u_mid;
    for (int s = 0; s < jc.nsteps; ++s) {
        Vec12 Wu_m;
        if (!step_u(u_mid, d_iv, dts[s], Wu_m)) { err = "Junction midpoint ODE failed"; return false; }
        u_mid_hist[s + 1] = u_mid;
    }
    Vec3 g0 = project_G(u_mid);

    // Box Jacobian DG(Z_junc; d_pt)
    Iv dp1(-jc.r[0], jc.r[0]);
    Iv dp2(-jc.r[1], jc.r[1]);
    Iv dh(-jc.r[2], jc.r[2]);
    InitData id_box = make_init_data(mode, y0[0] + dp1, y0[1] + dp2, d_iv, omega);
    Vec12 u_box = id_box.u0;
    std::array<Vec12, 2> vars = { id_box.dp1, id_box.dp2 };
    const std::array<double, 2> dd_zero = { 0.0, 0.0 };

    for (int s = 0; s < jc.nsteps; ++s) {
        Vec12 Wu_s;
        if (!step_u_and_vars<2>(u_box, vars, dd_zero, d_iv, dts[s], Wu_s)) {
            err = "Junction box ODE failed"; return false;
        }
        for (int i = 0; i < DIM; ++i) {
            Iv mvf = u_mid_hist[s + 1][i] + vars[0][i] * dp1 + vars[1][i] * dp2;
            Iv inter;
            if (!iv_intersect(u_box[i], mvf, inter)) {
                err = "Junction MVF intersection empty"; return false;
            }
            u_box[i] = inter;
        }
    }
    {
        Vec12 Wu_f;
        if (!step_u_and_vars<2>(u_box, vars, dd_zero, d_iv, dh, Wu_f)) {
            err = "Junction final h-step failed"; return false;
        }
    }
    Vec3 c0 = project_G(vars[0]);
    Vec3 c1 = project_G(vars[1]);
    Vec3 c2 = project_G(ode_rhs(u_box, d_iv));
    Mat3 M;
    for (int i = 0; i < 3; ++i) { M[i][0] = c0[i]; M[i][1] = c1[i]; M[i][2] = c2[i]; }

    double junc_q = 0.0;
    for (int i = 0; i < 3; ++i) {
        Iv ai(0.0);
        Iv eb(0.0);
        double row_sum_up = 0.0;
        for (int j = 0; j < 3; ++j) {
            ai = ai - Iv(jc.A[i][j]) * g0[j];
            Iv eij = (i == j ? Iv(1.0) : Iv(0.0));
            for (int k = 0; k < 3; ++k) eij = eij - Iv(jc.A[i][k]) * M[k][j];
            row_sum_up = add_up(row_sum_up, mul_up(eij.abs_max(), jc.r[j]));
            eb = eb + eij * Iv(-jc.r[j], jc.r[j]);
        }
        junc_q = std::max(junc_q, div_up(row_sum_up, jc.r[i]));
        Iv Ki = ai + eb;
        if (!iv_strict_subset(Ki, Iv(-jc.r[i], jc.r[i]))) {
            err = "Junction Krawczyk failed"; return false;
        }
    }
    if (!(junc_q < 1.0)) { err = "Junction q >= 1"; return false; }
    max_q_out = junc_q;
    return true;
}

// Verify d = 0 anchoring: exact linear-problem zero lies in int(Z_0(0)).
static bool verify_d0_anchor(Mode mode, const SegmentCert& first, const Iv& omega, std::string& err) {
    if (!(first.d_lo == 0.0)) { err = "First segment does not start at d = 0"; return false; }
    Iv pi = iv_pi();
    Vec3 y_lin;
    if (mode == Mode::P) {
        y_lin = { Iv(0.0), Iv(0.0), pi / (Iv(2.0) * omega) };
    } else {
        Iv sqrt3 = iv_sqrt_exact(3.0);
        y_lin = { Iv(0.0), sqrt3 / Iv(2.0), pi / (Iv(3.0) * omega) };
    }
    double dm = first.d_m;
    Iv dd = Iv(0.0) - Iv(dm);
    for (int i = 0; i < 3; ++i) {
        Iv c = Iv(first.y0[i]) + Iv(first.y1[i]) * dd;
        double inner_lo = sub_up(c.hi, first.r[i]);
        double inner_hi = add_dn(c.lo, first.r[i]);
        if (!(inner_lo < y_lin[i].lo && y_lin[i].hi < inner_hi)) {
            err = "Exact linear zero at d=0 not strictly inside Z_0(0)";
            return false;
        }
    }
    return true;
}

// ============================================================================
// PART 5: Non-Rigorous Double-Precision Predictor (generates certificates)
// ============================================================================
// Runs in FE_TONEAREST only to propose (y0, y1, A, r) and adaptive dyadic partitions.
// None of its calculations are trusted; everything is verified from scratch in Part 4.

namespace pred {

static double phi1_d(double z) {
    if (std::fabs(z) < 1e-6) {
        return 1.0 + z * (0.5 + z * (1.0 / 6.0 + z * (1.0 / 24.0 + z / 120.0)));
    }
    return std::expm1(z) / z;
}

static double phi1p_d(double z) {
    if (std::fabs(z) < 1e-5) {
        return 0.5 + z * (1.0 / 3.0 + z * (1.0 / 8.0 + z * (1.0 / 30.0 + z / 144.0)));
    }
    return ((z - 1.0) * std::exp(z) + 1.0) / (z * z);
}

static std::array<double, 6> applyF(double a0, double a1, double a2) {
    return { 2*(a0-a1-a2), 2*(a1-a2-a0), 2*(a2-a0-a1), -2*a0, -2*a1, -2*a2 };
}

static std::array<double, 12> rhs_d(const std::array<double, 12>& u, double d) {
    std::array<double, 12> du;
    double S = u[3] + u[4] + u[5];
    du[0] = u[3]; du[1] = u[4]; du[2] = u[5];
    du[3] = -d*S*u[3] - 2*(u[6]-u[7]-u[8]) - 4*u[9];
    du[4] = -d*S*u[4] - 2*(u[7]-u[8]-u[6]) - 4*u[10];
    du[5] = -d*S*u[5] - 2*(u[8]-u[6]-u[7]) - 4*u[11];
    auto L = applyF(u[3], u[4], u[5]);
    for (int m = 0; m < 6; ++m) du[6+m] = L[m]*(1.0 + d*u[6+m]);
    return du;
}

// (pred::var_rhs_d removed: Taylor order 12 computes variational jets directly)

static void init_d(Mode mode, double p1, double p2, double d,
                   std::array<double, 12>& u0,
                   std::array<double, 12>& dp1,
                   std::array<double, 12>& dp2,
                   std::array<double, 12>& dd) {
    u0.fill(0.0); dp1.fill(0.0); dp2.fill(0.0); dd.fill(0.0);
    double om = std::sqrt(8.0);
    if (mode == Mode::P) {
        u0[0] = p1 + 0.5; u0[1] = p1 - 0.5; u0[2] = p2;
        dp1[0] = 1.0; dp1[1] = 1.0; dp2[2] = 1.0;
    } else {
        u0[0] = p1 + 1.0; u0[1] = p1 - 0.5; u0[2] = p1 - 0.5;
        u0[4] = om * p2; u0[5] = -om * p2;
        dp1[0] = 1.0; dp1[1] = 1.0; dp1[2] = 1.0;
        dp2[4] = om; dp2[5] = -om;
    }
    auto a = applyF(u0[0], u0[1], u0[2]);
    auto dap1 = applyF(dp1[0], dp1[1], dp1[2]);
    auto dap2 = applyF(dp2[0], dp2[1], dp2[2]);
    for (int m = 0; m < 6; ++m) {
        double z = d * a[m];
        u0[6+m] = a[m] * phi1_d(z);
        double ez = std::exp(z);
        dp1[6+m] = dap1[m] * ez;
        dp2[6+m] = dap2[m] * ez;
        dd[6+m] = a[m] * a[m] * phi1p_d(z);
    }
}

static void eval_shoot_and_derivs(Mode mode, const std::array<double, 3>& y, double d,
                                  std::array<double, 3>& G,
                                  std::array<std::array<double, 3>, 3>& J,
                                  std::array<double, 3>& dGdd) {
    std::array<double, 12> u, v1, v2, vd;
    init_d(mode, y[0], y[1], d, u, v1, v2, vd);
    constexpr int ORD = 12;
    int nsteps = 16;
    double dt = y[2] / nsteps;

    auto taylor_step = [&](std::array<double, 12>& u_,
                           std::array<double, 12>& w1,
                           std::array<double, 12>& w2,
                           std::array<double, 12>& wd) {
        std::array<std::array<double, 12>, ORD + 1> U, W1, W2, WD;
        U[0] = u_; W1[0] = w1; W2[0] = w2; WD[0] = wd;
        std::array<double, ORD + 1> S, dS1, dS2, dSd;
        std::array<std::array<double, 6>, ORD + 1> L, dL1, dL2, dLd;
        for (int k = 0; k < ORD; ++k) {
            S[k]   = U[k][3]  + U[k][4]  + U[k][5];
            dS1[k] = W1[k][3] + W1[k][4] + W1[k][5];
            dS2[k] = W2[k][3] + W2[k][4] + W2[k][5];
            dSd[k] = WD[k][3] + WD[k][4] + WD[k][5];
            L[k]   = applyF(U[k][3],  U[k][4],  U[k][5]);
            dL1[k] = applyF(W1[k][3], W1[k][4], W1[k][5]);
            dL2[k] = applyF(W2[k][3], W2[k][4], W2[k][5]);
            dLd[k] = applyF(WD[k][3], WD[k][4], WD[k][5]);
            double inv = 1.0 / double(k + 1);
            for (int i = 0; i < 3; ++i) {
                U[k+1][i]  = U[k][3+i]  * inv;
                W1[k+1][i] = W1[k][3+i] * inv;
                W2[k+1][i] = W2[k][3+i] * inv;
                WD[k+1][i] = WD[k][3+i] * inv;
                int j = (i + 1) % 3, l = (i + 2) % 3;
                double cu = 0, c1 = 0, c2 = 0, cd = 0;
                for (int r = 0; r <= k; ++r) {
                    cu += S[r] * U[k-r][3+i];
                    c1 += dS1[r] * U[k-r][3+i] + S[r] * W1[k-r][3+i];
                    c2 += dS2[r] * U[k-r][3+i] + S[r] * W2[k-r][3+i];
                    cd += dSd[r] * U[k-r][3+i] + S[r] * WD[k-r][3+i];
                }
                U[k+1][3+i]  = (-d*cu - 2*(U[k][6+i]-U[k][6+j]-U[k][6+l]) - 4*U[k][9+i]) * inv;
                W1[k+1][3+i] = (-d*c1 - 2*(W1[k][6+i]-W1[k][6+j]-W1[k][6+l]) - 4*W1[k][9+i]) * inv;
                W2[k+1][3+i] = (-d*c2 - 2*(W2[k][6+i]-W2[k][6+j]-W2[k][6+l]) - 4*W2[k][9+i]) * inv;
                WD[k+1][3+i] = (-cu - d*cd - 2*(WD[k][6+i]-WD[k][6+j]-WD[k][6+l]) - 4*WD[k][9+i]) * inv;
            }
            for (int m = 0; m < 6; ++m) {
                double cu = 0, c1 = 0, c2 = 0, cd = 0;
                for (int r = 0; r <= k; ++r) {
                    cu += L[r][m] * U[k-r][6+m];
                    c1 += dL1[r][m] * U[k-r][6+m] + L[r][m] * W1[k-r][6+m];
                    c2 += dL2[r][m] * U[k-r][6+m] + L[r][m] * W2[k-r][6+m];
                    cd += dLd[r][m] * U[k-r][6+m] + L[r][m] * WD[k-r][6+m];
                }
                U[k+1][6+m]  = (L[k][m] + d*cu) * inv;
                W1[k+1][6+m] = (dL1[k][m] + d*c1) * inv;
                W2[k+1][6+m] = (dL2[k][m] + d*c2) * inv;
                WD[k+1][6+m] = (dLd[k][m] + d*cd + cu) * inv;
            }
        }
        for (int i = 0; i < 12; ++i) {
            double au = U[ORD][i], a1 = W1[ORD][i], a2 = W2[ORD][i], ad = WD[ORD][i];
            for (int k = ORD - 1; k >= 0; --k) {
                au = U[k][i]  + dt * au;
                a1 = W1[k][i] + dt * a1;
                a2 = W2[k][i] + dt * a2;
                ad = WD[k][i] + dt * ad;
            }
            u_[i] = au; w1[i] = a1; w2[i] = a2; wd[i] = ad;
        }
    };
    for (int s = 0; s < nsteps; ++s) taylor_step(u, v1, v2, vd);
    auto fu = rhs_d(u, d);
    auto proj = [](const std::array<double, 12>& x) -> std::array<double, 3> {
        return { x[0]-x[1], x[3]+x[4], x[5] };
    };
    G = proj(u);
    auto c0 = proj(v1), c1 = proj(v2), c2 = proj(fu);
    for (int i = 0; i < 3; ++i) { J[i][0] = c0[i]; J[i][1] = c1[i]; J[i][2] = c2[i]; }
    dGdd = proj(vd);
}

static std::array<std::array<double, 3>, 3> inv3(const std::array<std::array<double, 3>, 3>& m) {
    double det = m[0][0]*(m[1][1]*m[2][2] - m[1][2]*m[2][1])
               - m[0][1]*(m[1][0]*m[2][2] - m[1][2]*m[2][0])
               + m[0][2]*(m[1][0]*m[2][1] - m[1][1]*m[2][0]);
    std::array<std::array<double, 3>, 3> inv;
    inv[0][0] =  (m[1][1]*m[2][2] - m[1][2]*m[2][1]) / det;
    inv[0][1] = -(m[0][1]*m[2][2] - m[0][2]*m[2][1]) / det;
    inv[0][2] =  (m[0][1]*m[1][2] - m[0][2]*m[1][1]) / det;
    inv[1][0] = -(m[1][0]*m[2][2] - m[1][2]*m[2][0]) / det;
    inv[1][1] =  (m[0][0]*m[2][2] - m[0][2]*m[2][0]) / det;
    inv[1][2] = -(m[0][0]*m[1][2] - m[0][2]*m[1][0]) / det;
    inv[2][0] =  (m[1][0]*m[2][1] - m[1][1]*m[2][0]) / det;
    inv[2][1] = -(m[0][0]*m[2][1] - m[0][1]*m[2][0]) / det;
    inv[2][2] =  (m[0][0]*m[1][1] - m[0][1]*m[1][0]) / det;
    return inv;
}

static void solve_point(Mode mode, double d, std::array<double, 3>& y,
                        std::array<std::array<double, 3>, 3>& A,
                        std::array<double, 3>& yprime) {
    std::array<double, 3> G, dGdd;
    std::array<std::array<double, 3>, 3> J;
    for (int it = 0; it < 12; ++it) {
        eval_shoot_and_derivs(mode, y, d, G, J, dGdd);
        A = inv3(J);
        double max_corr = 0.0;
        for (int i = 0; i < 3; ++i) {
            double c = 0.0;
            for (int j = 0; j < 3; ++j) c += A[i][j] * G[j];
            y[i] -= c;
            max_corr = std::max(max_corr, std::fabs(c));
        }
        if (max_corr < 1e-14) break;
    }
    eval_shoot_and_derivs(mode, y, d, G, J, dGdd);
    A = inv3(J);
    for (int i = 0; i < 3; ++i) {
        double s = 0.0;
        for (int j = 0; j < 3; ++j) s += A[i][j] * dGdd[j];
        yprime[i] = -s;
    }
}

} // namespace pred

// ============================================================================
// PART 6: Certificate Generator (Adaptive Dyadic Partition) + Standalone Verification
// ============================================================================

struct BranchCert {
    Mode mode;
    std::string name;
    int target_num;
    int target_den;
    double d_max_dyadic;
    std::vector<SegmentCert> segs;
    std::vector<JunctionCert> juncs;
};

// Helper for Phase 1 ONLY: run Step A to measure |a| = |-A * g_I| so we can pick a tight r.
static bool measure_stepA_a(Mode mode, const SegmentCert& seg, const Iv& omega,
                            std::array<double, 3>& a_abs_out) {
    double d_m = seg.d_m;
    Iv d_I(seg.d_lo, seg.d_hi);
    Iv delta_I = d_I - Iv(d_m);
    Iv y0_iv[3] = { Iv(seg.y0[0]), Iv(seg.y0[1]), Iv(seg.y0[2]) };
    Iv y1_iv[3] = { Iv(seg.y1[0]), Iv(seg.y1[1]), Iv(seg.y1[2]) };
    if (!(seg.y0[2] > 0.0)) return false;
    auto dts = make_time_steps(seg.y0[2], seg.nsteps);

    InitData id_mid = make_init_data(mode, y0_iv[0], y0_iv[1], Iv(d_m), omega);
    Vec12 u_mid = id_mid.u0;
    std::vector<Vec12> u_mid_hist(seg.nsteps + 1);
    u_mid_hist[0] = u_mid;
    for (int s = 0; s < seg.nsteps; ++s) {
        Vec12 Wu_m;
        if (!step_u(u_mid, Iv(d_m), dts[s], Wu_m)) return false;
        u_mid_hist[s + 1] = u_mid;
    }
    Vec3 g0 = project_G(u_mid);

    Iv p1_lin_I = y0_iv[0] + y1_iv[0] * delta_I;
    Iv p2_lin_I = y0_iv[1] + y1_iv[1] * delta_I;
    InitData id_lin = make_init_data(mode, p1_lin_I, p2_lin_I, d_I, omega);
    Vec12 u_lin = id_lin.u0;
    std::array<Vec12, 1> W_lin;
    for (int i = 0; i < DIM; ++i) {
        W_lin[0][i] = id_lin.dp1[i] * y1_iv[0] + id_lin.dp2[i] * y1_iv[1] + id_lin.dd[i];
    }
    const std::array<double, 1> dd_one = { 1.0 };
    for (int s = 0; s < seg.nsteps; ++s) {
        Vec12 Wu_tmp;
        if (!step_u_and_vars<1>(u_lin, W_lin, dd_one, d_I, dts[s], Wu_tmp)) return false;
        for (int i = 0; i < DIM; ++i) {
            Iv mvf = u_mid_hist[s + 1][i] + W_lin[0][i] * delta_I;
            Iv inter;
            if (!iv_intersect(u_lin[i], mvf, inter)) return false;
            u_lin[i] = inter;
        }
    }
    Iv dh_lin = y1_iv[2] * delta_I;
    Vec12 Wu_tmp;
    if (!step_u_and_vars<1>(u_lin, W_lin, dd_one, d_I, dh_lin, Wu_tmp)) return false;
    Vec12 fu_lin_h = ode_rhs(u_lin, d_I);
    Vec12 total_du_dd;
    for (int i = 0; i < DIM; ++i) total_du_dd[i] = W_lin[0][i] + fu_lin_h[i] * y1_iv[2];
    Vec3 g_prime = project_G(total_du_dd);
    Vec3 g_I;
    for (int i = 0; i < 3; ++i) g_I[i] = g0[i] + g_prime[i] * delta_I;
    for (int i = 0; i < 3; ++i) {
        Iv s(0.0);
        for (int j = 0; j < 3; ++j) s = s + Iv(seg.A[i][j]) * g_I[j];
        if (!s.ok()) return false;
        a_abs_out[i] = s.abs_max();
    }
    return true;
}

static BranchCert generate_certificates(Mode mode, const std::string& name,
                                        int target_num, int target_den,
                                        double d_max_dyadic) {
    BranchCert bc;
    bc.mode = mode;
    bc.name = name;
    bc.target_num = target_num;
    bc.target_den = target_den;
    bc.d_max_dyadic = d_max_dyadic;

    std::fesetround(FE_UPWARD);
    Iv omega = iv_sqrt_exact(8.0);
    std::fesetround(FE_TONEAREST);

    std::array<double, 3> y_cur;
    if (mode == Mode::P) {
        y_cur = { 0.0, 0.0, M_PI / (2.0 * std::sqrt(8.0)) };
    } else {
        y_cur = { 0.0, std::sqrt(3.0) / 2.0, M_PI / (3.0 * std::sqrt(8.0)) };
    }

    double cur_d = 0.0;
    double step = (mode == Mode::P) ? (1.0 / 64.0) : (1.0 / 128.0);
    const double max_step = (mode == Mode::P) ? (1.0 / 64.0) : (1.0 / 128.0);
    const double min_step = 1.0 / 65536.0;
    const int nsteps_ode = (mode == Mode::P) ? 24 : 16;

    while (cur_d < d_max_dyadic) {
        double next_d = cur_d + step;
        if (next_d > d_max_dyadic) next_d = d_max_dyadic;
        double d_m = 0.5 * (cur_d + next_d);

        // Predict y0, y1, A at d_m in FE_TONEAREST
        std::fesetround(FE_TONEAREST);
        std::array<double, 3> y_guess = y_cur;
        std::array<double, 3> y1;
        std::array<std::array<double, 3>, 3> A;
        pred::solve_point(mode, d_m, y_guess, A, y1);

        SegmentCert sc;
        sc.d_lo = cur_d;
        sc.d_hi = next_d;
        sc.d_m = d_m;
        sc.y0 = y_guess;
        sc.y1 = y1;
        sc.r = { 1e-5, 1e-5, 1e-5 };
        sc.A = A;
        sc.nsteps = nsteps_ode;

        // Measure Step A residual |a| under FE_UPWARD to choose optimal Krawczyk radii r
        std::fesetround(FE_UPWARD);
        std::array<double, 3> a_abs;
        bool stepA_ok = measure_stepA_a(mode, sc, omega, a_abs);
        SegmentVerifyResult vr;
        bool anchor_ok = true;
        if (stepA_ok) {
            double max_a = std::max({a_abs[0], a_abs[1], a_abs[2]});
            if (max_a < 1e-3) {
                for (int i = 0; i < 3; ++i) {
                    // Pick r_i comfortably above |a_i| so K = a + E*r fits strictly inside (-r, r)
                    sc.r[i] = std::max(5e-6, 4.0 * a_abs[i]);
                }
                vr = verify_segment(mode, sc, omega);
                if (bc.segs.empty() && vr.ok) {
                    std::string aerr;
                    anchor_ok = verify_d0_anchor(mode, sc, omega, aerr);
                }
            } else {
                vr.err = "Step A residual too large";
            }
        } else {
            vr.err = "Step A failed";
        }
        std::fesetround(FE_TONEAREST);

        if (vr.ok && anchor_ok && vr.max_q < 0.70 && vr.minimal_period_ok) {
            bc.segs.push_back(sc);
            // Advance initial guess to right endpoint for next Newton solve
            double hw = 0.5 * (next_d - cur_d);
            for (int i = 0; i < 3; ++i) y_cur[i] = y_guess[i] + y1[i] * hw;
            cur_d = next_d;
            if (vr.max_q < 0.30 && step < max_step) {
                step = std::min(max_step, step * 2.0);
            }
        } else {
            step *= 0.5;
            if (step < min_step) {
                std::cerr << "ERROR: step shrunk below min_step at d=" << cur_d
                          << " err=" << vr.err << " max_q=" << vr.max_q << "\n";
                std::exit(1);
            }
        }
    }

    // Generate junction certificates at every common endpoint segs[k].d_hi == segs[k+1].d_lo
    std::fesetround(FE_TONEAREST);
    for (size_t k = 0; k + 1 < bc.segs.size(); ++k) {
        double d_pt = bc.segs[k].d_hi;
        std::array<double, 3> yj = bc.segs[k].y0;
        double dm = bc.segs[k].d_m;
        for (int i = 0; i < 3; ++i) yj[i] += bc.segs[k].y1[i] * (d_pt - dm);
        std::array<double, 3> y1j;
        std::array<std::array<double, 3>, 3> Aj;
        pred::solve_point(mode, d_pt, yj, Aj, y1j);

        JunctionCert jc;
        jc.d_pt = d_pt;
        jc.y0 = yj;
        jc.r = { 1e-7, 1e-7, 1e-7 };
        jc.A = Aj;
        jc.nsteps = nsteps_ode;
        bc.juncs.push_back(jc);
    }

    return bc;
}

// Standalone, 100% rigorous verifier of a BranchCert (runs entirely in FE_UPWARD).
static bool verify_branch_standalone(const BranchCert& bc) {
    if (std::fesetround(FE_UPWARD) != 0 || std::fegetround() != FE_UPWARD) {
        std::cerr << "FATAL: Cannot set FE_UPWARD\n";
        return false;
    }

    Iv omega = iv_sqrt_exact(8.0);
    Iv target = Iv(double(bc.target_num)) / Iv(double(bc.target_den));

    std::cout << "====================================================================\n";
    std::cout << "RIGOROUS VERIFICATION OF FAMILY " << bc.name << "\n";
    std::cout << "Target range: (0, " << bc.target_num << "/" << bc.target_den << "]\n";
    std::cout << "Dyadic verified domain: [0, " << std::setprecision(15) << bc.d_max_dyadic << "]\n";
    std::cout << "Number of intervals: " << bc.segs.size()
              << ", Junctions: " << bc.juncs.size() << "\n";
    std::cout << "====================================================================\n";

    // 1. Check exact partition coverage
    if (bc.segs.empty()) { std::cerr << "FAIL: empty segments\n"; return false; }
    if (bc.segs.front().d_lo != 0.0) { std::cerr << "FAIL: d_0 != 0\n"; return false; }
    if (!(bc.segs.back().d_hi >= target.hi)) {
        std::cerr << "FAIL: d_N < target upper bound\n"; return false;
    }
    for (size_t k = 0; k < bc.segs.size(); ++k) {
        if (!(bc.segs[k].d_lo < bc.segs[k].d_hi)) {
            std::cerr << "FAIL: non-positive width at seg " << k << "\n"; return false;
        }
        if (k > 0 && bc.segs[k].d_lo != bc.segs[k - 1].d_hi) {
            std::cerr << "FAIL: gap between seg " << (k - 1) << " and " << k << "\n"; return false;
        }
    }
    if (bc.juncs.size() + 1 != bc.segs.size()) {
        std::cerr << "FAIL: junction count mismatch\n"; return false;
    }

    // 2. Verify d = 0 anchoring
    {
        std::string err;
        if (!verify_d0_anchor(bc.mode, bc.segs[0], omega, err)) {
            std::cerr << "FAIL d=0 anchor: " << err << "\n"; return false;
        }
        std::cout << "[PASS] d = 0 anchoring: exact linear-problem zero strictly inside Z_0(0)\n";
    }

    // 3. Verify every interval segment
    double global_max_q = 0.0;
    double global_min_C0 = INFINITY;
    double global_min_Ctau = INFINITY;
    double global_min_h = INFINITY;
    double min_width = INFINITY, max_width = 0.0;
    double max_rad = 0.0;
    bool all_min_period = true;

    // Also record values at d = target (exact interval containing 0.77 or 0.32)
    double C0_at_target_lo = -1.0, Ctau_at_target_lo = -1.0;

    for (size_t k = 0; k < bc.segs.size(); ++k) {
        const auto& seg = bc.segs[k];
        SegmentVerifyResult vr = verify_segment(bc.mode, seg, omega);
        if (!vr.ok) {
            std::cerr << "FAIL seg " << k << " [" << seg.d_lo << ", " << seg.d_hi
                      << "]: " << vr.err << "\n";
            return false;
        }
        double w = sub_up(seg.d_hi, seg.d_lo);
        min_width = std::min(min_width, w);
        max_width = std::max(max_width, w);
        global_max_q = std::max(global_max_q, vr.max_q);
        global_min_C0 = std::min(global_min_C0, vr.C0_lo);
        global_min_Ctau = std::min(global_min_Ctau, vr.Cmin_tau_lo);
        global_min_h = std::min(global_min_h, vr.h_lo);
        for (int i = 0; i < 3; ++i) max_rad = std::max(max_rad, seg.r[i]);
        if (!vr.minimal_period_ok) all_min_period = false;

        if (seg.d_lo <= target.lo && target.hi <= seg.d_hi) {
            // Compute tight C(0) specifically at d in target = [77/100] or [32/100]
            double dm = seg.d_m;
            Iv dd = target - Iv(dm);
            Iv p1_t = Iv(seg.y0[0]) + Iv(seg.y1[0]) * dd + vr.K_tight[0];
            Iv p2_t = Iv(seg.y0[1]) + Iv(seg.y1[1]) * dd + vr.K_tight[1];
            Iv h_t  = Iv(seg.y0[2]) + Iv(seg.y1[2]) * dd + vr.K_tight[2];
            Iv C0_t = enclose_C0_sharp(bc.mode, p1_t, p2_t, target, omega);
            C0_at_target_lo = C0_t.lo;
            Ctau_at_target_lo = vr.Cmin_tau_lo;
            std::cout << "[INFO] Certified enclosure at d = " << bc.target_num << "/" << bc.target_den << " (outward-rounded decimals):\n";
            auto fmt_iv = [](const Iv& x, int prec) {
                std::fesetround(FE_DOWNWARD);
                std::ostringstream o1; o1 << std::setprecision(prec) << x.lo;
                std::fesetround(FE_UPWARD);
                std::ostringstream o2; o2 << std::setprecision(prec) << x.hi;
                return "[" + o1.str() + ", " + o2.str() + "]";
            };
            std::cout << "       p1   in " << fmt_iv(p1_t, 10) << "\n"
                      << "       p2   in " << fmt_iv(p2_t, 10) << "\n"
                      << "       h    in " << fmt_iv(h_t, 10)  << "\n"
                      << "       C(0) in " << fmt_iv(C0_t, 10) << "\n";
        }
    }

    // 4. Verify every junction gluing
    double global_max_junc_q = 0.0;
    for (size_t k = 0; k < bc.juncs.size(); ++k) {
        std::string err;
        double jq = 1.0;
        if (!verify_junction(bc.mode, bc.juncs[k], bc.segs[k], bc.segs[k + 1], omega, jq, err)) {
            std::cerr << "FAIL junction " << k << " at d=" << bc.juncs[k].d_pt
                      << ": " << err << "\n";
            return false;
        }
        global_max_junc_q = std::max(global_max_junc_q, jq);
    }

    // 5. Final rounding-mode integrity check before printing directed-rounded decimals
    if (std::fegetround() != FE_UPWARD) {
        std::cerr << "FATAL: Rounding mode changed during verification!\n";
        return false;
    }

    auto fmt_dn = [](double x, int prec) {
        std::fesetround(FE_DOWNWARD);
        std::ostringstream oss; oss << std::setprecision(prec) << x;
        std::fesetround(FE_UPWARD);
        return oss.str();
    };
    auto fmt_up = [](double x, int prec) {
        std::fesetround(FE_UPWARD);
        std::ostringstream oss; oss << std::setprecision(prec) << x;
        return oss.str();
    };

    std::cout << "[PASS] All " << bc.segs.size() << " Krawczyk intervals verified (0 failures)\n";
    std::cout << "[PASS] All " << bc.juncs.size() << " junction gluings verified (0 failures, max q_junc <= "
              << fmt_up(global_max_junc_q, 4) << ")\n";
    std::cout << "[PASS] Interval widths: min >= " << fmt_dn(min_width, 6)
              << ", max <= " << fmt_up(max_width, 6) << "\n";
    std::cout << "[PASS] Max box radius r <= " << fmt_up(max_rad, 6) << "\n";
    std::cout << "[PASS] Max Krawczyk contraction factor q <= " << fmt_up(global_max_q, 6) << " (< 1)\n";
    std::cout << "[PASS] Certified lower bound min h(d) >= " << fmt_dn(global_min_h, 8) << " (> 0)\n";
    std::cout << "[PASS] Certified lower bound min_{d} C(0; d) >= " << fmt_dn(global_min_C0, 8) << " (> 0)\n";
    std::cout << "[PASS] Certified lower bound min_{d, tau in R} C(tau; d) >= " << fmt_dn(global_min_Ctau, 8) << " (> 0)\n";
    std::cout << "[PASS] Minimal period (" << (bc.mode == Mode::P ? "4h" : "6h")
              << ") verified on all intervals: " << (all_min_period ? "YES" : "NO") << "\n";
    std::cout << "       (At exact target endpoint: C(0) >= " << fmt_dn(C0_at_target_lo, 8)
              << ", C(tau) >= " << fmt_dn(Ctau_at_target_lo, 8) << ")\n";

    // Print representative certified sample points in FE_TONEAREST for readability
    std::fesetround(FE_TONEAREST);
    std::cout << "\nSample certified segment enclosures:\n";
    size_t stride = std::max<size_t>(1, bc.segs.size() / 12);
    for (size_t k = 0; k < bc.segs.size(); k += stride) {
        const auto& s = bc.segs[k];
        std::cout << "  seg " << std::setw(4) << k
                  << " d in [" << std::fixed << std::setprecision(8) << s.d_lo << ", " << s.d_hi << "]"
                  << " y0=(" << std::setprecision(5) << s.y0[0] << ", " << s.y0[1] << ", " << s.y0[2] << ")"
                  << " r_max=" << std::scientific << std::setprecision(2)
                  << std::max({s.r[0], s.r[1], s.r[2]}) << std::fixed << "\n";
    }
    if ((bc.segs.size() - 1) % stride != 0) {
        const auto& s = bc.segs.back();
        std::cout << "  seg " << std::setw(4) << (bc.segs.size() - 1)
                  << " d in [" << std::fixed << std::setprecision(8) << s.d_lo << ", " << s.d_hi << "]"
                  << " y0=(" << std::setprecision(5) << s.y0[0] << ", " << s.y0[1] << ", " << s.y0[2] << ")"
                  << " r_max=" << std::scientific << std::setprecision(2)
                  << std::max({s.r[0], s.r[1], s.r[2]}) << std::fixed << "\n";
    }
    std::cout << std::defaultfloat;
    std::fesetround(FE_UPWARD);
    return all_min_period;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // First verify elementary self-check identities in FE_UPWARD
    std::fesetround(FE_UPWARD);
    assert(std::fegetround() == FE_UPWARD);
    Iv pi_iv = iv_pi();
    Iv om_iv = iv_sqrt_exact(8.0);
    Iv s3_iv = iv_sqrt_exact(3.0);
    Iv exp077 = iv_exp(Iv(77.0) / Iv(100.0));
    Iv exp048 = iv_exp(Iv(48.0) / Iv(100.0));
    Iv b215 = Iv(215.0) / Iv(100.0);
    Iv b161 = Iv(161.0) / Iv(100.0);
    bool ax_P_ok = (exp077.lo > b215.hi);
    bool ax_R_ok = (exp048.lo > b161.hi);

    auto fmt_iv16 = [](const Iv& x) {
        std::fesetround(FE_DOWNWARD);
        std::ostringstream o1; o1 << std::setprecision(16) << x.lo;
        std::fesetround(FE_UPWARD);
        std::ostringstream o2; o2 << std::setprecision(16) << x.hi;
        return "[" + o1.str() + ", " + o2.str() + "]";
    };
    std::cout << "=== Self-verified constants & axis ratios (FE_UPWARD, zero libm transcendentals) ===\n";
    std::cout << "pi       in " << fmt_iv16(pi_iv) << "\n";
    std::cout << "sqrt(8)  in " << fmt_iv16(om_iv) << "\n";
    std::cout << "sqrt(3)  in " << fmt_iv16(s3_iv) << "\n";
    std::cout << "e^0.77   in " << fmt_iv16(exp077) << " > 2.15 ? " << (ax_P_ok ? "PASS" : "FAIL") << "\n";
    std::cout << "e^0.48   in " << fmt_iv16(exp048) << " > 1.61 ? " << (ax_R_ok ? "PASS" : "FAIL") << "\n\n";
    if (!ax_P_ok || !ax_R_ok) return 1;

    // Exact dyadic upper endpoints strictly exceeding 77/100 and 32/100:
    //   1577 / 2048 = 0.77001953125 > 0.77  (1577 * 100 = 157700 > 157696 = 77 * 2048)
    //   1311 / 4096 = 0.320068359375 > 0.32 (1311 * 25 = 32775 > 32768 = 8 * 4096)
    const double d_max_P = 1577.0 / 2048.0;
    const double d_max_R = 1311.0 / 4096.0;

    // Phase 1: Generate adaptive dyadic certificates
    BranchCert certP = generate_certificates(Mode::P, "P", 77, 100, d_max_P);
    BranchCert certR = generate_certificates(Mode::R, "R", 32, 100, d_max_R);

    auto t1 = std::chrono::steady_clock::now();

    // Phase 2: Standalone rigorous verification from scratch under FE_UPWARD
    bool okP = verify_branch_standalone(certP);
    std::cout << "\n";
    bool okR = verify_branch_standalone(certR);

    auto t2 = std::chrono::steady_clock::now();
    double gen_s = std::chrono::duration<double>(t1 - t0).count();
    double ver_s = std::chrono::duration<double>(t2 - t1).count();

    std::cout << "\n====================================================================\n";
    std::cout << "SUMMARY: P=" << (okP ? "PROVED" : "FAILED")
              << ", R=" << (okR ? "PROVED" : "FAILED")
              << ", AxisRatios=" << ((ax_P_ok && ax_R_ok) ? "PROVED" : "FAILED") << "\n";
    std::cout << std::fixed << std::setprecision(3)
              << "Timing: certificate generation = " << gen_s
              << " s, standalone rigorous verification = " << ver_s << " s\n";
    std::cout << "====================================================================\n";

    return (okP && okR && ax_P_ok && ax_R_ok) ? 0 : 1;
}
