#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

class Sha256 {
public:
    Sha256() { reset(); }

    void reset() {
        h_ = {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
              0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u};
        buf_len_ = 0;
        total_bytes_ = 0;
    }

    void update(const uint8_t* data, size_t len) {
        total_bytes_ += len;
        size_t i = 0;
        if (buf_len_ > 0) {
            while (i < len && buf_len_ < 64) buf_[buf_len_++] = data[i++];
            if (buf_len_ == 64) { compress(buf_.data()); buf_len_ = 0; }
        }
        while (i + 64 <= len) { compress(data + i); i += 64; }
        while (i < len) buf_[buf_len_++] = data[i++];
    }

    void update(const std::string& s) {
        update(reinterpret_cast<const uint8_t*>(s.data()), s.size());
    }

    std::string final_hex() {
        uint64_t total_bits = total_bytes_ * 8ULL;
        uint8_t pad = 0x80;
        update(&pad, 1);
        uint8_t zero = 0x00;
        while (buf_len_ != 56) update(&zero, 1);
        uint8_t len_be[8];
        for (int i = 0; i < 8; ++i)
            len_be[i] = static_cast<uint8_t>((total_bits >> (56 - 8 * i)) & 0xffu);
        update(len_be, 8);
        std::ostringstream oss;
        oss << std::hex << std::setfill('0');
        for (uint32_t w : h_) oss << std::setw(8) << w;
        return oss.str();
    }

    uint64_t total_bytes() const { return total_bytes_; }

private:
    static inline uint32_t rotr(uint32_t x, uint32_t n) {
        return (x >> n) | (x << (32u - n));
    }

    void compress(const uint8_t block[64]) {
        static constexpr uint32_t K[64] = {
            0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
            0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
            0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
            0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
            0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
            0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
            0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
            0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
            0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
            0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
            0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
            0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
            0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
            0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
            0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
            0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
        };
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (static_cast<uint32_t>(block[4 * i]) << 24) |
                   (static_cast<uint32_t>(block[4 * i + 1]) << 16) |
                   (static_cast<uint32_t>(block[4 * i + 2]) << 8) |
                   static_cast<uint32_t>(block[4 * i + 3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h_[0], b = h_[1], c = h_[2], d = h_[3];
        uint32_t e = h_[4], f = h_[5], g = h_[6], h = h_[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t temp1 = h + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t temp2 = S0 + maj;
            h = g; g = f; f = e; e = d + temp1;
            d = c; c = b; b = a; a = temp1 + temp2;
        }
        h_[0] += a; h_[1] += b; h_[2] += c; h_[3] += d;
        h_[4] += e; h_[5] += f; h_[6] += g; h_[7] += h;
    }

    std::array<uint32_t, 8> h_;
    std::array<uint8_t, 64> buf_;
    size_t buf_len_;
    uint64_t total_bytes_;
};

static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t m) {
    return static_cast<uint64_t>((static_cast<unsigned __int128>(a) * b) % m);
}

static inline uint64_t pow_mod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1ULL) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return r;
}

static bool is_prime_det(uint64_t n) {
    if (n < 2) return false;
    static constexpr uint32_t small_primes[] = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53
    };
    for (uint32_t p : small_primes) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1ULL) == 0) { d >>= 1; ++s; }
    static constexpr uint64_t bases[7] = {2, 3, 5, 7, 11, 13, 17};
    for (uint64_t a : bases) {
        if (a >= n) break;
        uint64_t x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) { composite = false; break; }
        }
        if (composite) return false;
    }
    return true;
}

static constexpr uint64_t NTT_MOD = 998244353ULL;
static constexpr uint64_t NTT_G = 3ULL;

static void ntt(std::vector<uint64_t>& a, bool invert) {
    size_t n = a.size();
    for (size_t i = 1, j = 0; i < n; ++i) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (size_t len = 2; len <= n; len <<= 1) {
        uint64_t wlen = pow_mod(NTT_G, (NTT_MOD - 1) / len, NTT_MOD);
        if (invert) wlen = pow_mod(wlen, NTT_MOD - 2, NTT_MOD);
        for (size_t i = 0; i < n; i += len) {
            uint64_t w = 1;
            size_t half = len >> 1;
            for (size_t j = 0; j < half; ++j) {
                uint64_t u = a[i + j];
                uint64_t v = (a[i + j + half] * w) % NTT_MOD;
                a[i + j] = (u + v < NTT_MOD) ? (u + v) : (u + v - NTT_MOD);
                a[i + j + half] = (u >= v) ? (u - v) : (u + NTT_MOD - v);
                w = (w * wlen) % NTT_MOD;
            }
        }
    }
    if (invert) {
        uint64_t inv_n = pow_mod(n, NTT_MOD - 2, NTT_MOD);
        for (uint64_t& x : a) x = (x * inv_n) % NTT_MOD;
    }
}

int main() {
    auto t_start = std::chrono::steady_clock::now();

    {
        Sha256 s0, s1;
        std::string h0 = s0.final_hex();
        s1.update("abc");
        std::string h1 = s1.final_hex();
        if (h0 != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" ||
            h1 != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") {
            std::cerr << "SHA-256 self-test FAILED!\n";
            return 2;
        }
        std::cout << "SHA256_SELFTEST: PASS\n";
    }

    auto t_p1_start = std::chrono::steady_clock::now();
    constexpr int X = 1000000;
    constexpr int Y = 1500000;
    constexpr int R_MIN = 480000;
    constexpr int R_MAX = 560000;
    constexpr int R_LEN = R_MAX - R_MIN + 1;

    std::vector<uint8_t> is_comp(Y + 1, 0);
    is_comp[0] = is_comp[1] = 1;
    for (int i = 2; 1LL * i * i <= Y; ++i) {
        if (!is_comp[i]) {
            for (int j = i * i; j <= Y; j += i) is_comp[j] = 1;
        }
    }

    std::vector<int> A_vals, B_vals, P_vals, Q_vals, diag_R;
    for (int n = X; n <= Y; ++n) {
        if (is_comp[n]) continue;
        bool is_p = (n % 6 == 1);
        bool is_q = (n % 4 == 1);
        if (is_p) { P_vals.push_back(n); A_vals.push_back((n - 1) / 6); }
        if (is_q) { Q_vals.push_back(n); B_vals.push_back((n - 1) / 4); }
        if (is_p && is_q) diag_R.push_back((n - 1) / 6 + (n - 1) / 4);
    }

    std::vector<uint32_t> hist_direct(R_LEN, 0);
    for (size_t i = 0; i < A_vals.size(); ++i) {
        int a = A_vals[i];
        int p = P_vals[i];
        auto it_lo = std::lower_bound(B_vals.begin(), B_vals.end(), R_MIN - a);
        auto it_hi = std::upper_bound(B_vals.begin(), B_vals.end(), R_MAX - a);
        size_t j_lo = static_cast<size_t>(it_lo - B_vals.begin());
        size_t j_hi = static_cast<size_t>(it_hi - B_vals.begin());
        for (size_t j = j_lo; j < j_hi; ++j) {
            if (p == Q_vals[j]) continue;
            hist_direct[a + B_vals[j] - R_MIN]++;
        }
    }

    int a_off = A_vals.front();
    int b_off = B_vals.front();
    int max_sum_shift = (A_vals.back() - a_off) + (B_vals.back() - b_off);
    size_t ntt_len = 1;
    while (ntt_len <= static_cast<size_t>(max_sum_shift)) ntt_len <<= 1;
    std::vector<uint64_t> fa(ntt_len, 0), fb(ntt_len, 0);
    for (int a : A_vals) fa[a - a_off] = 1;
    for (int b : B_vals) fb[b - b_off] = 1;
    ntt(fa, false);
    ntt(fb, false);
    for (size_t i = 0; i < ntt_len; ++i) fa[i] = (fa[i] * fb[i]) % NTT_MOD;
    ntt(fa, true);

    std::vector<uint32_t> hist_ntt(R_LEN, 0);
    for (int R = R_MIN; R <= R_MAX; ++R) {
        int idx = R - a_off - b_off;
        if (idx >= 0 && static_cast<size_t>(idx) < ntt_len)
            hist_ntt[R - R_MIN] = static_cast<uint32_t>(fa[idx]);
    }
    for (int R : diag_R) {
        if (R >= R_MIN && R <= R_MAX) hist_ntt[R - R_MIN]--;
    }

    bool p1_crosscheck_ok = (hist_direct == hist_ntt);
    uint32_t min_cnt = UINT32_MAX, max_cnt = 0, min_occ = 0;
    int min_R_first = -1, min_R_last = -1, max_R_first = -1;
    uint64_t total_pairs = 0;
    for (int idx = 0; idx < R_LEN; ++idx) {
        uint32_t c = hist_direct[idx];
        total_pairs += c;
        if (c < min_cnt) {
            min_cnt = c; min_R_first = min_R_last = R_MIN + idx; min_occ = 1;
        } else if (c == min_cnt) {
            min_R_last = R_MIN + idx; min_occ++;
        }
        if (c > max_cnt) { max_cnt = c; max_R_first = R_MIN + idx; }
    }
    auto t_p1_end = std::chrono::steady_clock::now();
    double p1_sec = std::chrono::duration<double>(t_p1_end - t_p1_start).count();

    std::cout << "\n=== PART 1: EXACT PAIR HISTOGRAM (CROSS-CHECKED WITH NTT) ===\n";
    std::cout << "P_count (p=1 mod 6 in [1e6,1.5e6]): " << A_vals.size()
              << "  a in [" << A_vals.front() << ", " << A_vals.back() << "]\n";
    std::cout << "Q_count (q=1 mod 4 in [1e6,1.5e6]): " << B_vals.size()
              << "  b in [" << B_vals.front() << ", " << B_vals.back() << "]\n";
    std::cout << "Diagonal primes (p=q=1 mod 12): " << diag_R.size() << "\n";
    std::cout << "NTT length: " << ntt_len << " (max shifted sum=" << max_sum_shift
              << ", mod=" << NTT_MOD << ", root=" << NTT_G << ")\n";
    std::cout << "Direct vs NTT exact match on all " << R_LEN << " values of R: "
              << (p1_crosscheck_ok ? "PASS" : "FAIL") << "\n";
    std::cout << "min_count: " << min_cnt << " (first R=" << min_R_first
              << ", last R=" << min_R_last << ", occurrences=" << min_occ << ")\n";
    std::cout << "max_count: " << max_cnt << " (first R=" << max_R_first << ")\n";
    std::cout << "total_ordered_pairs_in_window: " << total_pairs << "\n";
    std::cout << "Part 1 requirement (min >= 3): " << (min_cnt >= 3 ? "PASS" : "FAIL") << "\n";
    std::cout << std::fixed << std::setprecision(4) << "Part 1 elapsed: " << p1_sec << " s\n";

    auto t_p2_start = std::chrono::steady_clock::now();
    constexpr uint64_t T_LIM = 20000000000ULL;
    constexpr uint64_t GAP = 225600ULL;
    constexpr uint64_t STOP_BOUND = T_LIM - GAP;

    struct ClassStats {
        int c;
        uint64_t first_t, last_t, max_gap, min_gap, count, L_c, H_c;
        bool ok;
    };

    std::array<ClassStats, 8> stats{};
    Sha256 cert_hasher;
    uint64_t total_rows = 0, total_mr_tests = 0;
    bool all_classes_ok = true;
    char row_buf[64];

    for (int c = 0; c < 8; ++c) {
        uint64_t rem = static_cast<uint64_t>(6 * c + 1);
        uint64_t t = 1500000ULL + rem;
        while (!is_prime_det(t)) { ++total_mr_tests; t += 48ULL; }
        ++total_mr_tests;

        ClassStats st{c, t, t, 0, UINT64_MAX, 1, 0, 0, true};
        int n_chars = std::snprintf(row_buf, sizeof(row_buf), "%d\t%llu\n",
                                    c, static_cast<unsigned long long>(t));
        cert_hasher.update(reinterpret_cast<const uint8_t*>(row_buf), static_cast<size_t>(n_chars));
        ++total_rows;

        while (t < STOP_BOUND) {
            uint64_t cand = t + GAP;
            bool found = false;
            while (cand > t) {
                ++total_mr_tests;
                if (is_prime_det(cand)) { found = true; break; }
                cand -= 48ULL;
            }
            if (!found) { st.ok = false; all_classes_ok = false; break; }
            uint64_t g = cand - t;
            if (g > st.max_gap) st.max_gap = g;
            if (g < st.min_gap) st.min_gap = g;
            t = cand;
            st.last_t = t;
            st.count++;

            n_chars = std::snprintf(row_buf, sizeof(row_buf), "%d\t%llu\n",
                                    c, static_cast<unsigned long long>(t));
            cert_hasher.update(reinterpret_cast<const uint8_t*>(row_buf), static_cast<size_t>(n_chars));
            ++total_rows;
        }

        st.L_c = 1039ULL + 16ULL * 480000ULL + 17ULL * ((st.first_t - 1ULL) / 3ULL);
        st.H_c = 1039ULL + 16ULL * 560000ULL + 17ULL * ((st.last_t - 1ULL) / 3ULL);
        stats[c] = st;
    }

    uint64_t cert_bytes = cert_hasher.total_bytes();
    std::string cert_sha256 = cert_hasher.final_hex();
    auto t_p2_end = std::chrono::steady_clock::now();
    double p2_sec = std::chrono::duration<double>(t_p2_end - t_p2_start).count();

    std::cout << "\n=== PART 2: SPARSE PRIME CHAINS (c = 0..7) ===\n";
    std::cout << "c\tfirst_t\t\tlast_t\t\tmin_gap\tmax_gap\tcount\tL_c\t\tH_c\t\tmod16\tok\n";
    for (int c = 0; c < 8; ++c) {
        const auto& st = stats[c];
        std::cout << st.c << "\t" << st.first_t << "\t\t" << st.last_t << "\t"
                  << st.min_gap << "\t" << st.max_gap << "\t" << st.count << "\t"
                  << st.L_c << "\t" << st.H_c << "\t"
                  << (st.L_c % 16) << "/" << (st.H_c % 16) << "\t"
                  << (st.ok ? "PASS" : "FAIL") << "\n";
    }
    std::cout << "All 8 classes succeeded: " << (all_classes_ok ? "PASS" : "FAIL") << "\n";
    std::cout << "Total certificate rows: " << total_rows << "\n";
    std::cout << "Total certificate bytes: " << cert_bytes << "\n";
    std::cout << "Total deterministic primality calls: " << total_mr_tests << "\n";
    std::cout << "Certificate SHA256: " << cert_sha256 << "\n";
    std::cout << std::fixed << std::setprecision(4) << "Part 2 elapsed: " << p2_sec << " s\n";

    uint64_t max_L_minus_15 = 0, min_H_plus_15_minus_9 = UINT64_MAX;
    int argmax_L = -1, argmin_H = -1;
    uint64_t max_L = 0, min_H = UINT64_MAX;
    uint32_t odd_res_mask = 0;
    for (int c = 0; c < 8; ++c) {
        uint64_t rL = stats[c].L_c % 16, rH = stats[c].H_c % 16;
        if (rL != rH || (rL % 2 == 0)) return 3;
        odd_res_mask |= (1u << (rL / 2));
        if (stats[c].L_c > max_L) { max_L = stats[c].L_c; argmax_L = c; }
        if (stats[c].H_c < min_H) { min_H = stats[c].H_c; argmin_H = c; }
        if (stats[c].L_c - 15ULL > max_L_minus_15) max_L_minus_15 = stats[c].L_c - 15ULL;
        if (stats[c].H_c + 15ULL - 9ULL < min_H_plus_15_minus_9)
            min_H_plus_15_minus_9 = stats[c].H_c + 15ULL - 9ULL;
    }

    auto is_covered_by_G = [&](uint64_t n) -> bool {
        if ((n & 1ULL) == 0) return false;
        for (int c = 0; c < 8; ++c)
            if ((n % 16ULL) == (stats[c].L_c % 16ULL))
                return (n >= stats[c].L_c && n <= stats[c].H_c);
        return false;
    };
    auto is_covered = [&](uint64_t n) -> bool {
        return is_covered_by_G(n) || is_covered_by_G(n + 9ULL);
    };

    bool low_sharp = (!is_covered(max_L_minus_15 - 1ULL));
    for (uint64_t n = max_L_minus_15; n <= max_L_minus_15 + 64ULL; ++n)
        if (!is_covered(n)) low_sharp = false;
    bool high_sharp = (!is_covered(min_H_plus_15_minus_9 + 1ULL));
    for (uint64_t n = min_H_plus_15_minus_9 - 64ULL; n <= min_H_plus_15_minus_9; ++n)
        if (!is_covered(n)) high_sharp = false;

    std::cout << "\n=== PART 3: ENDPOINT & COVERAGE AUDIT ===\n";
    std::cout << "All 8 odd residues mod 16 covered (mask==0xff): "
              << (odd_res_mask == 0xffu ? "PASS" : "FAIL") << "\n";
    std::cout << "max_c(L_c): " << max_L << " (achieved at c=" << argmax_L << ")\n";
    std::cout << "min_c(H_c): " << min_H << " (achieved at c=" << argmin_H << ")\n";
    std::cout << "Universal interval lower endpoint max_c(L_c - 15): " << max_L_minus_15 << "\n";
    std::cout << "Universal interval upper endpoint min_c(H_c + 15) - 9: " << min_H_plus_15_minus_9 << "\n";
    std::cout << "Lower endpoint sharp (U_low-1 uncovered, [U_low, U_low+64] all covered): "
              << (low_sharp ? "PASS" : "FAIL") << "\n";
    std::cout << "Upper endpoint sharp ([U_high-64, U_high] all covered, U_high+1 uncovered): "
              << (high_sharp ? "PASS" : "FAIL") << "\n";
    std::cout << "Universal interval count of integers: "
              << (min_H_plus_15_minus_9 - max_L_minus_15 + 1ULL) << "\n";

    auto t_end = std::chrono::steady_clock::now();
    double total_sec = std::chrono::duration<double>(t_end - t_start).count();
    std::cout << std::fixed << std::setprecision(4) << "\nTOTAL_ELAPSED_SEC: " << total_sec << "\n";

    bool overall_ok = p1_crosscheck_ok && (min_cnt >= 3) && all_classes_ok &&
                      (odd_res_mask == 0xffu) && low_sharp && high_sharp;
    std::cout << "OVERALL_VERDICT: " << (overall_ok ? "CERTIFIED" : "FAILED") << "\n";
    return overall_ok ? 0 : 1;
}
