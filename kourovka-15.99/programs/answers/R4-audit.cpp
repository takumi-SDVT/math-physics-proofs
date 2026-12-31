// W1599-17-R4-FINITE-PRIME-LADDER-AUDIT
// Independent deterministic C++17 verification of:
//   1. Pair counts for (p-1)/6 + (q-1)/4 = R, R in [48000, 56000], p in P, q in Q, p != q
//   2. Pairwise nondivisibility and divisor exclusion bounds
//   3. All 8 greedy prime ladders t == 6c+1 (mod 48) in (150000, 10^9] with gap bound 22560
//   4. Independent primality cross-check (segmented Sieve of Eratosthenes + deterministic Miller-Rabin)
//   5. Exact arithmetic-progression coverage and boundary analysis for G and G-9

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;

// Deterministic Miller-Rabin for all n < 4,759,123,141 (Jaeschke 1993) using bases {2, 7, 61}.
static inline u64 mul_mod(u64 a, u64 b, u64 m) {
    return (u64)((u128)a * b % m);
}

static inline u64 pow_mod(u64 a, u64 d, u64 m) {
    u64 res = 1;
    a %= m;
    while (d > 0) {
        if (d & 1) res = mul_mod(res, a, m);
        a = mul_mod(a, a, m);
        d >>= 1;
    }
    return res;
}

static bool is_prime_mr_det(u64 n) {
    if (n < 2) return false;
    static constexpr u64 small_primes[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 61};
    for (u64 p : small_primes) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        ++s;
    }
    static constexpr u64 bases[] = {2, 7, 61};
    for (u64 a : bases) {
        if (a % n == 0) continue;
        u64 x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

struct LadderState {
    int c = 0;
    u64 start_t = 0;
    u64 cur_t = 0;
    u64 best_next = 0;
    u64 ladder_primes = 0;   // number of primes in ladder (nodes)
    u64 ladder_steps = 0;    // number of transitions (edges = nodes - 1)
    u64 max_ladder_gap = 0;  // max gap taken by greedy ladder
    u64 prev_any_prime = 0;  // previous prime in this AP (for true AP max gap)
    u64 max_ap_gap = 0;      // true maximum prime gap in this AP in (150000, 10^9]
    u64 max_ap_gap_at = 0;   // upper prime where max_ap_gap occurs
    u64 total_ap_primes = 0; // total primes in this AP in (150000, 10^9]
    bool failed = false;
    u64 fail_at_t = 0;
    u64 fail_next_p = 0;
    u64 mr_checked = 0;
    u64 mr_mismatches = 0;
};

int main() {
    auto t0 = std::chrono::steady_clock::now();

    constexpr u64 LIMIT = 1000000000ULL;       // 10^9
    constexpr u64 PQ_LO = 100000ULL;
    constexpr u64 PQ_HI = 150000ULL;
    constexpr u64 R_LO = 48000ULL;
    constexpr u64 R_HI = 56000ULL;
    constexpr u64 GAP_BOUND = 22560ULL;        // 48 * 470
    constexpr u64 BASE_SIEVE_MAX = 150000ULL;  // >= sqrt(10^9) = 31622.77

    // ------------------------------------------------------------
    // Step 1: Base Sieve of Eratosthenes up to 150000
    // ------------------------------------------------------------
    std::vector<uint8_t> is_comp(BASE_SIEVE_MAX + 1, 0);
    is_comp[0] = is_comp[1] = 1;
    for (u64 i = 2; i * i <= BASE_SIEVE_MAX; ++i) {
        if (!is_comp[i]) {
            for (u64 j = i * i; j <= BASE_SIEVE_MAX; j += i) {
                is_comp[j] = 1;
            }
        }
    }

    std::vector<u64> base_primes; // odd primes <= sqrt(10^9) = 31622
    constexpr u64 SQRT_LIMIT = 31622ULL;
    for (u64 i = 3; i <= SQRT_LIMIT; i += 2) {
        if (!is_comp[i]) base_primes.push_back(i);
    }

    // Cross-check every integer in [100000, 150000] between Sieve and deterministic MR
    u64 pq_mr_mismatches = 0;
    std::vector<u64> P, Q;
    for (u64 n = PQ_LO; n <= PQ_HI; ++n) {
        bool sieve_p = !is_comp[n];
        bool mr_p = is_prime_mr_det(n);
        if (sieve_p != mr_p) ++pq_mr_mismatches;
        if (sieve_p) {
            if (n % 6 == 1) P.push_back(n);
            if (n % 4 == 1) Q.push_back(n);
        }
    }

    // Direct check of pairwise nondivisibility in P x Q (for distinct p, q)
    u64 pq_div_violations = 0;
    for (u64 p : P) {
        for (u64 q : Q) {
            if (p == q) continue;
            if ((q - 1) % p == 0 || (p - 1) % q == 0) {
                ++pq_div_violations;
            }
        }
    }

    // Count ordered distinct (p, q) in P x Q with (p-1)/6 + (q-1)/4 == R
    const size_t R_LEN = (size_t)(R_HI - R_LO + 1);
    std::vector<u64> count_distinct(R_LEN, 0);
    std::vector<u64> count_equal(R_LEN, 0);

    for (u64 p : P) {
        u64 a = (p - 1) / 6;
        for (u64 q : Q) {
            u64 b = (q - 1) / 4;
            u64 R = a + b;
            if (R >= R_LO && R <= R_HI) {
                if (p != q) {
                    count_distinct[R - R_LO]++;
                } else {
                    count_equal[R - R_LO]++;
                }
            }
        }
    }

    u64 min_cnt = std::numeric_limits<u64>::max(), min_R = 0;
    u64 max_cnt = 0, max_R = 0;
    u64 total_pairs_in_R = 0;
    u64 equal_hits_in_R = 0;
    for (size_t i = 0; i < R_LEN; ++i) {
        u64 c = count_distinct[i];
        u64 R = R_LO + i;
        total_pairs_in_R += c;
        equal_hits_in_R += count_equal[i];
        if (c < min_cnt) { min_cnt = c; min_R = R; }
        if (c > max_cnt) { max_cnt = c; max_R = R; }
    }

    std::cout << "=== PART 1: P, Q AND PAIR COUNTS ===\n";
    std::cout << "Base odd primes <= sqrt(10^9) (31622): " << base_primes.size()
              << " (plus prime 2 => " << (base_primes.size() + 1) << ")\n";
    std::cout << "Sieve vs deterministic MR mismatches in [100000, 150000]: " << pq_mr_mismatches << "\n";
    std::cout << "|P| (primes in [100000, 150000], p == 1 mod 6): " << P.size() << "\n";
    std::cout << "|Q| (primes in [100000, 150000], q == 1 mod 4): " << Q.size() << "\n";
    std::cout << "Pairwise divisibility violations (p|q-1 or q|p-1, p!=q): " << pq_div_violations << "\n";
    std::cout << "R range: [" << R_LO << ", " << R_HI << "] (" << R_LEN << " integers)\n";
    std::cout << "Min distinct ordered (p,q) count: " << min_cnt
              << " (first attained at R = " << min_R << ", 12R+5 = " << (12 * min_R + 5) << ")\n";
    std::cout << "Max distinct ordered (p,q) count: " << max_cnt
              << " (first attained at R = " << max_R << ", 12R+5 = " << (12 * max_R + 5) << ")\n";
    std::cout << "Mean distinct ordered (p,q) count: " << std::fixed << std::setprecision(4)
              << (double)total_pairs_in_R / (double)R_LEN << "\n";
    std::cout << "Excluded p == q hits in R range: " << equal_hits_in_R << "\n";
    std::cout << "Min usable pairs after excluding at most 2 pairs for t-1 divisor: "
              << (min_cnt >= 2 ? min_cnt - 2 : 0) << "\n\n";

    // ------------------------------------------------------------
    // Step 2: Segmented Sieve of Eratosthenes over (150000, 10^9]
    //         Building all 8 greedy prime ladders in a single pass
    // ------------------------------------------------------------
    std::array<LadderState, 8> ladders;
    for (int c = 0; c < 8; ++c) ladders[c].c = c;

    constexpr u64 SEG_ODDS = 1ULL << 20; // 1,048,576 odd numbers per segment
    std::vector<uint8_t> seg(SEG_ODDS);

    const size_t nbp = base_primes.size();
    std::vector<u64> next_mult(nbp);
    constexpr u64 FIRST_ODD = 150001ULL;
    for (size_t i = 0; i < nbp; ++i) {
        u64 p = base_primes[i];
        u64 m = std::max(p * p, ((FIRST_ODD + p - 1) / p) * p);
        if ((m & 1) == 0) m += p;
        next_mult[i] = m;
    }

    auto process_prime = [&](u64 p) {
        if (p % 6 != 1) return;
        int c = (int)((p - 1) / 6 % 8);
        LadderState& st = ladders[c];
        st.total_ap_primes++;
        if (st.prev_any_prime != 0) {
            u64 ap_gap = p - st.prev_any_prime;
            if (ap_gap > st.max_ap_gap) {
                st.max_ap_gap = ap_gap;
                st.max_ap_gap_at = p;
            }
        }
        st.prev_any_prime = p;

        if (st.failed) return;

        if (st.cur_t == 0) {
            st.start_t = p;
            st.cur_t = p;
            st.ladder_primes = 1;
            st.ladder_steps = 0;
            st.mr_checked++;
            if (!is_prime_mr_det(p)) st.mr_mismatches++;
            return;
        }

        if (p <= st.cur_t + GAP_BOUND) {
            st.best_next = p;
        } else {
            if (st.best_next == 0) {
                st.failed = true;
                st.fail_at_t = st.cur_t;
                st.fail_next_p = p;
                return;
            }
            u64 step_gap = st.best_next - st.cur_t;
            if (step_gap > st.max_ladder_gap) st.max_ladder_gap = step_gap;
            st.cur_t = st.best_next;
            st.ladder_primes++;
            st.ladder_steps++;
            st.mr_checked++;
            if (!is_prime_mr_det(st.cur_t)) st.mr_mismatches++;
            st.best_next = 0;

            if (p <= st.cur_t + GAP_BOUND) {
                st.best_next = p;
            } else {
                st.failed = true;
                st.fail_at_t = st.cur_t;
                st.fail_next_p = p;
            }
        }
    };

    for (u64 seg_lo = FIRST_ODD; seg_lo <= LIMIT; seg_lo += 2 * SEG_ODDS) {
        u64 seg_hi = std::min(LIMIT, seg_lo + 2 * SEG_ODDS - 2);
        if ((seg_hi & 1) == 0) --seg_hi;
        if (seg_lo > seg_hi) break;
        u64 count_odds = (seg_hi - seg_lo) / 2 + 1;

        std::fill(seg.begin(), seg.begin() + count_odds, 0);

        for (size_t i = 0; i < nbp; ++i) {
            u64 p = base_primes[i];
            u64 m = next_mult[i];
            if (m <= seg_hi) {
                u64 idx = (m - seg_lo) >> 1;
                for (; idx < count_odds; idx += p) {
                    seg[idx] = 1;
                }
                next_mult[i] = seg_lo + (idx << 1);
            }
        }

        for (u64 idx = 0; idx < count_odds; ++idx) {
            if (!seg[idx]) {
                u64 p = seg_lo + (idx << 1);
                process_prime(p);
            }
        }
    }

    for (int c = 0; c < 8; ++c) {
        LadderState& st = ladders[c];
        if (!st.failed && st.best_next > st.cur_t) {
            u64 step_gap = st.best_next - st.cur_t;
            if (step_gap > st.max_ladder_gap) st.max_ladder_gap = step_gap;
            st.cur_t = st.best_next;
            st.ladder_primes++;
            st.ladder_steps++;
            st.mr_checked++;
            if (!is_prime_mr_det(st.cur_t)) st.mr_mismatches++;
            st.best_next = 0;
        }
    }

    // ------------------------------------------------------------
    // Step 3: Report ladders and exact boundary intervals
    // ------------------------------------------------------------
    std::cout << "=== PART 2: EIGHT GREEDY PRIME LADDERS (c = 0..7) ===\n";
    std::cout << "Columns: c | start_t | end_t | ladder_primes | ladder_steps | max_ladder_gap | L_c | H_c | max_ap_gap (at p) | total_ap_primes | mr_mismatches | status\n";

    u64 max_L = 0;
    u64 min_H = std::numeric_limits<u64>::max();
    bool any_fail = false;
    u64 total_mr_checked = 0, total_mr_mismatches = 0;
    std::array<u64, 8> L_arr{}, H_arr{};

    for (int c = 0; c < 8; ++c) {
        const auto& st = ladders[c];
        u64 L_c = 1039ULL + 16ULL * R_LO + 17ULL * ((st.start_t - 1ULL) / 3ULL);
        u64 H_c = 1039ULL + 16ULL * R_HI + 17ULL * ((st.cur_t - 1ULL) / 3ULL);
        L_arr[c] = L_c;
        H_arr[c] = H_c;

        assert((L_c % 16) == (u64)((15 + 2 * c) % 16));
        assert((H_c % 16) == (u64)((15 + 2 * c) % 16));

        if (L_c > max_L) max_L = L_c;
        if (H_c < min_H) min_H = H_c;
        if (st.failed) any_fail = true;
        total_mr_checked += st.mr_checked;
        total_mr_mismatches += st.mr_mismatches;

        std::cout << c << " | "
                  << st.start_t << " | "
                  << st.cur_t << " | "
                  << st.ladder_primes << " | "
                  << st.ladder_steps << " | "
                  << st.max_ladder_gap << " | "
                  << L_c << " | "
                  << H_c << " | "
                  << st.max_ap_gap << " (at " << st.max_ap_gap_at << ") | "
                  << st.total_ap_primes << " | "
                  << st.mr_mismatches << " | "
                  << (st.failed ? "FAIL" : "OK") << "\n";
        if (st.failed) {
            std::cout << "  FAIL detail: stuck at t=" << st.fail_at_t
                      << ", next prime in AP is " << st.fail_next_p
                      << " (gap=" << (st.fail_next_p - st.fail_at_t) << ")\n";
        }
    }

    // Exact coverage helper for any integer m using the verified residue intervals [L_c, H_c]
    auto is_covered_G = [&](u64 m) -> bool {
        if ((m & 1) == 0) return false;
        int r = (int)(m % 16);
        int c = ((r - 15 + 16) % 16) / 2;
        return m >= L_arr[c] && m <= H_arr[c];
    };
    auto is_covered_any = [&](u64 m) -> bool {
        if (m & 1) return is_covered_G(m);
        return is_covered_G(m + 9);
    };

    u64 largest_uncovered_odd_below = 0;
    for (int c = 0; c < 8; ++c) {
        largest_uncovered_odd_below = std::max(largest_uncovered_odd_below, L_arr[c] - 16);
    }
    u64 exact_odd_lo = largest_uncovered_odd_below + 2;

    u64 smallest_uncovered_odd_above = std::numeric_limits<u64>::max();
    for (int c = 0; c < 8; ++c) {
        smallest_uncovered_odd_above = std::min(smallest_uncovered_odd_above, H_arr[c] + 16);
    }
    u64 exact_odd_hi = smallest_uncovered_odd_above - 2;

    u64 exact_even_lo = exact_odd_lo - 9;
    u64 exact_even_hi = exact_odd_hi - 9;

    // Exact maximal contiguous all-integer interval:
    // largest uncovered odd below is largest_uncovered_odd_below;
    // largest uncovered even below is largest_uncovered_odd_below - 9 < largest_uncovered_odd_below.
    // Hence largest uncovered integer below is largest_uncovered_odd_below (odd),
    // so exact_all_lo = largest_uncovered_odd_below + 1 (even!).
    u64 exact_all_lo = largest_uncovered_odd_below + 1;
    // Smallest uncovered even above is smallest_uncovered_odd_above - 9 < smallest_uncovered_odd_above.
    // Hence smallest uncovered integer above is smallest_uncovered_odd_above - 9 (even),
    // so exact_all_hi = smallest_uncovered_odd_above - 10 (odd!).
    u64 exact_all_hi = smallest_uncovered_odd_above - 10;

    // Direct boundary assertions
    assert(!is_covered_any(exact_all_lo - 1));
    for (u64 m = exact_all_lo; m <= exact_all_lo + 32; ++m) assert(is_covered_any(m));
    for (u64 m = exact_all_hi - 32; m <= exact_all_hi; ++m) assert(is_covered_any(m));
    assert(!is_covered_any(exact_all_hi + 1));

    auto t1 = std::chrono::steady_clock::now();
    double elapsed_s = std::chrono::duration<double>(t1 - t0).count();

    std::cout << "\n=== PART 3: COVERAGE INTERVALS & SUMMARY ===\n";
    std::cout << "Any ladder failure: " << (any_fail ? "YES" : "NO") << "\n";
    std::cout << "Total ladder primes cross-checked by deterministic MR: " << total_mr_checked
              << " (mismatches: " << total_mr_mismatches << ")\n";
    std::cout << "Conservative common odd interval [max_c L_c, min_c H_c]: [" << max_L << ", " << min_H << "]\n";
    std::cout << "Conservative common all-integer interval [max_c L_c, min_c H_c - 9]: [" << max_L << ", " << (min_H - 9) << "]\n";
    std::cout << "Exact maximal contiguous odd interval (G): [" << exact_odd_lo << ", " << exact_odd_hi << "]\n";
    std::cout << "  (largest uncovered odd below = " << largest_uncovered_odd_below
              << ", smallest uncovered odd above = " << smallest_uncovered_odd_above << ")\n";
    std::cout << "Exact maximal contiguous even interval (G-9): [" << exact_even_lo << ", " << exact_even_hi << "]\n";
    std::cout << "Exact maximal contiguous all-integer interval ({G, G-9}): [" << exact_all_lo << ", " << exact_all_hi << "]\n";
    std::cout << "  (verified: " << (exact_all_lo - 1) << " uncovered, " << exact_all_lo
              << ".." << exact_all_hi << " all covered, " << (exact_all_hi + 1) << " uncovered)\n";
    std::cout << "Elapsed wall time: " << std::fixed << std::setprecision(3) << elapsed_s << " s\n";

    return 0;
}
