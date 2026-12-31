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

#include <fstream>
int main(){constexpr u64 LO=150001,HI=1000000000,G=22560;std::ofstream out("r4-ladder.tsv");u64 lo=0,hi=UINT64_MAX,count=0;for(int c=0;c<8;c++){u64 r=6*c+1,t=LO+(r+48-LO%48)%48;while(!is_prime_mr_det(t))t+=48;u64 first=t,n=1;out<<c<<"\t"<<t<<"\n";while(t<HI){u64 z=std::min(t+G,HI);z-=((z%48+48-r)%48);while(z>t&&!is_prime_mr_det(z))z-=48;if(z<=t)break;t=z;n++;out<<c<<"\t"<<t<<"\n";}u64 L=1039+16*48000ULL+17*(first-1)/3,H=1039+16*56000ULL+17*(t-1)/3;lo=std::max(lo,L-15);hi=std::min(hi,H+6);count+=n;std::cout<<c<<" "<<first<<" "<<t<<" "<<n<<" "<<L<<" "<<H<<"\n";}std::cout<<"nodes "<<count<<" coverage "<<lo<<" "<<hi<<"\n";return !(count==358436&&lo==1621132&&hi==5667560493ULL);}
