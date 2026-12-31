# Finite bridge production: how to reproduce

## Seed counts
- Parameters: X = 300000000, p2 in [X, 1.69X], p3 in [1.70X, 1.99X], U = 147000000, V = 213000000.
- `seed_ntt_pilot.cpp` uses an NTT of length 2^26 modulo 469762049; all counts are below the modulus. `seed_verify_alt.cpp` recomputes every row with a different NTT (DIF/DIT), an odd-only sieve and the modulus 1811939329. No floating-point FFT and no probabilistic primality test are used.
- Output: 66,000,001 counts as u32 little-endian (264,000,004 bytes), SHA-256 635fb5c4b08f71d7042c4f9d7045a5f2bd0f6a2fb5093f650aa49ac6a4f23854. The minimum is 44,956, at R = 147003607.
- Measured: 52.7 s and 857 MB resident for the first program, 36.6 s for the second.

```sh
g++ -O3 -std=c++17 seed_ntt_pilot.cpp -o seed_ntt_pilot
g++ -O3 -std=c++17 seed_verify_alt.cpp -o seed_verify_alt
./seed_ntt_pilot 300000000 seed_counts_X300000000.u32le
sha256sum seed_counts_X300000000.u32le
./seed_verify_alt 300000000 seed_counts_X300000000.u32le
```

If the digest or the minimum differs, stop; do not substitute other inputs.

## Small pilot
X = 100000 gives 23,658 prime certificates (93,455 recursive nodes) and the interval [23794967, 170069189365346]; `coverage=false` is expected at this size. Running the generator a second time resumes and gives the same summary.

```sh
python -u ladder_generate.py ladder_exact_pilot --pilot --X 100000 --seed-min 35 --workers 4 --chunk 256
node ladder_verify.js ladder_exact_pilot
python -u ladder_generate.py ladder_exact_pilot --pilot --X 100000 --seed-min 35 --workers 4 --chunk 256
```

## Production
The first clusters lie at 2X in all 11 lanes. The common lower endpoint is 71036188131 (< 113341017634) and the upper endpoint is at least 2040000000000060836160854 (> 2·10^24). The base guard 44956 > floor(log(P1 P4 P5)/log X) holds, and each cap is below X^3, so b ≤ 2. Clusters per stage: 9, 5, 1.

```sh
python -u ladder_generate.py "$RUN_ROOT" --X 300000000 --seed-min 44956 --workers 8 --chunk 1024
node ladder_verify.js "$RUN_ROOT"
```

`RUN_ROOT` should be on persistent storage; reserve at least 3 GB. The generator writes gzip chunks of exact integer certificates with a deterministic hash chain and a checkpoint that is read back after each write. If it is interrupted, run the same command with the same `RUN_ROOT`: it checks the earlier chunks and continues. Do not change X, the caps or the seed minimum between runs. The verifier checks every primality proof and every inequality.

The production run gave 3,410,948 certificates (stage 1: 1,158,786; stage 2: 1,193,350; stage 3: 1,058,812) and the interval [71036188131, 2040005559820223545014963] with `coverage=true` (`../finite-production-result/final.json`).
