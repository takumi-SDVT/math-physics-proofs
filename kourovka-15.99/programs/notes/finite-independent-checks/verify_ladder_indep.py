"""Independent verifier (Claude/Duet) for the W1599-17 finite bridge certificate.
Written from the lemma statements and the certificate format only (not from Lina's verifier).
Checks: (1) seed pair counts recomputed here; (2) every cluster prime by deterministic strong-probable-prime
test to the first 13 prime bases (Sorenson-Webster 2017: smallest such pseudoprime psi13 = 3317044064679887385961981,
so this is a proof for n < psi13); optional --pocklington re-checks the supplied certificates with this code;
(3) cluster shape (size, AP, >=2X, <=cap, diameter<X, distinct); (4) forbidden-count lemma for the selection order
p5 -> p4 -> p1 -> base pair; (5) coverage recomputed per residue class mod 38 as exact integer intervals;
(6) chunk order and hash chain; (7) the final GNU interval and the two joins.
usage: python3 -I verify_ladder_indep.py RUN_ROOT [--workers N] [--pocklington] [--seed-file F.u32le]"""
import sys, os, json, gzip, hashlib, argparse, time
from math import gcd, isqrt
from multiprocessing import Pool

PSI13 = 3317044064679887385961981
BASES = (2,3,5,7,11,13,17,19,23,29,31,37,41)
LOW_JOIN = 113341017633 + 1      # R7 upper end + 1 (bridge must start at or below this GNU value)
HIGH_JOIN = 2*10**24 - 1          # analytic range starts at k = 2e24
GNU_CONST = 9410
STAGES = [  # (m, c, M, residues r mod M, cluster size K) from the F5 bridge lemma
    (4, 323, 8, [1,5], 9),
    (12, 136, 228, [1,13,25,37,49], 5),
    (4, 68, 76, [1,5,41,45], 1)]
MOD = 38

def sprp_all(n):
    if n < 2: return False
    for p in BASES:
        if n == p: return True
        if n % p == 0: return False
    d, s = n-1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in BASES:
        x = pow(a, d, n)
        if x == 1 or x == n-1: continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else:
            return False
    return True

def proven_prime(n):
    if n >= PSI13: raise ValueError('outside deterministic range')
    return sprp_all(n)

def pocklington_ok(node):
    n = int(node['n'])
    if n < 2: return False
    fs = node.get('factors')
    if not fs:
        if n > 10**8: return False
        return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))
    F = 1; seen = set()
    for q, e, a, sub in fs:
        q, e, a = int(q), int(e), int(a)
        if q in seen or e < 1 or not (1 < q < n) or int(sub['n']) != q or not pocklington_ok(sub): return False
        seen.add(q); F *= q**e
        if (n-1) % (q**e): return False
        if pow(a, n-1, n) != 1 or gcd(pow(a, (n-1)//q, n)-1, n) != 1: return False
    return (n-1) % F == 0 and F*F > n

def sha(b): return hashlib.sha256(b).hexdigest()

def check_lane(args):
    folder, j, r, X, cap, pock = args
    m, c, M, _, K = STAGES[j]
    errs = []; rows = []; shift = None
    cfg_raw = open(os.path.join(folder, 'config.json'), 'rb').read()
    cfg = json.loads(cfg_raw)
    for key, val in (('X', X), ('m', m), ('c', c), ('M', M), ('r', r), ('P', cap), ('L', K)):
        if int(cfg.get(key, -1)) != val: errs.append(f'config {key}={cfg.get(key)} expected {val}')
    files = sorted(f for f in os.listdir(folder) if f.startswith('chunk_'))
    prev_sha = '0'*64; nprime = 0
    for ix, f in enumerate(files):
        if f != 'chunk_%08d.jsonl.gz' % ix: errs.append(f'chunk name/order {f} at {ix}'); break
        raw = open(os.path.join(folder, f), 'rb').read()
        lines = gzip.decompress(raw).decode().strip().split('\n')
        head = json.loads(lines[0])
        if head.get('index') != ix or head.get('previous_sha256') != prev_sha or head.get('config_sha256') != sha(cfg_raw):
            errs.append(f'hash chain/header at {f}')
        for ln, line in enumerate(lines[1:]):
            rec = json.loads(line); ns = [int(x['n']) for x in rec]; where = f'{f}:{ln}'
            if len(ns) != K: errs.append(f'cluster size {len(ns)} at {where}'); continue
            if any(b <= a for a, b in zip(ns, ns[1:])): errs.append(f'not distinct/increasing at {where}')
            if ns[0] < 2*X or ns[-1] > cap: errs.append(f'outside [2X,cap] at {where}')
            if max(ns) - min(ns) >= X: errs.append(f'diameter >= X at {where}')
            for k, n in enumerate(ns):
                if n % M != r % M or (n-1) % m: errs.append(f'residue {n} at {where}')
                if not proven_prime(n): errs.append(f'NOT PRIME {n} at {where}')
                if pock and not pocklington_ok(rec[k]): errs.append(f'bad Pocklington certificate {n} at {where}')
                nprime += 1
            a = [(n-1)//m for n in ns]
            sh = {(c*x) % MOD for x in a}
            if len(sh) != 1: errs.append(f'mixed residue shift at {where}')
            else:
                s0 = sh.pop()
                if shift is None: shift = s0
                elif s0 != shift: errs.append(f'lane residue shift changes at {where}')
            rows.append((min(a), max(a)))
        prev_sha = sha(raw)
        if len(errs) > 50: break
    return (j, r, rows, shift, nprime, errs, prev_sha, len(files))

def norm(lo, hi, rho):
    lo2 = lo + ((rho - lo) % MOD); hi2 = hi - ((hi - rho) % MOD)
    return (lo2, hi2)

def merge(intervals, rho):
    iv = sorted(norm(l, h, rho) for l, h in intervals)
    iv = [x for x in iv if x[0] <= x[1]]
    out = []
    for l, h in iv:
        if out and l <= out[-1][1] + MOD: out[-1] = (out[-1][0], max(out[-1][1], h))
        else: out.append((l, h))
    return out

def seed_counts(X):
    import numpy as np
    cdiv = lambda a, b: -(-a//b)
    p2lo, p2hi = X, 169*X//100; p3lo, p3hi = cdiv(170*X, 100), 199*X//100
    U, V = cdiv(49*X, 100), 71*X//100
    n = p3hi//2+1; s = np.ones(n, dtype=bool); s[0] = False
    for i in range(1, isqrt(p3hi)//2+1):
        if s[i]: p = 2*i+1; s[p*p//2::p] = False
    isp = lambda v: s[v//2] & (v % 2 == 1)
    l2, h2 = cdiv(p2lo-1, 6), (p2hi-1)//6; l3, h3 = cdiv(p3lo-1, 12), (p3hi-1)//12
    A = isp(6*np.arange(l2, h2+1)+1).astype(np.float64); B = isp(12*np.arange(l3, h3+1)+1).astype(np.float64)
    counts = np.zeros(V-U+1, dtype=np.int64); err = 0.0
    for e in (0, 1):
        m0, m1 = cdiv(l3-e, 2), (h3-e)//2
        Be = B[(2*np.arange(m0, m1+1)+e)-l3]; L = 1
        while L < len(A)+len(Be): L *= 2
        cv = np.fft.irfft(np.fft.rfft(A, L)*np.fft.rfft(Be, L), L)[:len(A)+len(Be)-1]
        rr = np.rint(cv); err = max(err, float(np.abs(cv-rr).max()))
        R = 2*(l2+m0+np.arange(len(rr)))+e; sel = (R >= U) & (R <= V); counts[R[sel]-U] = rr[sel].astype(np.int64)
    assert err < 0.25
    return U, V, counts, (p2lo, p2hi, p3lo, p3hi)

def maxpow_below(X, P):  # largest k with X**k <= P-1
    k = 0
    while X**(k+1) <= P-1: k += 1
    return k

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('root'); ap.add_argument('--workers', type=int, default=os.cpu_count())
    ap.add_argument('--pocklington', action='store_true'); ap.add_argument('--seed-file')
    a = ap.parse_args(); t0 = time.time(); fail = []
    g = json.load(open(os.path.join(a.root, 'global_config.json')))
    X = int(g['X']); Ps = [int(x) for x in g['Ps']]; pilot = bool(g.get('pilot'))
    if max(Ps) >= PSI13: fail.append('cap beyond deterministic primality range')
    # seed and base-pair lemma
    if a.seed_file:
        import numpy as np
        cdiv = lambda x, y: -(-x//y); U, V = cdiv(49*X, 100), 71*X//100
        counts = np.fromfile(a.seed_file, dtype='<u4'); rng = None
        if len(counts) != V-U+1: fail.append('seed file length')
    else:
        U, V, counts, rng = seed_counts(X)
    if int(g['U']) != U or int(g['V']) != V: fail.append('seed R bounds in config differ')
    smin = int(counts.min())
    bad_base = sum(maxpow_below(X, P) for P in Ps)
    if not smin > bad_base: fail.append(f'seed min {smin} <= base-prime exclusions {bad_base}')
    if rng and not (rng[3] < 2*X and rng[2] > rng[1]): fail.append('base ranges')
    # cluster selection lemma: members >= 2X, caps; b = max # of prime divisors >= X of q-1 for q <= cap
    b = maxpow_below(X, max(Ps)); B = b + 2
    need = [2*B+1, B+1, 1]
    for j, (_, _, _, _, K) in enumerate(STAGES):
        if K < need[j]: fail.append(f'stage {j+1} cluster size {K} < {need[j]}')
    jobs = [(os.path.join(a.root, f'stage{j+1}', f'lane{r}'), j, r, X, Ps[j], a.pocklington)
            for j, st in enumerate(STAGES) for r in st[3]]
    with Pool(a.workers) as pool: res = pool.map(check_lane, jobs)
    total_primes = 0; cov = {0: (MOD*U, MOD*V)}
    for j in range(3):
        m, c, M, rs, K = STAGES[j]; new = {}
        for (jj, r, rows, shift, npr, errs, last, nch) in res:
            if jj != j: continue
            total_primes += npr; fail += [f'stage{j+1}/lane{r}: {e}' for e in errs]
            if not rows: fail.append(f'stage{j+1}/lane{r}: empty'); continue
            for rho, (A, H) in cov.items():
                rho2 = (rho + shift) % MOD
                pieces = merge([(A + c*amax, H + c*amin) for amin, amax in rows], rho2)
                if len(pieces) != 1: fail.append(f'stage{j+1}/lane{r}: GAP in coverage, residue {rho2}: {pieces[:3]}'); continue
                new.setdefault(rho2, []).append(pieces[0])
        cov = {}
        for rho2, lst in new.items():
            p = merge(lst, rho2)
            if len(p) != 1: fail.append(f'stage{j+1}: residue {rho2} union not contiguous')
            cov[rho2] = max(p, key=lambda x: x[1]-x[0])
        print(f'stage {j+1}: residues {len(cov)}, common [{max(v[0] for v in cov.values())}, {min(v[1] for v in cov.values())}]', flush=True)
    if len(cov) != MOD: fail.append(f'only {len(cov)} residues mod 38 covered')
    lo = max(v[0] for v in cov.values()) + GNU_CONST; hi = min(v[1] for v in cov.values()) + GNU_CONST
    joins = lo <= LOW_JOIN and hi >= HIGH_JOIN
    if not pilot and not joins: fail.append('final interval does not reach both joins')
    try:
        fin = json.load(open(os.path.join(a.root, 'final.json')))
        claim = [int(x) for x in fin['GNU_interval']]
        if claim != [lo, hi]: print(f'NOTE final.json claims {claim}, recomputed [{lo}, {hi}]')
    except Exception as e: print('NOTE final.json unreadable', e)
    out = {'verdict': 'PASS' if not fail else 'FAIL', 'GNU_interval': [str(lo), str(hi)], 'joins_reached': joins,
           'primes_proved': total_primes, 'seed_min': smin, 'base_exclusions': bad_base, 'B': B,
           'pocklington_checked': a.pocklington, 'seconds': round(time.time()-t0, 1), 'errors': fail[:30], 'n_errors': len(fail)}
    print(json.dumps(out, indent=1)); sys.exit(0 if not fail else 1)

if __name__ == '__main__': main()
