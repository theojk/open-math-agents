#!/usr/bin/env python3
"""Search for an original H2 prime that is twelve-neutral and misses both
gap-29 predicates.  Standard library only.

    python3 -B research/sierpinski_check_joint29_search.py [jstart] [jstop]

Search family: p = 1 + 8075340*j, 8075340 = 278460*29.  On p = 1 (mod 29)
both gap-29 predicates miss as soon as every prime factor of
Q_I = (29p+1)/30 and Q_II = (p+29)/30 is 1 mod 29 (see
SierpinskiJoint29Search.md).  The script nevertheless re-checks both
predicates directly from the full factorizations of n and M.

Certification policy.  A "fail" is always certified by an explicit prime
factor q with q % m != 1.  A "pass" needs a complete factorization whose
prime factors are proved prime: trial division below TRIAL**2, or
Miller-Rabin with the first thirteen prime bases below 3.317e24, which is
deterministic in that range (Sorenson-Webster 2015).  Cofactors above that
bound are reported as "probable" and never count as certified.  The default
range j < 545000 keeps p < 4.401e12, so N1 = (p^2+5)/6 and every other form
stay inside the deterministic range.
"""
import math
import sys

STEP = 278460 * 29
TRIAL = 20000
MR_BOUND = 3317044064679887385961981
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)


def small_primes(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


PRIMES = small_primes(TRIAL)


def miller_rabin(n, bases=MR_BASES):
    if n < 2:
        return False
    for q in bases:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def prime_status(n):
    """'prime' (proved), 'composite' (proved), or 'probable'."""
    if n < 2:
        return "composite"
    if n < TRIAL * TRIAL:
        return "prime" if all(n % q for q in PRIMES if q * q <= n) else "composite"
    if not miller_rabin(n):
        return "composite"
    return "prime" if n < MR_BOUND else "probable"


def rho(n, limit=200000):
    if n % 2 == 0:
        return 2
    for c in range(1, 20):
        x = y = 2
        d = 1
        f = lambda v: (v * v + c) % n
        for _ in range(limit):
            x = f(x)
            y = f(f(y))
            d = math.gcd(abs(x - y), n)
            if d != 1:
                break
        if 1 < d < n:
            return d
    return None


def factor(n):
    """Return (dict prime->exp, ok).  ok False if some piece is unproved."""
    fac, ok = {}, True
    for q in PRIMES:
        if q * q > n:
            break
        while n % q == 0:
            fac[q] = fac.get(q, 0) + 1
            n //= q
    stack = [n] if n > 1 else []
    while stack:
        c = stack.pop()
        st = prime_status(c)
        if st == "prime":
            fac[c] = fac.get(c, 0) + 1
            continue
        if st == "probable":
            ok = False
            fac[c] = fac.get(c, 0) + 1
            continue
        d = rho(c)
        if d is None:
            return fac, False
        stack += [d, c // d]
    return fac, ok


def neutral(n, m):
    """('pass'|'fail'|'unknown', witness or factorization)."""
    for q in PRIMES:
        if q * q > n:
            break
        if n % q == 0 and q % m != 1:
            return "fail", q
    fac, ok = factor(n)
    for q in fac:
        if q % m != 1:
            return "fail", q
    return ("pass" if ok else "unknown"), fac


def divisor_residues_sq(fac, mod):
    """All residues mod `mod` of divisors of N^2, N = prod q^e."""
    s = {1}
    for q, e in fac.items():
        powers = [pow(q, i, mod) for i in range(2 * e + 1)]
        s = {a * b % mod for a in s for b in powers}
    return s


def merge(*facs):
    out = {}
    for f in facs:
        for q, e in f.items():
            out[q] = out.get(q, 0) + e
    return out


def twelve_tests(p):
    return [
        ("(p^2+5)/6", (p * p + 5) // 6, 5),
        ("(5p+1)/6", (5 * p + 1) // 6, 5),
        ("(p^2+20)/21", (p * p + 20) // 21, 5),
        ("(20p+1)/21", (20 * p + 1) // 21, 5),
        ("(p+5)/6", (p + 5) // 6, 5),
        ("(p+20)/21", (p + 20) // 21, 5),
        ("(p+4)/5", (p + 4) // 5, 4),
        ("(4p+1)/5", (4 * p + 1) // 5, 4),
        ("(p+9)/10", (p + 9) // 10, 9),
        ("(9p+1)/10", (9 * p + 1) // 10, 9),
        ("(p+14)/15", (p + 14) // 15, 7),
        ("(14p+1)/15", (14 * p + 1) // 15, 7),
    ]


def examine(p):
    """Full report for a candidate that already passed the cheap screens."""
    qi, qii = (29 * p + 1) // 30, (p + 29) // 30
    fi, _ = factor(qi)
    fii, _ = factor(qii)
    n, M = 6 * qi, 6 * qii
    res_n = divisor_residues_sq(merge({2: 1, 3: 1}, fi), 29)
    res_M = divisor_residues_sq(merge({2: 1, 3: 1}, fii), 29)
    miss_a = (-n) % 29 not in res_n          # no d | n^2, 29 | d + n
    miss_b = all((5 * e + 1) % 29 for e in res_M)  # no e | M^2, 29 | 5e + 1
    results = [(name, *neutral(val, m)) for name, val, m in twelve_tests(p)]
    return miss_a, miss_b, results


def search(jstart, jstop):
    best = []
    for j in range(jstart, jstop):
        p = 1 + STEP * j
        if p <= 18001 or prime_status(p) != "prime":
            continue
        # gap-29 quotients: every prime factor 1 mod 29 (cheap fail first)
        if neutral((p + 29) // 30, 29)[0] != "pass":
            continue
        if neutral((29 * p + 1) // 30, 29)[0] != "pass":
            continue
        head = (p + 4) // 5
        hs, hf = neutral(head, 4)
        if hs != "pass" or sum(hf.values()) < 2:   # composite head, all 1 mod 4
            continue
        miss_a, miss_b, results = examine(p)
        if not (miss_a and miss_b):
            raise AssertionError(f"lemma violated at p={p}")
        passed = sum(r[1] == "pass" for r in results)
        line = (passed, p, j, [(r[0], r[1], r[2] if r[1] == "fail" else None)
                                for r in results])
        best.append(line)
        print(f"p={p} j={j} t={(p - 1) // 278460} neutral={passed}/12 "
              + " ".join(f"{r[0]}:{r[1]}" + (f"[{r[2]}]" if r[1] == "fail" else "")
                         for r in results), flush=True)
        if passed == 12:
            print(f"FULL HIT p={p}", flush=True)
    return best


if __name__ == "__main__":
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    b = int(sys.argv[2]) if len(sys.argv) > 2 else 545000
    out = search(a, b)
    out.sort(key=lambda x: -x[0])
    print(f"scope: p = 1 + {STEP}*j, {a} <= j < {b}; H2 + joint-miss survivors: {len(out)}")
    if out:
        print(f"best: p={out[0][1]} with {out[0][0]}/12 certified neutral quotients")
