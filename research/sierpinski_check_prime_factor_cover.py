#!/usr/bin/env python3
"""Check residue covers and optionally repeat the two-family scan through 2000."""

from argparse import ArgumentParser
from functools import lru_cache
from math import isqrt
from time import perf_counter


M = 278_460

# (II, d, h, r) or (I, a, w, k), with one fixed Type II triple.
MOD23 = {
    2: ("II", 299, 10, 3),
    3: ("II", 69, 7, 2),
    5: ("I", 23, 1, 9),
    7: ("I", 23, 6, 59),
    8: ("II", 69, 2, 7),
    9: ("II", 69, 1, 14),
    10: ("I", 23, 6, 269),
    11: ("II", 69, 2, 1),
    12: ("II", 299, 3, 10),
    13: ("II", 1449, 58, 5),
    14: ("I", 23, 1, 294),
    15: ("I", 23, 1, 49),
    16: ("II", 1449, 5, 58),
    17: ("I", 1, 23, 4),
    18: ("I", 23, 1, 14),
    19: ("I", 1, 23, 29),
    20: ("I", 23, 1, 54),
    21: ("II", 69, 1, 2),
    22: ("fixed II", 1, 23, 24),
}
MOD29_EXTRA = {
    4: ("variable r, I", 1, 7, 174),
    7: ("I", 87, 1, 149),
    25: ("I", 87, 1, 254),
}

# These keys are t residues, where p = 1 + M*t.
LIFT115 = {
    18: ("affine II", 10, 1, 69),
    41: ("I", 5, 1, 9),
    43: ("variable r, I", 1, 35, 69),
    64: ("I", 5, 1, 14),
    66: ("I", 5, 1, 9),
    89: ("I", 5, 1, 14),
    110: ("variable r, I", 1, 5, 1449),
}
LIFT2185 = {
    202: ("I", 35, 19, 1119),
    411: ("I", 161, 19, 454),  # This certificate already has period M*437.
    432: ("I", 161, 19, 5424),
    1812: ("I", 95, 1, 69),
    1927: ("affine II", 266, 1, 69),
}

EXPECTED_RAW = {
    19: {1, 2, 3, 6, 7, 10, 11, 13, 16},
    23: {1, 4, 6, 22},
    29: {1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 15, 17, 18, 21, 22},
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=8192)
def divisors(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return small + [n // d for d in reversed(small) if d * d != n]


def unit_misses(ell):
    """Enumerate both requested constant-parameter families at period M*ell."""
    type_i, type_ii = set(), set()
    # If d or m divides M, the necessary congruence would be at p = 1.
    # The size inequalities in the note exclude that case in both families.
    for base in divisors(M // 5):
        d = base * ell
        if d % 5 == 4:
            for h in divisors((d + 1) // 5):
                for r in divisors((d + 1) // (5 * h)):
                    if (h + r) % base == 0:
                        type_ii.add(-r * pow(h, -1, ell) % ell)

        m = 5 * d
        g = 5 * base
        for a in divisors(d):
            n = m * a + 1
            # Both factors of n must be -1 modulo g. The smaller is <= sqrt(n).
            for f in range(g - 1, isqrt(n) + 1, g):
                k, remainder = divmod(n, f)
                if remainder == 0:
                    type_i.update((-f % ell, -k % ell))
    return set(range(1, ell)) - type_i - type_ii


def representative(residue, ell):
    return 1 + M * ((residue - 1) * pow(M, -1, ell) % ell)


def check_certificate(p, period, certificate):
    """Verify the certificate at p and return its parameters (r, s, k, h, w)."""
    kind, u, v, z = certificate
    claim = (p, period, certificate)
    type_i = kind in ("I", "affine I", "fixed I", "variable r, I", "variable w, I")
    if kind == "II":
        d, h, a = u, v, z
        w, remainder = divmod(d + 1, 5 * h * a)
        b = (h * p + a) // d
        k = (a + b) // h
        condition = (d % 5 == 4 and period % d == 0 and remainder == 0
                     and (h * p + a) % d == 0)
    elif kind in ("I", "affine I"):
        a, w, k = u, v, z
        m = 5 * a * w
        f, remainder = divmod(m * a + 1, k)
        h = (p + f) // m
        b = k * h - a
        condition = period % m == 0 and remainder == 0 and (p + f) % m == 0
    elif kind in ("fixed I", "fixed II"):
        a, b, k = u, v, z
        m = 5 * a * b
        numerator = p * k + 1 if type_i else p + k
        h, w = (a + b) // k, numerator // m
        condition = period % m == 0 and numerator % m == 0 and (a + b) % k == 0
    elif kind == "affine II":
        a, w, k = u, v, z
        m = 5 * a * w
        b = (p + k) // m
        h = (a + b) // k
        condition = period % (m * k) == 0 and (p + k + m * a) % (m * k) == 0
    elif kind == "variable r, I":
        w, h, f = u, v, z
        m = 5 * w * h
        a = (p + f) // m
        k = (5 * w * a**2 + 1) // f
        b = k * h - a
        delta = period // m
        condition = (period % m == 0 and (p + f) % m == 0
                     and (5 * w * a**2 + 1) % f == 0
                     and 10 * w * a * delta % f == 0 and 5 * w * delta**2 % f == 0)
    elif kind == "variable w, I":
        a, h, f = u, v, z
        m = 5 * a * h
        w = (p + f) // m
        k = (5 * a**2 * w + 1) // f
        b = k * h - a
        condition = (period % m == 0 and (p + f) % m == 0
                     and (5 * a**2 * w + 1) % f == 0 and (5 * a**2 * (period // m)) % f == 0)
    elif kind == "variable k, II":
        a, w, h = u, v, z
        m = 5 * a * w * h - 1
        k = (p + 5 * a**2 * w) // m
        b = k * h - a
        condition = period % m == 0 and (p + 5 * a**2 * w) % m == 0
    else:
        raise ValueError(f"Unknown certificate {kind}")
    require(condition and min(p, a, b, k, h, w) > 0 and a + b == k * h, claim)
    require(5 * a * b * w == (p * k + 1 if type_i else p + k), claim)
    x, y, z = (p * w * a * b, w * h * a, w * h * b) if type_i else (
        w * a * b, p * w * h * a, p * w * h * b)
    require(5 * x * y * z == p * (x * y + x * z + y * z), claim)
    return a, b, k, h, w


def check_projections():
    for ell, expected in EXPECTED_RAW.items():
        remaining = unit_misses(ell)
        require(remaining == expected, (ell, remaining))
        print(f"Two-family misses modulo {ell} = {sorted(remaining)}")

    for ell, table in ((23, MOD23), (29, MOD29_EXTRA)):
        for x, certificate in table.items():
            check_certificate(representative(x, ell), M * ell, certificate)
    require(set(range(1, 23)) - MOD23.keys() == {1, 4, 6}, "Modulo 23 cover")
    old29 = {1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25}
    require(old29 - MOD29_EXTRA.keys() == {1, 2, 5, 6, 8, 11, 15, 18, 21, 22},
            "Modulo 29 cover")

    for t, certificate in LIFT115.items():
        check_certificate(1 + M * t, M * 115, certificate)
    require({t for t in range(115) if (1 + M * t) % 23 in (4, 6)} - LIFT115.keys()
            == {20, 87, 112}, "Lifts modulo 115")
    require((1 + M * 87) % 25 == 21, "Cofactor-five case")

    for t, certificate in LIFT2185.items():
        modulus = 437 if t == 411 else 2185
        check_certificate(1 + M * t, M * modulus, certificate)
    require(((1 + M * 411) % 23, (1 + M * 411) % 19) == (4, 10), "Residue pair")
    require({t for t in range(87, 2185, 115) if (1 + M * t) % 19 in (1, 2, 7, 10, 11)}
            - LIFT2185.keys() == {1007} and (1 + M * 1007) % 19 == 1, "Modulo 19 lifts")
    require(23 % 19 not in (1, 7, 11), "Gap-19 subgroup exclusion")
    print("Verified the modulo 23 and 29 covers and the joint modulo 23 and 19 exclusions.")


def scan():
    start = perf_counter()
    primes, classes = 0, 0
    best = (2000, 0)
    for ell in range(2, 2001):
        if M % ell == 0 or any(ell % d == 0 for d in range(2, isqrt(ell) + 1)):
            continue
        primes += 1
        classes += ell - 1
        best = min(best, (len(unit_misses(ell)), ell))
    require((primes, classes, best) == (297, 276_706, (4, 23)), "Scan totals")
    print(f"Scanned {primes} primes and {classes} unit classes in {perf_counter() - start:.2f} s.")
    print(f"Smallest two-family miss count = {best[0]} at ell = {best[1]}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    check_projections()
    if args.scan:
        scan()
