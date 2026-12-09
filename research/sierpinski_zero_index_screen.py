"""Segmented small-prime sieve for the zero-index H2 progression."""

import argparse
from math import lcm
import sys

from sierpinski_check_adaptive42 import prime_sieve, quotient_specs, require
from sierpinski_check_square_pell_variable import residue_tables
from sierpinski_further_prime_tuple import B29


BASE = 278460
L = 1863037453200
STEP = BASE * L


def check_zero_class():
    pairs, extra, classes = residue_tables()
    require((sum(map(len, pairs.values())), len(extra), len(classes)) == (872, 55, 260),
            "Wrong row or class count")
    require(0 in classes, "Zero class is outside the 260 classes")
    periods = [d * m for d, rows in pairs.items() for m, _ in rows]
    require(lcm(24150, *periods, *(m for m, _ in extra)) == L, "Wrong index period")
    require(all(0 < r < m for rows in pairs.values() for m, r in rows), "Pair hits at zero")
    require(all(0 < r < m for m, r in extra), "Global hits at zero")
    require(STEP % 180 == STEP % 430 == STEP % 25 == 0 and STEP + 1 > 18001,
            "Wrong fixed congruences or H2 lower bound")


def values(p):
    result = [p]
    for numerator, denominator, _ in (*quotient_specs(p), (29 * p + 1, 30, 29)):
        value, remainder = divmod(numerator, denominator)
        require(remainder == 0, "Nonintegral quotient")
        result.append(value)
    return result


def polynomials():
    """The normalized forms a*j^2 + b*j + 1 in order p, Q1..Q12, offset 29."""
    require(STEP % lcm(5, 6, 10, 15, 21, 30) == 0, "Nonintegral coefficients")
    require(all(n == 1 for n in values(1)), "Unexpected constant term")
    result = []
    for v1, v2 in zip(values(1 + STEP), values(1 + 2 * STEP)):
        a, remainder = divmod(v2 - 2 * v1 + 1, 2)
        require(remainder == 0, "Nonintegral quadratic coefficient")
        result.append((a, v1 - a - 1))
    return result


def sqrt_mod(n, q):
    """A square root modulo an odd prime, or None for a nonsquare."""
    n %= q
    if n == 0:
        return 0
    odd, twos = q - 1, 0
    while odd % 2 == 0:
        odd //= 2
        twos += 1
    if pow(n, (q - 1) // 2, q) != 1:
        return None
    if twos == 1:
        return pow(n, (q + 1) // 4, q)
    z = 2
    while pow(z, (q - 1) // 2, q) != q - 1:
        z += 1
    c, x, t = pow(z, odd, q), pow(n, (odd + 1) // 2, q), pow(n, odd, q)
    while t != 1:
        i, s = 0, t
        while s != 1:
            i += 1
            s = s * s % q
        b = pow(c, 1 << (twos - i - 1), q)
        c, x, t, twos = b * b % q, x * b % q, t * b * b % q, i
    return x


def roots(a, b, q):
    if q == 2:
        return {j for j in range(q) if (a * j * j + b * j + 1) % q == 0}
    if a % q == 0:
        return {-pow(b, -1, q) % q} if b % q else set()
    square_root = sqrt_mod(b * b - 4 * a, q)
    if square_root is None:
        return set()
    inverse = pow(2 * a, -1, q)
    return {(-b + square_root) * inverse % q, (-b - square_root) * inverse % q}


def sieve_rows(prime_bound):
    forms = polynomials()
    moduli = [m for _, _, m in quotient_specs(1)]
    for q in prime_sieve(prime_bound):
        excluded = roots(*forms[0], q)
        for (a, b), m in zip(forms[1:13], moduli):
            if q % m != 1:
                excluded.update(roots(a, b, q))
        if q % 29 not in B29:
            excluded.update(roots(*forms[-1], q))
        if excluded:
            yield q, sorted(excluded)


def survivors(first, last, prime_bound, segment_size):
    rows = list(sieve_rows(prime_bound))
    for low in range(first, last + 1, segment_size):
        size = min(segment_size, last + 1 - low)
        segment = bytearray(b"\1") * size
        for q, excluded in rows:
            for r in excluded:
                start = (r - low) % q
                count = (size - 1 - start) // q + 1
                segment[start::q] = bytes(count)
        j = segment.find(b"\1")
        while j != -1:
            yield low + j
            j = segment.find(b"\1", j + 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("last", type=int)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--prime-bound", type=int, default=100_000)
    parser.add_argument("--segment-size", type=int, default=1_000_000)
    args = parser.parse_args()
    if not 1 <= args.first <= args.last or not 2 <= args.prime_bound < 1 + STEP:
        parser.error("Require 1 <= first <= last and 2 <= prime-bound < p(1)")
    if args.segment_size < 1:
        parser.error("Require a positive segment size")
    check_zero_class()
    count = 0
    for j in survivors(args.first, args.last, args.prime_bound, args.segment_size):
        print(j)
        count += 1
    print(f"{count} survivors on [{args.first}, {args.last}] through prime bound {args.prime_bound}",
          file=sys.stderr)


if __name__ == "__main__":
    main()
