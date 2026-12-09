"""Check H2 along p = 1 + 2145214071000*j with an exact sieve and explicit divisors.

The full run is python -B research/sierpinski_check_joint29_interval.py 5000000000.
Install python-flint for fast candidate factorization. Every terminal exclusion
is checked by integer divisibility in Python.
"""

import argparse
from collections import Counter
from math import prod

from sierpinski_check_adaptive42 import prime_sieve, quotient_specs, require
from sierpinski_check_pivot_single_target import forbidden, factor_divisors
from sierpinski_zero_index_screen import roots

STEP = 278460 * 29 * 24150 * 11
BOUND = 100_000
MODULI = [modulus for _, _, modulus in quotient_specs(1)]


def values(p):
    return [p, *(n//d for n, d, _ in quotient_specs(p)), (p+29)//30, (29*p+1)//30]


def coefficients():
    require(values(1) == [1]*15, "Unexpected constant terms")
    result = []
    for v1, v2 in zip(values(1+STEP), values(1+2*STEP)):
        a, rem = divmod(v2-2*v1+1, 2)
        require(rem == 0, "Nonintegral polynomial")
        result.append((a, v1-a-1))
    return result


def sieve_rows():
    forms = coefficients()
    target = forbidden(6)
    for q in prime_sieve(BOUND):
        r = q % 29
        active = [True, *(q % m != 1 for m in MODULI),
                  r in target or r*r % 29 in target, r in target]
        excluded = set()
        for (a, b), selected in zip(forms, active):
            if selected:
                excluded.update(roots(a, b, q))
        if excluded:
            yield q, excluded


def survivors(first, last, segment_size):
    rows = list(sieve_rows())
    for low in range(first, last+1, segment_size):
        size = min(segment_size, last-low+1)
        live = bytearray(b"\1") * size
        for q, excluded in rows:
            for residue in excluded:
                start = (residue-low) % q
                live[start::q] = bytes((size-1-start)//q+1)
        at = live.find(b"\1")
        while at != -1:
            yield low+at
            at = live.find(b"\1", at+1)


def factor_occurrences(n, fmpz):
    factors = [int(q) for q, exponent in fmpz(n).factor() for _ in range(exponent)]
    require(all(q > 1 for q in factors) and prod(factors) == n, "Invalid factorization")
    return factors


def exclude_candidate(p, fmpz):
    if not fmpz(p).is_probable_prime():
        q = factor_occurrences(p, fmpz)[0]
        require(1 < q < p and p % q == 0, "Missing proper divisor")
        return "composite"
    for n, d, modulus in quotient_specs(p):
        value, rem = divmod(n, d)
        require(rem == 0, "Nonintegral quotient")
        if value % modulus != 1:
            return "nonneutral"
        if fmpz(value).is_probable_prime():
            continue
        for q in factor_occurrences(value, fmpz):
            if q % modulus != 1:
                require(value % q == 0, "Invalid nonneutral divisor")
                return "nonneutral"

    # A single certified divisor proves a hit even if a prime test above
    # skipped a composite quotient. It is never used to infer a miss.
    for n, reciprocal in (((p+29)//5, False), ((29*p+1)//5, True)):
        for d in factor_divisors(factor_occurrences(n, fmpz)*2):
            if (d+n if reciprocal else 5*d+1) % 29 == 0:
                require(n*n % d == 0, "Invalid gap-29 divisor")
                return "gap 29"
    raise ValueError(f"Unresolved candidate p={p}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("last", type=int)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--segment-size", type=int, default=5_000_000)
    args = parser.parse_args()
    if not 1 <= args.first <= args.last or args.segment_size < 1:
        parser.error("Use positive inclusive endpoints and segment size")
    from flint import fmpz
    counts = Counter(exclude_candidate(1+STEP*j, fmpz)
                     for j in survivors(args.first, args.last, args.segment_size))
    print(f"j={args.first}..{args.last}: {sum(counts.values())} sieve survivors; {dict(counts)}")


if __name__ == "__main__":
    main()
