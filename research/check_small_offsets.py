"""Compare the five residue criteria with a direct divisor search on H2 primes."""

from argparse import ArgumentParser
from collections import Counter

from sierpinski_h2_scan import divisors, h2_primes, prime_factors


def residue_hits(p):
    def prime_residues(a, modulus):
        return {q % modulus for q in prime_factors((p + a) // (a + 1))}

    m = (p + 5) // 6
    # If c*u is -1 modulo 25, then its partner m/u is -c*m modulo 25.
    # Test the smaller member of each divisor pair against both residue sets.
    fifth_residues = {4, 8, 12, 24} | {(-c * m) % 25 for c in (1, 2, 3, 6)}
    return (
        bool(prime_residues(1, 5) - {1}),
        bool(prime_residues(2, 5) - {1}),
        bool(prime_residues(3, 15) & {7, 11, 13, 14}),
        False,  # The H2 hypothesis excludes every witness for a = 4.
        any(v * v <= m and v % 25 in fifth_residues for v in divisors(Counter(prime_factors(m)))),
    )


def check(limit):
    totals = [0] * 5
    first_hits = [0] * 5
    count = 0
    for p in h2_primes(limit):
        count += 1
        found = residue_hits(p)
        for a, hit in enumerate(found, start=1):
            ds = divisors(Counter(prime_factors(p + a)))
            direct = any((d + 1) % (5 * a) == 0 for d in ds)
            if direct != hit:
                raise AssertionError(f"Residue criterion disagrees for p={p}, a={a}")
            totals[a - 1] += hit
        if any(found):
            first_hits[found.index(True)] += 1
    print(f"H2 primes through {limit}: {count}")
    print("offset | hits | first successful offset")
    for a in range(1, 6):
        print(a, totals[a - 1], first_hits[a - 1], sep=" | ")
    print(f"Outside all five: {count - sum(first_hits)}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=1_000_000)
    check(parser.parse_args().limit)
