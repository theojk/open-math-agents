"""Verify the H2 primes, the two gap-29 misses, and the least actual denominator."""

import json
from fractions import Fraction
from math import gcd, prod
from pathlib import Path

from sierpinski_check_adaptive42 import divisors, prime_verifier, quotient_specs, require
from sierpinski_check_square_pell_variable import residue_tables
from sierpinski_further_prime_tuple import B29


def verify(example, prove_prime, tables):
    p, t, j = (example[key] for key in ("p", "index", "j"))
    require(p == 1 + 278460 * t == 1 + 2145214071000 * j, "Wrong progression")
    require(p > 18001 and p % 180 == 1, "Wrong original H2 progression")
    prove_prime(p)

    def check_factors(value, primes):
        require(prod(primes) == value, f"Wrong factorization of {value}")
        for q in set(primes):
            prove_prime(q)

    neutral = []
    rows = example["quotients"]
    specs = quotient_specs(p)
    require(len(rows) == len(specs) == 12 and len(rows[0]) >= 2, "Incomplete H2 data")
    for (numerator, denominator, modulus), primes in zip(specs, rows):
        value, rem = divmod(numerator, denominator)
        require(rem == 0, "Nonintegral quotient")
        check_factors(value, primes)
        neutral.append(all(q % modulus == 1 for q in primes))
    require(neutral[0], "Invalid H2 head")

    literal_q, reciprocal_q = example["gap29"]
    check_factors((p + 29) // 30, literal_q)
    check_factors((29 * p + 1) // 30, reciprocal_q)
    M, n = (p + 29) // 5, (29 * p + 1) // 5
    require(all((5*d+1) % 29 for d in divisors([2, 3, *literal_q], 2)), "Literal hit at 29")
    require(all((d+n) % 29 for d in divisors([2, 3, *reciprocal_q], 2)), "Reciprocal hit at 29")
    further = (all(d % 29 in B29 for d in divisors(reciprocal_q)) and
               (p+29) % 430 != 0 and ((p+4) % 25 != 0 or p % 20884500 == 3341521))

    pivots = example["pivots"]
    require(bool(pivots), "Missing interval of denominators")
    for i, primes in enumerate(pivots):
        k = 4 + 5*i
        M, rem = divmod(p+k, 5)
        require(rem == 0 and gcd(k, p) == gcd(k, M) == 1, "Invalid first denominator")
        check_factors(M, primes)
        hit = any((M+d) % k == 0 or (5*d+1) % k == 0 for d in divisors(primes, 2))
        require(hit == (i == len(pivots)-1), f"Incorrect first successful gap at {k}")
    x, y, z = example["denominators"]
    require(x == M and min(x,y,z) == M and
            Fraction(5,p) == sum(Fraction(1,d) for d in (x,y,z)), "Invalid decomposition")

    pairs, extra, classes = tables
    pair_hits = sum(t % d == 0 and (t//d) % m == b for d, rs in pairs.items() for m, b in rs)
    global_hits = sum(t % m == b for m, b in extra)
    require(t % 24150 == 0 and 0 in classes, "Unexpected index class")
    if p == 203749251111112707001:
        require(sum(neutral) == 11 and not neutral[5] and k == 49 and further and
                pair_hits == global_hits == 0, "Wrong eleven-test example")
    else:
        require(all(neutral), "Additional examples must pass every quotient test")
    print(f"p={p}, neutral={sum(neutral)}/12, gap-29 misses=2, least gap={k}, "
          f"historical rows={pair_hits}+{global_hits}, FurtherResidual={further}")


def main():
    path = Path(__file__).with_name("sierpinski_joint29_certificates.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    prove_prime = prime_verifier({int(n): row for n, row in data["certificates"].items()})
    tables = residue_tables()
    require(any(r["p"] == 203749251111112707001 for r in data["examples"]), "Missing reference prime")
    for row in data["examples"]:
        verify(row, prove_prime, tables)


if __name__ == "__main__":
    main()
