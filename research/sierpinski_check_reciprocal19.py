#!/usr/bin/env python3
"""Check the reciprocal-19 example and its earlier tests with exact arithmetic."""

from fractions import Fraction
from math import gcd, prod

from sierpinski_check_adaptive42 import divisors, prime_verifier, quotient_specs, require
from sierpinski_check_fixed19_structure import EXCEPTIONAL19, EXCEPTIONAL29, factor_weights
from sierpinski_check_pair_support import BASE, load_covers


P = 2_160_815_627_881
T = 7_759_878

# Index, prime, twelve quotients, five small sources, and pairs for gaps 19, 29, 34.
FACTORS = (
    (2, 3, 7, 23, 29, 277),
    (2160815627881,),
    (173, 13093, 190793),
    (5, 345730500461),
    (19, 43, 264481717),
    (41, 61, 777582593),
    (233, 691, 894731),
    (47, 5009, 8566543),
    (439, 883, 1747, 2659),
    (263, 1327, 5896601),
    (360135937981,),
    (58403, 1761827),
    (43, 54623, 1944983, 170343026803),
    (421, 5399175583, 97815253027),
    (1080407813941,),
    (11, 6007, 10900493),
    (1440543751921,),
    (97, 5569112443),
    (18899, 85751189),
    (5, 21608156279),
    (373, 5503417819),
    (95621, 753257),
    (5, 10099, 41366243),
    (61, 1012091629),
    (151, 13901179063),
)

CERTIFICATES = {
    1761827: (2, (2, 11, 53, 1511)),
    1783219: (3, (2, 3, 439, 677)),
    1786483: (2, (2, 3, 3, 3, 33083)),
    1944983: (5, (2, 13, 239, 313)),
    3514207: (3, (2, 3, 17, 131, 263)),
    5694389: (3, (2, 2, 7, 7, 17, 1709)),
    5896601: (3, (2, 2, 2, 5, 5, 29483)),
    8566543: (5, (2, 3, 3, 29, 16411)),
    10900493: (2, (2, 2, 331, 8233)),
    21437797: (2, (2, 2, 3, 1786483)),
    41366243: (2, (2, 103, 200807)),
    53880539: (2, (2, 211, 127679)),
    84340969: (7, (2, 2, 2, 3, 3514207)),
    85751189: (2, (2, 2, 21437797)),
    99984733: (5, (2, 2, 3, 41, 203221)),
    264481717: (2, (2, 2, 3, 17, 977, 1327)),
    467203379: (2, (2, 131, 1783219)),
    777582593: (3, (2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 379679)),
    917236303: (3, (2, 3, 29, 47, 59, 1901)),
    1012091629: (6, (2, 2, 3, 84340969)),
    5399175583: (3, (2, 3, 3, 3, 99984733)),
    5503417819: (7, (2, 3, 917236303)),
    5569112443: (2, (2, 3, 163, 5694389)),
    13901179063: (5, (2, 3, 43, 53880539)),
    21608156279: (13, (2, 47563, 227153)),
    97815253027: (7, (2, 3, 167, 857, 113909)),
    170343026803: (3, (2, 3, 3, 13, 317, 439, 5231)),
    345730500461: (2, (2, 2, 5, 37, 467203379)),
    360135937981: (2, (2, 2, 3, 3, 5, 7, 7, 13, 17, 23, 29, 277)),
    1080407813941: (10, (2, 2, 3, 3, 3, 5, 7, 7, 13, 17, 23, 29, 277)),
    1440543751921: (31, (2, 2, 2, 2, 3, 3, 5, 7, 7, 13, 17, 23, 29, 277)),
    2160815627881: (37, (2, 2, 2, 3, 3, 3, 5, 7, 7, 13, 17, 23, 29, 277)),
}


def small_sources(p):
    return ((1, 1, p + 1), (2, 1, p + 2), (1, 2, 2*p + 1),
            (3, 1, p + 3), (1, 3, 3*p + 1))


def small_quotients(p):
    return tuple(n // (r + h) for r, h, n in small_sources(p))


def type_ii(p, r, h, d):
    s, rem_s = divmod(h*p + r, d)
    w, rem_w = divmod(d + 1, 5*r*h)
    k, rem_k = divmod(r + s, h)
    require(not (rem_s or rem_w or rem_k) and min(s, w, k) > 0 and
            5*r*s*w == p + k, "Invalid variable-divisor certificate")
    denominators = (w*r*s, p*w*h*r, p*w*h*s)
    require(sum(Fraction(1, x) for x in denominators) == Fraction(5, p),
            "Incorrect variable-divisor decomposition")
    return denominators


def check_example():
    verify_prime = prime_verifier(CERTIFICATES)
    specs = quotient_specs(P)
    require(P == 1 + BASE*T and P > 18001, "Incorrect progression")
    require(all(n % d == 0 for n, d, _ in specs), "Nonintegral main quotient")
    values = (T, P, *(n // d for n, d, _ in specs), *small_quotients(P),
              *((a*P + b) // (g + 1) for g in (19, 29, 34)
                for a, b in ((1, g), (g, 1))))
    require(len(values) == len(FACTORS), "Missing factorization")
    for value, factors in zip(values, FACTORS):
        require(prod(factors) == value, f"Incorrect factorization of {value}")
        for prime in factors:
            verify_prime(prime)
    require(len(FACTORS[2]) > 1 and all(q % 4 == 1 for q in FACTORS[2]),
            "Incorrect H2 head")

    blockers, rows = load_covers()
    applicable = [d for d in rows if T % d == 0]
    require(applicable == [6, 14, 21] and sum(len(rows[d]) for d in applicable) == 179,
            "Unexpected applicable rows")
    for d in applicable:
        require(gcd(T // d, prod(blockers[d])) > 1 and len(FACTORS[0]) > 3,
                "A pair-cofactor shortcut applies")
        require(all(T // d % m != a for m, a in rows[d]), "Covered by a row")

    require(P % 19 in EXCEPTIONAL19 and P % 29 in EXCEPTIONAL29, "A pivot lookup applies")
    require(set(d % 29 for d in divisors(FACTORS[22])) <= EXCEPTIONAL29 and
            (P + 29) % 430 and (P + 4) % 25, "FurtherResidual fails")
    require(factor_weights(FACTORS[19]) == (1, 2) and
            factor_weights(FACTORS[20]) == (3, 3), "Unexpected offset-19 weights")

    for g, forced, j, expected in (
        (19, (2, 2), 19, (None, None, None)),
        (29, (2, 3), 21, (None, None, 2039796020)),
        (34, (7,), 23, (61, 61, None)),
    ):
        q, v = FACTORS[j:j+2]
        x, y = prod(forced + q), prod(forced + v)
        require(5*x == P + g and 5*y == g*P + 1 and gcd(g, P*x*y) == 1,
                "Incorrect pivot")
        actual = tuple(min((d for d in divisors(fs, 2) if (target + d) % g == 0),
                           default=None)
                       for fs, target in ((forced + q, x), (forced + q, P*x), (forced + v, y)))
        require(actual == expected, f"Incorrect exact gap-{g} result")

    failed = {i: tuple(q for q in fs if q % m != 1)
              for i, ((_, _, m), fs) in enumerate(zip(specs, FACTORS[2:14]), 1)}
    failed = {i: fs for i, fs in failed.items() if fs}
    print(f"Exact H2 prime {P}, 179 applicable rows avoided, both offset-19 tests fail.")
    print("Main quotient violations by test number", failed)

    first_divisors = []
    for (r, h, n), fs in zip(small_sources(P), FACTORS[14:19]):
        d = min((d for d in divisors(((2, 2) if r+h == 4 else (r+h,)) + fs) if (d+1) % (5*r*h) == 0),
                default=None)
        first_divisors.append(d)
        if d is not None:
            print(f"Small source {r},{h}, divisor {d}, denominators {type_ii(P, r, h, d)}")
    require(first_divisors == [None, 32701479, None, 194, 18899], "Unexpected small-source tests")


if __name__ == "__main__":
    check_example()
