#!/usr/bin/env python3
"""Independently verify the gap-19 classification and the residual examples."""

import json
from collections import Counter
from math import gcd, prod

from sierpinski_check_adaptive42 import divisors, prime_verifier, quotient_specs, require
from sierpinski_check_pair_support import BASE, load_covers, residue_witness, subsets
from sierpinski_check_residual42 import CERTIFICATES, check_crt, check_witness, split_at


LOGS = {pow(2, j, 19): (j if j <= 9 else j - 18) for j in range(18)}
SUBGROUP = {1, 7, 11}
EXCEPTIONAL19 = {1, 2, 4, 5, 7, 8, 10, 11, 12}
EXCEPTIONAL29 = {1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25}
BAD34 = {1, 3, 5, 7, 9, 11, 15, 19, 23, 25, 31}


def factor_weights(factors):
    logs = [LOGS[q % 19] for q in factors]
    return sum(max(j, 0) for j in logs), sum(max(-j, 0) for j in logs)


def check_all_factor_patterns():
    require(len(LOGS) == 18 and LOGS[18] == 9 and LOGS[15] == -7, "Incorrect logarithms")
    require(SUBGROUP == {pow(2, j, 19) for j in (0, 6, 12)}, "Incorrect subgroup")
    states = 0
    for a in range(2, 10):
        # State stores Q mod 19, divisor residues of x², capped weights, and subgroup membership.
        start = (pow(2, a - 2, 19), frozenset(pow(2, j, 19) for j in range(2 * a + 1)),
                 min(4, a - 2), 0, a == 2)
        pending, seen = [start], {start}
        while pending:
            qmod, square_divisors, positive, negative, subgroup = pending.pop()
            failed = (-4 * qmod) % 19 not in square_divisors and 15 not in square_divisors
            require(failed == (subgroup or (positive <= 3 and negative <= 3)),
                    f"Classification fails at {(a, qmod, positive, negative, subgroup)}")
            for residue, log in LOGS.items():
                # Each additional occurrence supplies exponents 0, 1 and 2 independently.
                lifted = frozenset(d * multiplier % 19 for d in square_divisors
                                   for multiplier in (1, residue, residue * residue))
                successor = (qmod * residue % 19, lifted, min(4, positive + max(log, 0)),
                             min(4, negative + max(-log, 0)), subgroup and residue in SUBGROUP)
                if successor not in seen:
                    seen.add(successor)
                    pending.append(successor)
        states += len(seen)
    print(f"Checked all prime-residue multiplicity patterns in {states} reachable states.")


def lookup_exceptions(gap, forced_factor):
    coefficients = [a for a in range(1, forced_factor**2 + 1) if forced_factor**2 % a == 0]
    return {q for q in range(gap) if all(
        (forced_factor * q + a * q**e) % gap and (forced_factor * q * q + a * q**e) % gap
        for a in coefficients for e in range(3)
    )}


def check_lookup_filters():
    require(lookup_exceptions(19, 4) == EXCEPTIONAL19, "Incorrect fixed19 exceptions")
    require(lookup_exceptions(29, 6) == EXCEPTIONAL29, "Incorrect fixed29 exceptions")
    require(BASE % 20 == BASE % 30 == 0 and 20 % 19 == 30 % 29 == 1,
            "Pivot quotients do not have the claimed residues")
    excluded = {r: tuple(i for i, (numerator, denominator, modulus) in
                         enumerate(quotient_specs(r), 1)
                         if numerator % 19 == 0 and denominator % 19 and 19 % modulus != 1)
                for r in EXCEPTIONAL19}
    require({r: tests for r, tests in excluded.items() if tests} == {4: (6,), 5: (5,)},
            "Incorrect interaction with the twelve tests")


def local_exclusions(universe, powers, residue19, subgroup, full):
    extra_forms = [(29, 1, 30), (34, 1, 35), (1, 34, 35)]
    require(all(BASE % d == (c + k) % d == 0 for c, k, d in extra_forms) and
            all(BASE % d == constant % d == 0 for constant, d, _ in quotient_specs(1)),
            "Nonintegral coefficients")
    if full:
        require(75 * BASE == 20_884_500 and BASE % 10 == 0, "Invalid further-residual period")
    log_p = LOGS[residue19]
    for prime, power in zip(universe, powers):
        for t in range(power):
            p = 1 + BASE * t
            if (prime == 19 and p % 19 != residue19 or
                    prime == 29 and p % 29 not in EXCEPTIONAL29 or
                    any((numerator // d) % prime == 0 and prime % m != 1
                        for numerator, d, m in quotient_specs(p))):
                yield power, t
                continue
            if full and (prime == 43 and (p + 29) % 43 == 0 or any(
                ((c * p + k) // d) % prime == 0 and prime % m not in allowed
                for (c, k, d), (m, allowed) in zip(extra_forms, ((29, EXCEPTIONAL29), (34, BAD34), (34, BAD34)))
            )):
                yield power, t
                continue
            Q = 1 + (BASE // 20) * t
            exponent = sum(Q % prime**e == 0 for e in range(1, power.bit_length()) if prime**e <= power)
            if exponent:
                log = LOGS[prime % 19]
                if (subgroup and prime % 19 not in SUBGROUP or not subgroup and
                        (exponent * log > min(3, 3 + log_p) or -exponent * log > min(3, 3 - log_p))):
                    yield power, t
    if full:
        for t in range(75):
            p = 1 + BASE * t
            if (p + 4) % 25 == 0 and p % 20_884_500 != 3_341_521:
                yield 75, t


def check_index_supports():
    blockers, rows = load_covers()
    universe = tuple(sorted(set().union(*blockers.values())))
    powers = tuple({2: 16, 5: 25}.get(q, q) for q in universe)
    active = {}
    for support in subsets(universe):
        radical = prod(support)
        pairs = [d for d in rows if radical % d == 0]
        if pairs and all(gcd(radical // d, prod(blockers[d])) > 1 for d in pairs):
            active[support] = [(m, d * a % m) for d in pairs for m, a in rows[d]]
    require(len(active) == 781 and sum(map(len, rows.values())) == 872, "Incorrect row scope")
    period = prod(powers)
    require(period % 75 == 0 and
            all(gcd(d, m) == 1 and period % m == 0 for d, table in rows.items() for m, _ in table),
            "Incorrect CRT row period")
    results = []
    for full in (False, True):
        passing = set()
        for subgroup, residues in ((False, (1, 2, 4, 5, 8, 10, 12)), (True, (1, 7, 11))):
            for r in residues:
                local = list(local_exclusions(universe, powers, r, subgroup, full))
                for support, translated_rows in active.items():
                    exclusions = translated_rows + local
                    t = residue_witness(support, universe, powers, exclusions)
                    if t is not None:
                        require(all(t % m != a for m, a in exclusions), "Invalid CRT witness")
                        passing.add((support, subgroup, r))
        results.append(passing)
    require(results[0] == results[1], "Further-residual local sieves change the support projections")
    counts = Counter((subgroup, r) for _, subgroup, r in results[0])
    require(counts == {(False, 1): 413, (False, 2): 248, (False, 10): 88,
                       (True, 1): 128, (True, 7): 96, (True, 11): 64} and
            len({support for support, _, _ in results[0]}) == 701, "Incorrect support projections")
    print(f"Checked all 1024 index supports. Local sieves leave {len(results[0])} support/family/residue triples.")


def check_certified_examples():
    blockers, rows = load_covers()
    classes = check_crt(blockers, rows)
    projections = {n: ((1 + BASE * 42 * n) % 19, n % 5) for n in classes}
    require(projections == {7746: (2, 1), 18604: (10, 4), 22376: (2, 1), 23421: (2, 1)},
            "Incorrect projections of the certified support classes")
    data = json.loads(CERTIFICATES.read_text())
    certificates = {int(q): cert for q, cert in data["lucas_certificates"].items()}
    certificates.update({
        61_458_503: (13, (2, 7, 17, 19, 13_591)),
        7_771_336_631: (7, (2, 5, 59, 13_171_757)),
        13_171_757: (2, (2, 2, 13, 439, 577)),
    })
    verify_prime = prime_verifier(certificates)
    cases = (
        (3_086_267_846_256_241_921, (2, 12), (59, 191, 1487, 32077, 287087),
         (5, 4), 70_927_668_013, 659_351_564_552, 15),
        (238_807_357_825_161_696_481, (10, 22), (5, 5, 61_458_503, 7_771_336_631),
         (3, 4), 625, 1250, 8_415_954_467_324),
    )
    require(len(data["witnesses"]) == len(cases), "Unexpected witness count")
    for record, (prime, residues, factors, weights, d_ii, d_i, d_29) in zip(data["witnesses"], cases):
        p = check_witness(record, verify_prime, blockers, rows, classes)
        require(p == prime and (p % 19, p % 29) == residues and p % 278_460 == 1,
                "Incorrect lookup inputs")
        require(prod(factors) * 20 == p + 19 and factor_weights(factors) == weights,
                "Incorrect gap-19 factorization or weights")
        for q in factors:
            verify_prime(q)
        for u, fixed, index in ((1, 2, 2), (2, 3, 4)):
            earlier = (fixed, *record["quotient_factors"][index])
            x, gap = (p + 4) // 5 + u, 5 * u + 4
            require(prod(earlier) == x and gcd(gap, p * x) == 1 and all(
                (x + d) % gap and (5 * d + 1) % gap for d in divisors(earlier, power=2)
            ), "Earlier gap yields a split")
        split_at(p, 3, d_ii, "II")
        split_at(p, 3, d_i, "I")
        split_at(p, 5, d_29, "II")
        print(f"  Lookup residues {residues}, gap-19 weights {weights}, gap-29 divisor {d_29}.")
    second = cases[1][0]
    require((29 * second + 1) % (30 * 71) == 0 and 71 % 29 not in EXCEPTIONAL29,
            "The separate offset-29 Type I filter should cover the second example")


def main():
    require(__debug__, "Run with Python assertions enabled")
    check_all_factor_patterns()
    check_lookup_filters()
    check_index_supports()
    check_certified_examples()


if __name__ == "__main__":
    main()
