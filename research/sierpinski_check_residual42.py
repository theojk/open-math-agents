#!/usr/bin/env python3
"""Reproduce the residual 42 progression and verify its witnesses with Python only."""

import json
from math import gcd, lcm, prod
from pathlib import Path

from sierpinski_check_adaptive42 import (
    HEAD_STEP, STEP, check_fractions, check_inherited_pair_exhaustion, divisors, prime_verifier,
    quotient_specs, require,
)
from sierpinski_check_pair_support import BASE, load_covers, residue_witness


CORE = (2, 3, 5, 7, 11, 19, 23)
SUPPORT = frozenset((2, 3, 7))
ACTIVE = (6, 14, 21)
PERIOD = 24_035
SEED = 22_376
PAIRED_EXAMPLE = 263_889_132_256
EXHAUSTED_EXAMPLE = 20_419_052_905_364
CERTIFICATES = Path(__file__).with_name("sierpinski_residual42_certificates.json")


def quotient_values(p):
    values = [divmod(numerator, denominator) for numerator, denominator, _ in quotient_specs(p)]
    require(all(remainder == 0 for _, remainder in values), "Nonintegral quotient")
    return tuple(value for value, _ in values)


def check_crt(blockers, rows):
    universe = tuple(sorted(set().union(*blockers.values())))
    require(sum(map(len, rows.values())) == 872, "Incomplete row set")
    require(set(rows) == set(blockers), "Incomplete shortcut set")
    require(tuple(d for d in sorted(rows) if 42 % d == 0) == ACTIVE, "Unexpected active pairs")
    require(all(any((42 // d) % q == 0 for q in blockers[d]) for d in ACTIVE),
            "A cofactor shortcut would apply")
    require(all(gcd(d, m) == 1 for d in ACTIVE for m, _ in rows[d]), "Invalid row translation")
    excluded = [(m, d * a % m) for d in ACTIVE for m, a in rows[d]]
    require(lcm(prod(CORE), *(m for m, _ in excluded)) == 42 * PERIOD, "Unexpected period")
    require(all(d % q != 0 for d in rows for q in set(universe) - set(CORE)),
            "An outer prime could activate another pair")
    t = residue_witness(SUPPORT, universe, (8, *universe[1:]), excluded)
    require(t == 42 * 2_078_088_476 and t // 42 % PERIOD == SEED, "CRT seed changed")

    # The small-prime tests are periodic. Each term has integral coefficients
    # as a polynomial in n because STEP is a multiple of every denominator.
    specs = quotient_specs(1)
    test_moduli = (0, *(m for _, _, m in specs))
    require(all(STEP % denominator == 0 for _, denominator, _ in specs), "Nonintegral coefficients")
    terms = [(p, *quotient_values(p)) for p in (1, 1 + STEP, 1 + 2 * STEP)]
    for at0, at1, at2 in zip(*terms):
        quadratic, remainder = divmod(at2 - 2 * at1 + at0, 2)
        linear = at1 - at0 - quadratic
        require(remainder == 0 and all(
            quadratic * PERIOD % q == linear * PERIOD % q == 0 for q in CORE
        ), "A small-prime test needs a longer period")

    residues = []
    for n in range(PERIOD):
        if gcd(n, PERIOD) != 1 or any(42 * n % m == a for m, a in excluded):
            continue
        p = 1 + STEP * n
        values = (p, *quotient_values(p))
        if all(value % q for value, m in zip(values, test_moduli)
               for q in CORE if m == 0 or q % m != 1):
            residues.append(n)
    require(residues == [7_746, 18_604, SEED, 23_421], "Incorrect projected residues")
    require(SEED % 5 == 1 and HEAD_STEP % 5 == 4, "The seed should force a composite head")
    return residues


def check_witness(record, verify_prime, blockers, rows, residues):
    n = record["n"]
    t = 42 * n
    p = 1 + BASE * t
    require(n > 1 and p == 1 + STEP * n and p > 18_001 and p % 180 == 1,
            "Incorrect progression or H2 congruence")
    verify_prime(p)
    require(n % PERIOD in residues, "Witness outside the projected residual classes")
    index_factors = record["index_factors"]
    require(prod(index_factors) == t and len(index_factors) >= 4 and len(set(index_factors)) >= 3,
            "Incorrect index factorization or factor counts")
    for q in set(index_factors):
        verify_prime(q)
    require(gcd(t, 43_890) == 42, "Prime-index coprime shortcut would apply")
    q_factors = record["quotient_factors"]
    require(len(q_factors) == 12 and len(q_factors[0]) >= 2, "Wrong quotient count or prime head")
    for value, (_, _, modulus), factors in zip(quotient_values(p), quotient_specs(p), q_factors):
        require(prod(factors) == value, "Incorrect quotient factorization")
        for q in set(factors):
            verify_prime(q)
            require(q % modulus == 1, "Quotient is nonneutral")

    active = []
    applicable = 0
    for d, table in sorted(rows.items()):
        cofactor, remainder = divmod(t, d)
        if remainder:
            continue
        active.append(d)
        require(gcd(cofactor, prod(blockers[d])) > 1 and len(index_factors) - 2 >= 2,
                "Prime or coprime pair cofactor shortcut would apply")
        for period, residue in table:
            applicable += 1
            require(cofactor % period != residue, f"Covered by row {(d, period, residue)}")
    require(tuple(active) == ACTIVE and applicable == 179, "Incorrect applicable row count")
    print(f"n={n}, t={t}, p={p}. Verified twelve neutral quotients, 179 applicable rows avoided.")
    return p


def split_at(p, u, d, kind):
    x = (p + 4) // 5 + u
    gap = 5 * u + 4
    require(u > 0 and gcd(gap, p * x) == 1 and d > 0 and x * x % d == 0,
            "Invalid shift or divisor")
    if kind == "II":
        left, right = p * d, p * (x * x // d)
    else:
        require(kind == "I" and (5 * d + 1) % gap == 0, "Invalid Type I target")
        left, right = p * p * d, x * x // d
    y, ry = divmod(p * x + left, gap)
    z, rz = divmod(p * x + right, gap)
    require(ry == rz == 0, f"Type {kind} target failed")
    return check_fractions(p, (x, y, z))


def check_paired_shifts(p):
    m = (p + 4) // 5
    n = (p - 1) // STEP
    require(n % (29 * PERIOD) == 647_286, "Witness outside the paired shift class")
    require(m % 5 == 0 and (m + 20) % (5 * 203) == 0, "Missing paired shift congruence")
    print(f"  Type II, u=5 dividing the head: {split_at(p, 5, 15, 'II')}")

    a, s, ell, u = 5, 203, 2, 20
    require(1 < a < m and m % a == u % a == 0 and m % u != 0 and gcd(a, s) == 1,
            "Incorrect inherited factor")
    w, remainder = divmod(m + u, a * s)
    require(remainder == 0 and w > 0 and a + s == ell * (5 * u + 4),
            "Invalid reduced Type II pair")
    triple = split_at(p, u, w * s * s, "II")
    require(triple == (w * a * s, p * w * s * ell, p * w * a * ell), "Incorrect pair lift")
    print(f"  Type II, u=20 and inherited factor 5: {triple}")


def check_first_unrestricted_shift(p, quotient_factors, type_ii, type_i):
    m = (p + 4) // 5
    for u, factors in ((1, (2, *quotient_factors[2])), (2, (3, *quotient_factors[4]))):
        gap = 5 * u + 4
        x = m + u
        require(prod(factors) == x and gcd(gap, p * x) == 1, "Incorrect small-shift factors")
        require(all((x + d) % gap and (5 * d + 1) % gap for d in divisors(factors, power=2)),
                "Found an earlier unrestricted shift")
    require(gcd(3, m) == 1, "Shift 3 shares an inherited factor")
    print(f"  First unrestricted shift, u=3, Type II: {split_at(p, 3, type_ii, 'II')}")
    print(f"  Same shift, Type I: {split_at(p, 3, type_i, 'I')}")


def check_restricted_exhaustion(p, quotient_factors, verify_prime):
    m = (p + 4) // 5
    head = quotient_factors[0]
    a, b = head
    pivots = {
        1: (2, *quotient_factors[2]),
        a: (2, 3, 3, 7, 7, 5507, 109097, a),
        b: (2, 3, 3, 7, 7, 102191, b),
        m: (2, a, b),
    }
    require(set(pivots) == set(divisors(head)), "Incomplete divisor-shift list")
    tested = 0
    for u, factors in pivots.items():
        x, gap = m + u, 5 * u + 4
        require(prod(factors) == x and gcd(gap, p * x) == 1, "Incorrect divisor-shift factors")
        for q in set(factors):
            verify_prime(q)
        for d in divisors(factors, power=2):
            require((x + d) % gap and (5 * d + 1) % gap, "Found a divisor-shift solution")
            tested += 1
    require(tested == 2808, "Wrong divisor exhaustion count")
    print(f"  Both targets failed on all {len(pivots)} divisor shifts ({tested} square divisors).")

    shifts, pairs = check_inherited_pair_exhaustion(m, head)
    require((shifts, pairs) == (1176, 32898), "Wrong inherited-factor exhaustion counts")
    print(f"  All {shifts} inherited-factor shifts and {pairs} reduced pairs rejected.")


def main():
    require(__debug__, "Run with Python assertions enabled")
    blockers, rows = load_covers()
    residues = check_crt(blockers, rows)
    print(f"Projected CRT residues modulo {PERIOD}: {residues}")
    data = json.loads(CERTIFICATES.read_text())
    verify_prime = prime_verifier({int(q): cert for q, cert in data["lucas_certificates"].items()})
    require([record["n"] for record in data["witnesses"]] == [PAIRED_EXAMPLE, EXHAUSTED_EXAMPLE],
            "Missing a residual witness")
    for record in data["witnesses"]:
        p = check_witness(record, verify_prime, blockers, rows, residues)
        factors = record["quotient_factors"]
        if record["n"] == PAIRED_EXAMPLE:
            check_paired_shifts(p)
            check_first_unrestricted_shift(p, factors, 70_927_668_013, 659_351_564_552)
        else:
            require(record["n"] % (5 * PERIOD) == 42_639, "Incorrect unrestricted class")
            check_restricted_exhaustion(p, factors, verify_prime)
            check_first_unrestricted_shift(p, factors, 625, 1250)
    print(f"Certified {verify_prime.cache_info().currsize} distinct primes.")


if __name__ == "__main__":
    main()
