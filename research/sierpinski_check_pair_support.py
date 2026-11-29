#!/usr/bin/env python3
"""Verify the support and simultaneous residue filters for the 16 pair covers."""

from itertools import combinations
import json
from math import gcd, lcm, prod

from sierpinski_check_437 import CHECKPOINT
from sierpinski_check_437_extension import PARENT_MODULUS, ROWS
from sierpinski_check_factor_pairs import BASE, FACTORS, SOURCE, proper_divisor


def load_covers():
    base = json.loads(SOURCE.read_text())
    lifts = json.loads(CHECKPOINT.read_text())
    assert set(map(int, base)) == FACTORS
    blockers, rows = {}, {}
    for key, cover in base.items():
        d = int(key)
        stages = cover["stages"] + (lifts if d == 437 else [])
        primes = frozenset(stage["q"] for stage in stages)
        modulus = prod(primes)
        assert len(primes) == len(stages) and modulus == stages[-1]["M"]
        assert gcd(d, modulus) == 1
        if d == 437:
            assert modulus == PARENT_MODULUS == 106581090
        blockers[d] = primes
        rows[d] = [(row["l"], row["j"]) for stage in stages for row in stage["rows"]]
    rows[437].extend((period, residue) for period, residue, *_ in ROWS)
    return blockers, rows


def subsets(primes):
    ordered = sorted(primes)
    for size in range(len(ordered) + 1):
        yield from map(frozenset, combinations(ordered, size))


def minima(supports):
    result = set()
    for support in sorted(supports, key=len):
        if not any(previous <= support for previous in result):
            result.add(support)
    return result


def minimal_by_closure(pairs, blockers):
    pending = list(pairs.values())
    seen, result = set(), set()
    while pending:
        support = pending.pop()
        if support in seen or any(known <= support for known in result):
            continue
        seen.add(support)
        missing = next(
            (blockers[d] for d, pair in pairs.items()
             if pair <= support and support.isdisjoint(blockers[d])),
            None,
        )
        if missing is None:
            result = {known for known in result if not support < known}
            result.add(support)
        else:
            pending.extend(support | {prime} for prime in sorted(missing))
    return result


def residue_witness(support, universe, prime_powers, exclusions, sieve_prime=True):
    """Find a CRT representative avoiding the exclusions, or exhaust all choices."""
    domains = []
    for q, power in zip(universe, prime_powers):
        choices = [
            a for a in range(power)
            if (a % q == 0) == (q in support) and (not sieve_prime or (1 + BASE*a) % q)
        ]
        domains.append((power, choices))
    domains.sort(key=lambda domain: len(domain[1]))

    # A row can be tested once all prime powers occurring in its period are assigned.
    checks = [[] for _ in domains]
    for period, residue in exclusions:
        depth = max(i for i, (power, _) in enumerate(domains) if gcd(power, period) > 1)
        checks[depth].append((period, residue))

    def search(depth, a, modulus):
        if depth == len(domains):
            return a
        power, choices = domains[depth]
        inverse = pow(modulus, -1, power)
        for b in choices:
            lift = a + modulus * ((b - a) * inverse % power)
            if all(lift % period != residue for period, residue in checks[depth]):
                witness = search(depth + 1, lift, modulus * power)
                if witness is not None:
                    return witness
        return None

    return search(0, 0, 1)


def show(supports):
    return " ".join(str(support) for support in sorted(tuple(sorted(s)) for s in supports))


def main():
    blockers, rows = load_covers()
    universe = tuple(sorted(set().union(*blockers.values())))
    assert universe == (2, 3, 5, 7, 11, 19, 23, 29, 37, 43)
    assert all(proper_divisor(q) is None and q < 1 + BASE for q in universe)
    pairs = {d: frozenset(q for q in universe if d % q == 0) for d in blockers}
    assert all(len(pair) == 2 and prod(pair) == d for d, pair in pairs.items())

    # Enumerate separately using integer divisibility and gcd on squarefree products.
    passing = {}
    for support in subsets(universe):
        radical = prod(support)
        active = [d for d in sorted(blockers) if radical % d == 0]
        if active and all(gcd(radical // d, prod(blockers[d])) > 1 for d in active):
            passing[support] = active
    triples = minima(passing)
    assert triples == minimal_by_closure(pairs, blockers)
    assert len(passing) == 781 and len(triples) == 38
    assert all(len(support) == 3 for support in triples)
    assert passing.keys() == {
        support for support in subsets(universe) if any(triple <= support for triple in triples)
    }
    print("Universe", universe)
    print("38 minimal triples for the support filter")
    print(show(triples))

    prime_powers = (8, *universe[1:])
    modulus = prod(prime_powers)
    assert sum(map(len, rows.values())) == 872
    assert lcm(prod(universe), *(m for cover in rows.values() for m, _ in cover)) == modulus
    assert all(m > 1 and 0 <= a < m for cover in rows.values() for m, a in cover)
    # For d | t, R = t/d equals a modulo m exactly when t equals d*a modulo d*m.
    # Since gcd(d, m) = 1 for these rows, checking t modulo m suffices.
    assert all(gcd(d, m) == 1 for d, cover in rows.items() for m, _ in cover)
    translated = {d: [(m, d*a % m) for m, a in cover] for d, cover in rows.items()}
    eliminated = set()
    for support, active in passing.items():
        exclusions = [row for d in active for row in translated[d]]
        witness = residue_witness(support, universe, prime_powers, exclusions)
        if witness is None:
            eliminated.add(support)
            assert residue_witness(support, universe, prime_powers, exclusions,
                                   sieve_prime=False) is not None
        else:
            assert gcd(1 + BASE*witness, modulus) == 1
            assert support == {q for q in universe if witness % q == 0}
            assert all(witness % period != residue for period, residue in exclusions)
    refined = minima(passing.keys() - eliminated)
    assert len(eliminated) == 80 and len(refined) == 31 and refined == triples - eliminated
    core = frozenset(q for q in universe if q <= 23)
    eliminated_cores = {support & core for support in eliminated}
    assert len(eliminated_cores) == 10
    assert eliminated == {core_support | extra for core_support in eliminated_cores
                          for extra in subsets(set(universe) - core)}
    print("80 exact supports covered by the rows with the primality sieve")
    print("Intersections of those covered supports with", tuple(sorted(core)))
    print(show(eliminated_cores))
    print("Remove these seven triples to get the 31 refined minima")
    print(show(triples - refined))

    # Independently enumerate one covered family over its much smaller joint period.
    family_rows = [row for d in (6, 10, 15) for row in translated[d]]
    family_period = prod(core)
    assert family_period == 1009470
    assert all(family_period % period == 0 for period, _ in family_rows)
    candidates = [a for a in range(0, family_period, 30)
                  if gcd(a, family_period) == 30 and gcd(1 + BASE*a, family_period) == 1]
    assert len(candidates) == 6 * 9 * 17 * 21
    assert all(any(a % period == residue for period, residue in family_rows) for a in candidates)
    assert gcd(1 + 2*BASE, family_period // 30) == 1
    print(f"Verified the 2,3,5 family by direct enumeration of {len(candidates)} residues")


if __name__ == "__main__":
    main()
