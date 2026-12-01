#!/usr/bin/env python3
"""Intersect the 872 pair rows with the prime projections and index lifts."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from math import gcd, lcm, prod

from sierpinski_check_pair_support import BASE, load_covers, minima, residue_witness, show, subsets
from sierpinski_check_prime_factor_cover import (
    M, LIFT115, LIFT2185, MOD23, MOD29_EXTRA, check_certificate,
)


U = (2, 3, 5, 7, 11, 19, 23, 29, 37, 43)
POWERS = (8, *U[1:])
MODULUS = prod(POWERS)
PROJECTED_PRIMES = (5, 19, 23, 29)
PROJECTION_PERIOD = prod(PROJECTED_PRIMES)
PRIME_RESIDUES = {
    19: {1, 2, 7, 10, 11},  # SierpinskiFiveResidues.mod19_mem_of_no_decomposition
    23: set(range(1, 23)) - MOD23.keys(),
    29: {1, 2, 4, 5, 6, 7, 8, 11, 15, 18, 21, 22, 25} - MOD29_EXTRA.keys(),
}


def support_of(t, primes=U):
    return frozenset(q for q in primes if t % q == 0)


def projection_witnesses(support, rows, candidates):
    """Find one completion for each admissible projection, exhausting failures."""
    domains = []
    for q, power in zip(U, POWERS):
        if q in PROJECTED_PRIMES:
            continue
        choices = [r for r in range(power)
                   if (r % q == 0) == (q in support) and (1 + BASE*r) % q]
        domains.append((power, choices))
    domains.sort(key=lambda domain: len(domain[1]))
    moduli = [PROJECTION_PERIOD]
    for power, _ in domains:
        moduli.append(moduli[-1] * power)
    assert moduli[-1] == MODULUS

    # Group rows by period and reject them as soon as their last coordinate is fixed.
    checks = [defaultdict(set) for _ in moduli]
    for period, residue in rows:
        depth = next(i for i, modulus in enumerate(moduli) if modulus % period == 0)
        checks[depth][period].add(residue)
    levels = []
    for depth, (power, choices) in enumerate(domains):
        modulus = moduli[depth]
        inverse = pow(modulus, -1, power)
        levels.append((modulus, power, inverse, [r * inverse % power for r in choices]))

    def search(depth, a):
        if any(a % period in forbidden for period, forbidden in checks[depth].items()):
            return None
        if depth == len(levels):
            return a
        modulus, power, inverse, offsets = levels[depth]
        shift = a * inverse % power
        for offset in offsets:
            lift = a + modulus * ((offset - shift) % power)
            witness = search(depth + 1, lift)
            if witness is not None:
                return witness
        return None

    return {a: witness for a in candidates if (witness := search(0, a)) is not None}


def verify():
    assert M == BASE and PRIME_RESIDUES[23] == {1, 4, 6}
    check_certificate(1 + BASE*411, BASE*437, LIFT2185[411])
    lifts = [[(115, a) for a in LIFT115], [(2185, a) for a in LIFT2185], [(437, 411)]]
    prime_rows = {
        q: [(q, a) for a in range(q) if (1 + BASE*a) % q not in residues]
        for q, residues in PRIME_RESIDUES.items()
    }
    prime_exclusions = [row for rows in prime_rows.values() for row in rows]
    stages = [prime_exclusions]
    for lift in lifts:
        stages.append(stages[-1] + lift)
    assert all(PROJECTION_PERIOD % m == 0 for m, _ in stages[-1])

    candidates = defaultdict(dict)
    for a in range(PROJECTION_PERIOD):
        rank = sum(all(a % m != r for m, r in stage) for stage in stages)
        if rank:
            candidates[support_of(a, PROJECTED_PRIMES)][a] = rank

    blockers, pair_rows = load_covers()
    assert set(U) == set().union(*blockers.values())
    assert sum(map(len, pair_rows.values())) == 872
    assert lcm(prod(U), *(m for rows in pair_rows.values() for m, _ in rows)) == MODULUS
    assert all(gcd(d, m) == 1 and 0 <= r < m
               for d, rows in pair_rows.items() for m, r in rows)

    passing, baseline = set(), set()
    results = [defaultdict(dict) for _ in stages]
    covered_by_prime_projection = defaultdict(set)
    for support in subsets(U):
        radical = prod(support)
        active = [d for d in blockers if radical % d == 0]
        if not active or any(support.isdisjoint(blockers[d]) for d in active):
            continue
        passing.add(support)
        rows = [(m, d*r % m) for d in active for m, r in pair_rows[d]]
        if residue_witness(support, U, POWERS, rows) is None:
            continue
        baseline.add(support)
        projected = candidates[support.intersection(PROJECTED_PRIMES)]
        for a, t in projection_witnesses(support, rows, projected).items():
            assert 0 <= t < MODULUS and t % PROJECTION_PERIOD == a
            assert support_of(t) == support and gcd(1 + BASE*t, BASE*MODULUS) == 1
            assert all(t // d % m != r for d in active for m, r in pair_rows[d])
            for result in results[:projected[a]]:
                result[support][a] = t

        # Cross-check exact support membership by the original, ungrouped search.
        direct = residue_witness(support, U, POWERS, rows + stages[-1])
        assert (direct is not None) == (support in results[-1])
        if direct is None:
            for q, exclusions in prime_rows.items():
                if residue_witness(support, U, POWERS, rows + exclusions) is None:
                    covered_by_prime_projection[q].add(support)

    assert len(passing) == 781 and len(baseline) == 701
    assert [len(result) for result in results] == [689] * 4
    assert [sum(map(len, result.values())) for result in results] == [3884, 3724, 3684, 3684]
    assert results[-1] == results[-2]
    assert covered_by_prime_projection == {
        23: {frozenset((2, 7, 11)) | extra for extra in subsets((29, 37, 43))},
        29: {frozenset((3, 7, 11)) | extra for extra in subsets((37, 43))},
    }
    assert frozenset(U) in results[-1]
    return baseline, results, covered_by_prime_projection


def main():
    parser = ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--witnesses", action="store_true", help="write one CRT witness per support")
    output.add_argument("--projections", action="store_true", help="write every extendible projection")
    args = parser.parse_args()
    baseline, stages, covered = verify()
    final = stages[-1]
    if args.witnesses or args.projections:
        header = ["support", f"t_mod_{MODULUS}"]
        if args.projections:
            header.insert(1, f"t_mod_{PROJECTION_PERIOD}")
        print(*header, sep="\t")
        for support in sorted(final, key=lambda s: tuple(sorted(s))):
            label = ",".join(map(str, sorted(support)))
            if args.projections:
                for a, t in sorted(final[support].items()):
                    print(label, a, t, sep="\t")
            else:
                print(label, min(final[support].values()), sep="\t")
        return

    old_minima, new_minima = minima(baseline), minima(final)
    assert len(old_minima) == 31 and new_minima == old_minima - {s for ss in covered.values() for s in ss}
    assert len(new_minima) == 29
    for label, result in zip(("Prime projections", "LIFT115", "LIFT2185", "Period 437"), stages):
        print(label, len(result), "supports and", sum(map(len, result.values())), "support/projection pairs")
    print("Support counts by size", sorted(Counter(map(len, final)).items()))
    print("Inclusion minima", show(new_minima))
    for q, supports in covered.items():
        print(f"Exact supports covered modulo {q}", show(supports))
    for triple in sorted(old_minima - new_minima, key=lambda s: tuple(sorted(s))):
        print("Minimal surviving extensions of", show([triple]), show(minima(s for s in final if triple <= s)))
    projections = {a for witnesses in final.values() for a in witnesses}
    print("Distinct projections", len(projections))
    for t in sorted({a % 2185 for a in projections}):
        print(t, sorted({(1 + BASE*a) % 29 for a in projections if a % 2185 == t}))


if __name__ == "__main__":
    main()
