#!/usr/bin/env python3
"""Certify residue cuts for the even Sierpiński branch p = 6 mod 23."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
import json
from math import gcd, lcm, prod

from sierpinski_check_cofactor_support import COFACTOR_PERIOD, FULL_PERIOD, REMAINING, lean_list
from sierpinski_check_factor_pairs import proper_divisor
from sierpinski_check_global345 import BASE, hits, interpolate_row, verify as verify345
from sierpinski_check_global4830 import (
    GAP19, certificates_from_lean, even_core_classes, new_rows, residue_pairs,
)
from sierpinski_residue_search import residue_cover


PROJECTION = 899_149_350
CLASSES = (128_507_412, 149_417_862, 407_553_762, 428_464_212)
COORDINATOR = (
    (3509, 3047, ("I", 242, 174, 5939)),
    (65, 62, ("I", 845, 1, 1169)),
)
REMAINING_ROWS = tuple((75 * d, 12 + 75 * r) for d, r in REMAINING)
LOCAL_FACTORS = (37, 7 * 37, 29 * 37)
EXTERNAL_PRIMES = (13, 31, 41, 47, 59, 179)
MIXED_FACTORS = {
    17: (17 * 29, 17 * 43),
    13: (13 * 37, 13 * 17),
    31: (31 * 37, 31 * 17),
    41: (41 * 17,),
    47: (47 * 17,),
    59: (59 * 17,),
}


def old_core_classes():
    original = verify345()["surviving_mod345"]
    seven = certificates_from_lean("SierpinskiOddSeven", 5)
    base = {t for t in range(4830) if t % 345 in original and not hits(t, seven)}
    assert len(base) == 82
    prior = certificates_from_lean("SierpinskiOddIndexCover", 10)
    prior.extend(interpolate_row(*row) for row in GAP19)
    branch = lean_list("SierpinskiOddThree", "residues")
    return [(m, t) for m, t, survives in
            even_core_classes(base, branch, residue_pairs(prior), residue_pairs(new_rows()))
            if survives]


def intersection_weight(t, rows):
    """Count compatible lifts of t from COFACTOR_PERIOD to FULL_PERIOD."""
    residue, period = t, COFACTOR_PERIOD
    for d, a in rows:
        shared = gcd(period, d)
        if (a - residue) % shared:
            return 0
        step = d // shared
        residue += period * ((a - residue) // shared * pow(period // shared, -1, step) % step)
        period *= step
    assert FULL_PERIOD % period == 0
    return FULL_PERIOD // period


def old_weight(t, *required):
    # The five Remaining rows are disjoint because their m residues modulo 5 differ.
    return intersection_weight(t, required) - sum(
        intersection_weight(t, (*required, row)) for row in REMAINING_ROWS
    )


def verify_coordinator(core):
    first, second = residue_pairs([interpolate_row(*row) for row in COORDINATOR])
    assert lcm(PROJECTION, first[0]) == 11 * PROJECTION
    assert COFACTOR_PERIOD % PROJECTION == FULL_PERIOD % first[0] == 0
    assert all(d % (75 * 5) == 0 for d, _ in REMAINING_ROWS)
    assert len({(r - 12) // 75 % 5 for _, r in REMAINING_ROWS}) == len(REMAINING_ROWS)
    assert [a for a in range(12, lcm(75, second[0]), 75) if a % 13 == 10] == [387]
    assert 387 % second[0] == second[1]

    old, after = Counter(), Counter()
    for _, t in core:
        a = t % PROJECTION
        old[a] += old_weight(t)
        after[a] += old_weight(t) - old_weight(t, first)
    assert tuple(sorted(old)) == CLASSES
    assert sum(old.values()) == 4_922_280 and sum(after.values()) == 4_704_480
    return old, after


@cache
def cover(factor):
    """Return coefficient-verified rows keyed by the cofactor index residue."""
    _, found = residue_cover(75 * BASE, factor, 1 + 12 * BASE)
    return {j: interpolate_row(75 * factor, 12 + 75 * j, cert)
            for j, cert in sorted(found.items())}


def verify_local(core):
    first = COORDINATOR[0][:2]
    cells = [(t % PROJECTION, (t - 12) // 75, old_weight(t) - old_weight(t, first))
             for _, t in core]
    rows = []
    expected = ((12, 2_708_640), (4, 332_640), (2, 237_600))
    for factor, (row_count, removed) in zip(LOCAL_FACTORS, expected):
        assert COFACTOR_PERIOD % (75 * factor) == 0
        table = cover(factor)
        used = {m % factor for _, m, weight in cells if weight and m % factor in table}
        assert len(used) == row_count
        assert sum(weight for _, m, weight in cells if m % factor in used) == removed
        rows.extend(table[j] for j in sorted(used))
        cells = [(a, m, weight) for a, m, weight in cells if weight and m % factor not in used]

    counts = Counter()
    for a, _, weight in cells:
        counts[a] += weight
    assert tuple(counts[a] for a in CLASSES) == (277_200, 277_200, 435_600, 435_600)
    return cells, counts, rows


def unit_indices(q):
    assert q < 1 + BASE and proper_divisor(q) is None
    return {j for j in range(q) if (1 + BASE * (12 + 75 * j)) % q}


def verify_external():
    # No factor of FULL_PERIOD depends on any of these new coordinates.
    assert all(gcd(FULL_PERIOD, q) == 1 for q in (*EXTERNAL_PRIMES, 17))
    remaining, rows = {}, []
    for q, size in zip(EXTERNAL_PRIMES, (12, 14, 18, 13, 19, 66)):
        table = cover(q)
        indices = unit_indices(q)
        assert table.keys() <= indices
        remaining[q] = indices - table.keys()
        assert len(remaining[q]) == size
        if q != 13:
            rows.extend(table.values())
    assert remaining[13] == set(range(13)) - {5}
    assert not cover(17) and unit_indices(17) == set(range(17))
    return remaining, rows


def mixed_cuts(q):
    """Index rows by their fixed coordinate and, when present, the mod-17 coordinate."""
    cuts = []
    for factor in MIXED_FACTORS.get(q, ()):
        fixed = gcd(factor, COFACTOR_PERIOD // 75)
        shared = gcd(factor // q, 17)
        assert factor == fixed * shared * q and gcd(fixed, q * shared) == 1
        by_coordinate = defaultdict(dict)
        for j in cover(factor):
            by_coordinate[j % fixed, j % shared][j % q] = j
        cuts.append((factor, fixed, shared, by_coordinate))
    return cuts


def verify_mixed(cells, external):
    # Each old cell has 37 lifts modulo 37² with the same residue modulo 37.
    # After fixing m mod 17 the remaining new prime coordinates are independent.
    square = cover(37**2)
    cuts = {q: mixed_cuts(q) for q in (17, *external)}
    used = set()

    def allowed(q, m, z, choices):
        choices = set(choices)
        for factor, fixed, shared, table in cuts[q]:
            blocked = table.get((m % fixed, z % shared), {})
            removed = choices & blocked.keys()
            used.update((factor, blocked[j]) for j in removed)
            choices.difference_update(removed)
        return choices

    totals = Counter()
    square_totals = Counter()
    for a, m, weight in cells:
        blocked = square.keys() & range(m % 37, 37**2, 37)
        used.update((37**2, j) for j in blocked)
        weight *= 37 - len(blocked)
        square_totals[a] += weight
        choices = sum(prod(len(allowed(q, m, z, residues)) for q, residues in external.items())
                      for z in allowed(17, m, 0, range(17)))
        totals[a] += weight * choices

    period = FULL_PERIOD * 37 * 17 * prod(external)
    rows = [cover(q)[j] for q, j in sorted(used)]
    assert all(period % row["period"] == 0 for row in rows)
    assert tuple(square_totals[a] for a in CLASSES) == (
        9_979_200, 9_979_200, 15_616_260, 15_616_260,
    )
    return period, totals, rows


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="emit checked polynomial rows")
    args = parser.parse_args()
    core = old_core_classes()
    old, after = verify_coordinator(core)
    cells, local, local_rows = verify_local(core)
    external, external_rows = verify_external()
    period, final, mixed_rows = verify_mixed(cells, external)
    if args.json:
        rows = [interpolate_row(*row) for row in COORDINATOR]
        print(json.dumps(rows + local_rows + external_rows + mixed_rows, separators=(",", ":")))
        return

    print("Period", FULL_PERIOD)
    print("Projection, old count, after period 3509, after the three local cuts")
    for a in CLASSES:
        print(a, old[a], after[a], local[a])
    print("Totals", sum(old.values()), sum(after.values()), sum(local.values()))
    for q, residues in external.items():
        print("Surviving m modulo", q, sorted(residues))
    print("Extended period", period)
    for a in CLASSES:
        print(a, final[a])
    print("Extended total", sum(final.values()))


if __name__ == "__main__":
    main()
